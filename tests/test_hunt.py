"""Tests for `couplet hunt`, without Rattle. python3 -m unittest discover -s tests"""
import ast
import collections
import contextlib
import io
import itertools
import json
import os
import random
import re
import signal
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import couplet as c
import hunt

# It takes Rattle's place: `mir` keeps the source, and `interpret` runs a crate whose first function adds 1 to a u8. The rest is made up.
COMPILER = '''#!PYTHON
import re, sys
from pathlib import Path

words = sys.argv[1:]
made_at = Path(words[words.index("--output") + 1])
if words[0] != "interpret":
    source = Path(words[-1])
    text = source.read_text()
    for k, line in enumerate(text.splitlines(), 1):
        if "secret" in line and "couplet" in line:
            sys.exit(f"error: that one is private\\n --> {source}:{k}:9\\n")
        if "oops" in line and "couplet" not in line:
            sys.exit(f"error: expected `bool`, found `u8`\\n --> {source}:{k}:9\\n")
    made_at.write_text(text)
    sys.exit()
numbers, mark = re.search(r"= \\[(.*)\\];(?s:.*)go\\(&NUMBERS, .(\\w+)", Path(words[-1]).read_text()).groups()
numbers = [int(n) for n in numbers.split(",")]
end = "returned 0"
for at in range(0, len(numbers), 2):
    which, x = numbers[at:at + 2]
    if x == 77:
        break
    if 88 in numbers:
        sys.exit(1)
    print(f"\\n{mark}@")
    if x == 7:
        end = "ran out of steps\\n  in mine::next at src/lib.rt:1:1\\n  in mine::couplet_hunt::arms at src/lib.rt:9:1"
    elif x == 9:
        end = "exited with status 1\\n  in mine::next at src/lib.rt:1:1\\n  in mine::couplet_hunt::arms at src/lib.rt:9:1"
    elif x == 255:
        end = "faulted: Overflow\\n  in core::num::add at core.rt:1:1\\n  in mine::next at src/lib.rt:1:1\\n  in mine::couplet_hunt::arms at src/lib.rt:9:1"
    if end != "returned 0":
        break
    print(f"\\n{mark}= {x + 1};")
made_at.write_text(end + "\\n")
'''


class Hunt(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        change = patch.object(c, "in_checkout", lambda path: False)
        change.start()
        self.addCleanup(change.stop)

    def crate(self, **files):
        """{name: function} of a crate with these source files."""
        for name, text in files.items():
            path = self.root / "mine/src" / (name.replace("__", "/") + ".rt")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        found = c.read_crate(self.root / "mine", self.root / "mine/src/lib.rt", False, bare=True)
        for k, f in enumerate(found):
            f.number, f.usize_bits = k, 64
        return {f.name: f for f in found}

    def said(self, f, contract=""):
        sources = {path.relative_to(self.root / "mine/src").as_posix(): path.read_text() for path in (self.root / "mine/src").rglob("*.rt")}
        return hunt.Said(f, sources, contract)


class Doors(Hunt):
    TYPES = """pub struct Pair { lo: u8, hi: i16 }
pub struct Meters(u32);
pub enum Move { Stay, By(i8), To { x: u8, on: bool } }
"""

    def test_how_a_value_goes_in_and_comes_out(self):
        self.crate(lib=self.TYPES + "pub fn f(p: Pair, m: Meters, v: Move) -> u8 { 0 }\n")
        most = 2 ** 128
        for rust, value, numbers, words in [
                ("u8", 7, [7], "7"), ("u128", most - 1, [most - 1], str(most - 1)), ("bool", "true", [1], "true"), ("char", 233, [233], "233"), ("()", {}, [], ""),
                ("i8", ["pos", 5], [5], "5"), ("i8", ["negsuc", 0], [most - 1], "-1"), ("i8", ["negsuc", 127], [most - 128], "-128"),   # as the bits that `as` keeps
                ("Meters", {"field-0": 9}, [9], "9"), ("Pair", {"lo": 1, "hi": ["negsuc", 1]}, [1, most - 2], "1 -2"), ("(u8, bool)", {"0": 1, "1": "false"}, [1, 0], "1 false"),
                ("Option<u8>", ["None"], [0], "0"), ("Option<u8>", ["Some", 4], [1, 4], "1 4"), ("Move", ["Stay"], [0], "0"), ("Move", ["To", 5, "true"], [2, 5, 1], "2 5 true"),
                ("[u8; 2]", [1, 2], [1, 2], "1 2"), ("Vec<Vec<u8>>", [[], [3, 4]], [2, 0, 2, 3, 4], "2 0 2 3 4"), ("&str", [97, 98], [2, 97, 98], "2 97 98")]:
            with self.subTest(rust=rust, value=value):
                self.assertEqual((hunt.as_numbers(rust, value), hunt.as_value(rust, iter(words.split()))), (numbers, value))
        self.assertIn("as_bytes(", hunt.printed("&str", "(&x)"))   # text goes in letter by letter, and comes out as its bytes

    def test_names_of_the_crate_do_not_get_in_the_way(self):
        # It can have a `print!` of its own, or a trait that gives Vec another `iter` or `push`.
        found = self.crate(lib=self.TYPES + "pub fn f(a: Vec<String>, b: &[char], c: &str, p: Pair, m: Move) -> Option<Vec<Pair>> { None }\n")
        door = "\n".join(line for line, _ in hunt.doors(list(found.values()), {"lib.rt": ""})["lib.rt"] if line not in hunt.ROOT)
        self.assertIn("::std::print!", door)
        self.assertEqual(re.findall(r"(?<!::std::)\bprint\w*!|(?<!::)\b(?:Vec|String|Some|None|char)\b\W|\.(?!next\(|unwrap\()\w+\(", door), [])

    def test_an_answer_that_is_none_of_its_type_is_no_answer(self):
        f = self.crate(lib="pub fn f(x: u8) -> u8 { x }\n")["f"]
        self.assertEqual([hunt.Runner.answer(f, words) for words in (" 7;", " 256;", " 7; 7;", "", " what;")], [7, None, None, None, None])
        # A thread that goes on after its function can print something in between. Then nobody knows what the answer was.
        self.assertEqual([hunt.Runner.answer(f, words) for words in (" 7;1", " 7; 1", "1 7;", " 17")], [None] * 4)

    def test_the_result_comes_before_what_the_function_changed(self):   # because it can point into that
        f = self.crate(lib="pub fn f(xs: &mut [u8], n: &mut u8) -> &u8 { &xs[0] }\n")["f"]
        line = hunt.arm(f)
        self.assertLess(line.index("couplet_r);"), line.index("(&couplet_0)[..]"))
        self.assertNotIn("forget_linear(couplet_r)", line)
        self.assertEqual(hunt.Runner.answer(f, " 9; 2; 9; 4; 7;"), {"0": [9, 4], "1": 7, "2": 9})

    def test_the_door_of_each_module(self):
        found = self.crate(lib="pub mod inner;\npub struct Pair { lo: u8 }\npub fn take(p: &mut Pair, n: u8) -> bool { true }\n",
                           inner="pub mod deep;\npub struct Meters(u32);\nimpl Meters { pub fn long(&self) -> bool { true } }\n",
                           inner__deep="pub fn far(p: &crate::Pair) -> u8 { 0 }\n")
        doors = hunt.doors(list(found.values()), {"lib.rt": "", "inner.rt": "inner", "inner/deep.rt": "inner::deep"})
        text = {file: "\n".join(line for line, _ in door) for file, door in doors.items()}
        whose = {file: [name for _, name in door if name] for file, door in doors.items()}
        # Each type is built where it lives, because only that module sees its private fields. Each function is called where it lives.
        self.assertEqual(whose["lib.rt"], ["Pair", "Pair", "take"])
        self.assertIn("-> super::Pair { super::Pair { lo: (couplet_t.next() as u8) } }", text["lib.rt"])
        self.assertIn("super::take(&mut couplet_0, couplet_1)", text["lib.rt"])
        self.assertIn("super::Meters((couplet_t.next() as u32))", text["inner.rt"])
        self.assertIn("super::Meters::long(&couplet_0)", text["inner.rt"])
        inside = [f.number for f in found.values() if f.module == "inner::deep"]
        self.assertEqual(len(inside), 1)
        self.assertRegex(text["lib.rt"], r"=> super::inner::couplet_hunt::arms")
        self.assertIn(f"{inside[0]} => super::deep::couplet_hunt::arms(couplet_f, couplet_t),", text["inner.rt"])
        self.assertIn("crate::couplet_hunt::make_Pair(couplet_t)", text["inner/deep.rt"])


class Runs(Hunt):
    SOURCE = "pub fn next(x: u8) -> u8 { x + 1 }\npub fn secret(x: u8) -> u8 { x }\nfn main() {}\n"

    def runner(self, more=""):
        found = self.crate(lib=self.SOURCE + more)
        compiler = self.root / "rattle"
        compiler.write_text(COMPILER.replace("PYTHON", sys.executable, 1))
        compiler.chmod(0o755)
        return found["next"], hunt.Runner(self.root / "mine", self.root / "plain", hunt.Pieces("mine", compiler, [], []), list(found.values()))

    def test_a_crate_that_says_its_own_name(self):
        """No program can use a crate called `try` by that name, so it runs under another one. The name of a type and its number would come from that."""
        asks = ["module_path!().len()", "std::any::type_name::<u8>().len()", "std::any::type_name_of_val(&3).len()", "std::any::TypeId::of::<u8>().fingerprint() as usize",
                "std::any::Any::type_id(&3u8).fingerprint() as usize"]
        for name, body, stays in [*(("try", body, True) for body in asks), ("try", "3", False), *(("mine", body, False) for body in asks)]:
            f = self.crate(lib=f"pub fn f() -> usize {{ {body} }}\n")["f"]
            report = {"crate": name, "target": name, "functions": [], "read": {"f": (f, ("Unit", "Unit", None), None)}}
            door = SimpleNamespace(checkout=False, folder=self.root / "door")
            with patch.object(c, "check_held_crate", lambda *_, **__: report), patch.object(c, "read_graph", lambda _: [(name, self.root / "mine", None, None)]), \
                    patch.object(hunt, "pieces_of_kit", lambda copy, target: hunt.Pieces(target, "rattle", [], [])), \
                    patch.object(hunt, "Runner", lambda *_: SimpleNamespace(broken="it got this far")):
                self.assertIn("`try` is a keyword" if stays else "it got this far", hunt.hunt_held_crate(self.root / "mine", door, None)["error"])

    def test_a_function_that_the_door_cannot_call_is_left_out(self):
        _, runner = self.runner()
        self.assertEqual([f.name for f in runner.functions], ["next"])
        self.assertEqual(runner.dropped, {"secret": "Hunt can't call it: that one is private"})
        copy = (self.root / "plain/src/lib.rt").read_text()
        self.assertIn("fn couplet_main()", copy)   # the program of the copy is Hunt's own
        self.assertEqual((self.root / "mine/src/lib.rt").read_text(), self.SOURCE)
        self.assertIsNone(runner.broken)

    def test_only_the_program_itself_gets_another_name(self):
        """Two programs in one run would each bring an allocator. But a method or a word in a text must stay as it is, or other code runs."""
        source = """const PROGRAM: &str = "fn main() {}";   // fn main() {}
impl Page { pub fn main(&self) -> u8 { self.main() } }
fn main() { inner::main() }
"""
        self.crate(lib=source, inner="#![dialect(Rust)]\npub fn main() {}\n", bom="\ufeffpub fn g() {}\n", main="pub mod inner; pub mod bom;\n")
        (self.root / "mine/src/lib.rt").write_text("pub mod inner;\npub mod bom;\n" + source)
        texts = {rust: hunt.Runner(self.root / "mine", self.root / "plain", None, [], rust=rust).texts for rust in (False, True)}
        self.assertEqual(texts[False]["lib.rt"], "pub mod inner;\npub mod bom;\n" + source.replace("\nfn main()", "\nfn couplet_main()"))
        self.assertIn("pub fn main() {}", texts[False]["inner.rt"])
        # Rust's dialect, which gives Rust's own words: a file says it once, and after a byte order mark.
        self.assertEqual([texts[True][file].count("dialect(Rust)") for file in ("lib.rt", "inner.rt", "bom.rt")], [1, 1, 1])
        self.assertEqual(texts[True]["bom.rt"], "\ufeff#![dialect(Rust)] pub fn g() {}\n")

    def test_a_crate_that_does_not_compile(self):   # that isn't the fault of one function, so there's nothing to say about each
        _, runner = self.runner("fn oops() -> bool { 1u8 }\n")
        self.assertEqual((runner.functions, runner.dropped, runner.broken), ([], {}, "expected `bool`, found `u8`"))

    def test_it_goes_on_after_an_input_that_stops_the_program(self):
        f, runner = self.runner()
        ran = runner.feed(f, [{"x": n} for n in (1, 255, 2, 7, 9, 3, 9)])
        self.assertEqual([(at["x"], answer, stop and stop["name"]) for at, answer, stop in ran],
                         [(1, 2, None), (255, None, "Overflow"), (2, 3, None), (7, None, "ran out of steps"), (9, None, "exited with status 1"), (3, 4, None), (9, None, "exited with status 1")])
        self.assertEqual((ran[1][2]["kind"], ran[1][2]["in"], ran[1][2]["what"]), ("fault", "next", hunt.FAULTS["Overflow"]))
        self.assertEqual(hunt.Runner.stop(runner, "aborted: UserAbort\n  thread 0, in core::process::abort at [1]: an abort\n  thread 0, in mine::next at [3, 1]: a call\n"
                                          "  thread 0, in mine::couplet_hunt::arms at [2]: a call", "")["steps"], ["[1]", "[3, 1]"])
        with self.assertRaisesRegex(c.CoupletError, "its answers are missing"):   # silence isn't an answer
            runner.feed(f, [{"x": 1}, {"x": 77}])
        # After enough of them, it leaves it at that. One that doesn't end takes long, so it counts for more.
        self.assertEqual(len(runner.feed(f, [{"x": 255}] * 9, stops=2)), 2)
        self.assertEqual(len(runner.feed(f, [{"x": 7}] * 9)), 3)
        # A single input can make the interpreter give up without a word. The others still count.
        ran = runner.feed(f, [{"x": n} for n in (1, 2, 3, 88, 4, 5, 6)])
        self.assertEqual([(at["x"], answer) for at, answer, _ in ran], [(1, 2), (2, 3), (3, 4), (88, None), (4, 5), (5, 6), (6, 7)])
        self.assertEqual((ran[3][2]["kind"], ran[3][2]["what"]), ("other", "the interpreter gave up without a word"))
        self.assertEqual(len(runner.feed(f, [{"x": 88}] * 9)), 3)
        # Each function has its time.
        runner.spent["next"] = hunt.SECONDS
        self.assertEqual(runner.feed(f, [{"x": 1}]), [])

    def test_how_a_run_ended(self):
        def stop(end, out="", err="", name="mine", others=()):
            found = hunt.Runner.stop(SimpleNamespace(pieces=hunt.Pieces(name, "rattle", [], [], others)), end, err, out)
            return found and (found["kind"], found["what"], found["in"], found["place"])
        mine, door = "\n  in mine::a::impl-Pair::f at src/a.rt:3:1", "\n  in mine::couplet_hunt::arms at src/lib.rt:9:1"
        self.assertIsNone(stop("returned 0"))
        self.assertEqual(stop("faulted: DivisionByZero" + mine + door), ("fault", "a division by zero", "a::Pair::f", None))
        self.assertEqual(stop("aborted: UserAbort" + mine + door, "0\npanicked at made up: this\n", "panicked at src/a.rt:6:3:\nno room\n"),
                         ("panic", "panics: no room", "a::Pair::f", ("a.rt", 6)))
        self.assertEqual(stop("aborted: UserAbort" + mine + door)[:2], ("panic", "panics"))   # some of them say nothing
        self.assertEqual(stop("aborted: StackOverflow" + mine + door)[:2], ("end", "runs out of stack"))
        self.assertEqual(stop("deadlocked\n  thread 0, in std::sync::futex::wait at [4]: an assignment" + mine + door)[:3], ("end", "waits forever", "a::Pair::f"))
        # What stops in the door or says nothing about the function isn't a find.
        for end in ("faulted: Overflow" + door, "faulted: SomethingNew" + mine + door, "needs a system call that it doesn't have" + mine + door, ""):
            self.assertEqual(stop(end)[0], "other")
        self.assertIn("like a function in C", stop("faulted: UnknownItem(ItemId { hash: 81 })" + mine + door)[1])
        # It can go wrong in a crate below this one, or in a thread. The interpreter's own names for impl blocks and closures stay out.
        below = "\n  in core::slice::impl-T::get at core.rt:1:1\n  thread 0, in low::impl-P-3::more at [2]: an assignment"
        self.assertEqual(stop("faulted: Overflow" + below + mine + door)[2], "low::P::more")
        self.assertEqual(stop("faulted: Overflow" + below + door)[0], "other")
        self.assertEqual(stop("faulted: Overflow\n  thread 1, in mine::worker at [2]: an assignment")[2], "worker")
        # Rattle's own library has a crate called `arena`, but a project can have one, too.
        shelf, call = "\n  in arena::take at src/lib.rt:3:1", "\n  in mine::couplet_hunt::arms at src/lib.rt:9:1"
        self.assertEqual([stop("faulted: Overflow" + shelf + mine + door, others=others)[2] for others in ([], ["arena"])], ["a::Pair::f", "arena::take"])
        self.assertEqual(stop("faulted: Overflow" + shelf + call.replace("mine", "arena"), name="arena")[:3], ("fault", hunt.FAULTS["Overflow"], "take"))
        for path, name in [("a::impl-One-2::next", "a::One::next"), ("impl-fmt-Display-for-One::fmt", "One::fmt"), ("impl-One-3::mapped::closure-1::FnOnce::call_once", "One::mapped"),
                           ("impl-Stack-T::push", "Stack::push"), ("a::plain", "a::plain")]:
            self.assertEqual(hunt.plain_path(path), name)

    def test_the_first_error_in_what_the_compiler_said(self):
        for text, said in [("warning: x\n error: no `f` here\n --> a.rt:1:1", "no `f` here"), ("error[borrow-conflict]: this is borrowed", "this is borrowed"), ("  Checking the kit\ncargo rattle: no `x`", "no `x`"), ("what\nelse", "what"), ("", "no word why"),
                           ("Traceback (most recent call last):\n  File \"x\", line 1\nFileNotFoundError: no `rattle`\n", "FileNotFoundError: no `rattle`")]:
            self.assertEqual(hunt.first_error(text), said)

    def test_why_a_crate_does_not_build(self):
        for text, said in [("error: expected `u8`\n --> src/a.rt:7:5\n", "it doesn't build: expected `u8` (src/a.rt:7)"),
                           ("error: unknown option `--x`\nhelp: this compiler does not know `--x`: the compiler is older. Use the two of one package (see DOCS.md)\n",
                            "it doesn't build: unknown option `--x`, because the compiler is older. Use the two of one package"),
                           ("error: no crate `low`\n", "it doesn't build: no crate `low`")]:
            self.assertEqual(hunt.no_build(text), said)

    def test_the_words_that_compile_a_crate_to_run_it(self):
        words = ["interface", "--crate-name", "mine", "--threads", "4", "--interface", "a.rti", "--output", "x.rti", "--codegen-output", "x.rtc", "src/lib.rt"]
        self.assertEqual(hunt.for_running(words, "mine.rtm", lambda word: word.replace("a.rti", "kept/a.rti")),
                         ["mir", "--crate-name", "mine", "--interface", "kept/a.rti", "--output", "mine.rtm", "src/lib.rt"])


    def test_what_the_crates_own_rule_says_goes_to_the_compiler(self):
        # Its features and the like can change what its code does, so the copy that runs needs them, too.
        crate, calls = self.root / "mine", []
        self.crate(lib="pub fn f(x: u8) -> u8 { x }\n")
        (crate / "BUILD.bazel").write_text(f'load("{c.RULES["rattle_library"]}", "rattle_library")\n'
                                           'rattle_library(name = "mine", crate_features = ["loud"], debug_assertions = False, large = True, deps = [":low"])\n')
        said = {"compiler": "out/rattle", "words": ["--crate-name", "mine", "--feature", "mine/loud", "--interface", "out/low.rti", "--codegen-interface", "out/low.rtc"], "ready": ["out/low.rtm"]}

        def run(command, timeout, cwd):
            calls.append(command)
            (self.root / "bin/work/mine__skim/pieces").mkdir(parents=True, exist_ok=True)
            (self.root / "bin/work/mine__skim/pieces/mine.json").write_text(json.dumps(said))
            return SimpleNamespace(returncode=0, stdout=f"bazel-bin: {self.root}/bin\nexecution_root: /exec\n", stderr="")

        with patch.object(c, "in_checkout", lambda path: True), patch.object(c, "ROOT", self.root), patch.object(c, "run_group", run):
            door, copy = hunt.NextDoor(crate), self.root / "work/mine"
            (copy / "proofs").mkdir(parents=True)
            (copy / "BUILD.bazel").write_text((crate / "BUILD.bazel").read_text())
            door.open(copy)
            pieces = hunt.pieces_of_checkout(door, "mine")
        self.assertEqual(calls[0], ["bazel", "build", "--check_visibility=false", "//work/mine__skim/pieces:mine"])
        self.assertIn("""pieces(name = "mine", crate_features = ['loud'], debug_assertions = False, deps = ['//work/mine:low'])""",
                      (door.folder / "pieces/BUILD.bazel").read_text())
        self.assertEqual((pieces.compiler, pieces.ready, pieces.words[:4]), ("/exec/out/rattle", ["/exec/out/low.rtm"], said["words"][:4]))
        self.assertEqual(pieces.below, ["--interface", "/exec/out/low.rti", "--codegen-interface", "/exec/out/low.rtc"])   # all that Hunt's own program needs
        self.assertEqual(pieces.words[4:], pieces.below)


class Inputs(Hunt):
    def test_the_numbers_in_a_text(self):
        for text, numbers in [("x ≤ 100 × y < 2 ^ 32", [100, 2 ** 32]), ("1 << 5, 0xff_u8, 1_000", [32, 255, 1000]), ("u8::MAX i16::MIN", [255, 2 ** 15]),
                              ("in_x0 couplet7", []), ("3 3 4", [3, 4]), ("x + 0_010 + 010", [10]), ("s.1 + xs[..16], for 5..=9", [16, 5, 9])]:
            self.assertEqual(hunt.numbers_said(text), numbers, text)
        self.assertEqual(hunt.letters_said(r"""fn f<'a, 'b>(x: &'a u8) { b'G' | 'G' | b'\n' | b'\'' | '\\' | b'\x1f' | '\u{e9}' | 'ü' }"""),
                         [71, 10, 39, 92, 31, 233, 252])

    def test_what_a_function_names(self):
        f = self.crate(lib='const MOST: usize = 40;\nconst OTHER: u8 = 9;\npub fn f(s: &[u8], x: u16) -> bool { // 77\n    s == b"key" && s.len() < MOST && x > 500\n}\n')["f"]
        said = self.said(f, "in_x ≤ 600")
        self.assertEqual(said.near, [600, 500, 40])   # a constant only if it's named, and nothing from a comment
        self.assertEqual(said.texts, ["key"])
        f = self.crate(lib="pub fn f(s: &[u8], x: u16) -> bool { s[0] == b'=' && x == b'B' as u16 + 5 }\n")["f"]
        self.assertEqual((self.said(f).near, self.said(f).texts), ([0, 5, 61, 66], ["=B"]))

    def test_the_fewest_steps_first(self):
        columns = [[0, 1, 2], ["a", "b"], [False]]
        rows = hunt.mixed(columns, 99)
        self.assertEqual(rows[:5], [(0, "a", False), (1, "a", False), (0, "b", False), (2, "a", False), (0, "a", False)])
        self.assertEqual(set(rows), set(itertools.product(*columns)))
        self.assertEqual(hunt.mixed([[1], []], 9), [])
        self.assertLessEqual(len(hunt.mixed([list(range(50))] * 6, 100)), 6 * 49 + 1 + 50)   # and no more than it was asked for

    def test_values_fit_their_type(self):
        f = self.crate(lib=Doors.TYPES + "pub fn f(p: Pair, m: Move) -> u8 { if 300 > 7 { 1 } else { 0 } }\n")["f"]
        said, dice = self.said(f), random.Random(1)
        for rust in ("u8", "i8", "u128", "i128", "usize", "bool", "char", "Pair", "Move", "[u8; 3]", "[u8; 0]", "&[u8]", "Vec<i16>", "Option<Vec<bool>>", "String", "(u8, char)", "()"):
            found = hunt.values(rust, said)
            by_chance = [hunt.by_chance(rust, dice, found) for _ in range(60)]
            self.assertTrue(found and all(c.fits(rust, v, 64) for v in found + by_chance), rust)
            self.assertEqual(len(found), len({json.dumps(v) for v in found}), rust)
        self.assertIn(7, hunt.values("u8", said))
        self.assertNotIn(300, hunt.values("u8", said))
        # A file with many numbers doesn't push out what is worth trying in every list.
        f = self.crate(lib="const A: [u8; 9] = [11, 22, 33, 44, 55, 66, 77, 88, 99];\npub fn f(xs: &[u8]) -> bool { xs.len() == 70 }\n")["f"]
        found = hunt.values("&[u8]", self.said(f))
        self.assertEqual([v for v in ([], [0], [255], [0, 0, 0, 0], [0] * 70, [0] * 71, [0] * 69, [0] * 16) if v not in found], [])

    def test_what_a_requires_says_about_numbers(self):
        at = {"x": 5, "xs": [1, 2], "p": {"lo": 3, "hi": 9}, "i": ["negsuc", 1], "b": "true"}
        for text, broken in [("in_x ≤ 5", 0), ("in_x < 5", 1), ("suc in_x ≤ 5", 1), ("Lift {0, 𝓁} (in_x < length in_xs.now × in_p.lo ≤ in_p.hi)", 1),
                             ("record { low : in_x ≤ 4 ; high : in_p.hi < 2 ^ 3 + 1 }", 2), ("Path ℕ (in_x % 2) 1", 0), ("Path Bool in_b true → ⊥", 1),
                             ("in_i <ℤ pos 0", 0), ("(in_x + 1) * 2 ≤ 11", 1), ("in_x - 9 ≤ 0", 0), ("in_x / 0 ≤ 0", 0), ("", 0),
                             ("Lift {0, 𝓁} (Path ℕ (length in_xs.now) 0 × Path ℕ in_x 0 → ⊥)", 0), ("Path ℕ (length in_xs.now) 2 × Path ℕ in_x 5 → ⊥", 1),
                             ("in_x ≤ 4 ⊎ in_x ≤ 5", 0), ("(in_x ≤ 4 ⊎ in_x ≤ 3) × in_x ≤ 1", 2), ("(Path Bool in_b true → in_x < 5) × in_x ≤ 5", 1),
                             ("Path Bool in_b false → Path ℕ in_x 0 → ⊥", 0), ("in_x < 2 ^ usize_bits", 0)]:
            limits = hunt.Limits(text)
            self.assertTrue(limits.whole, text)
            self.assertEqual(limits.broken(at), broken, text)
        # It leaves out what it can't read, and says so. Then AnTT gets asked about fewer inputs.
        for text, broken in [("Sorted in_xs × in_x ≤ 4", 1), ("(i : ℕ) → i < length in_xs → i < 9", 0), ("in_x ≤ 4 ⊎ Sorted in_xs", 0)]:
            limits = hunt.Limits(text)
            self.assertFalse(limits.whole, text)
            self.assertEqual(limits.broken(at), broken, text)

    def test_the_inputs_for_a_function(self):
        found = self.crate(lib="pub fn f(xs: &[u8], ys: &[u8], n: usize) -> u8 { 0 }\npub fn none() -> u8 { 0 }\n")
        f, limits = found["f"], hunt.Limits("Path ℕ (length in_xs.now) (length in_ys.now) × in_n < length in_xs.now")
        rows = hunt.inputs_for(f, self.said(f), limits)
        self.assertTrue(200 < len(rows) <= hunt.INPUTS)
        self.assertTrue(all(len(at["xs"]) == len(at["ys"]) > at["n"] for at in rows))
        self.assertEqual(len({json.dumps(at) for at in rows}), len(rows))
        self.assertEqual(rows, hunt.inputs_for(f, self.said(f), limits))   # the same ones every time
        self.assertEqual(hunt.inputs_for(found["none"], self.said(found["none"]), hunt.Limits("")), [{}])
        self.assertEqual(hunt.inputs_for(f, self.said(f), hunt.Limits("in_n < 0")), [])

    def test_more_inputs_beside_a_rare_answer(self):
        f = self.crate(lib="pub fn f(a: u8, b: u8) -> Option<u8> { None }\n")["f"]
        ran = [({"a": n, "b": 0}, ["None"], None) for n in range(40)] + [({"a": 50, "b": 60}, ["Some", 1], None)]
        deeper = hunt.Deeper(f, self.said(f), hunt.Limits("in_a ≤ 60"), 99)
        rows = deeper.more(ran)
        self.assertTrue(rows and all((at["a"] == 50) + (at["b"] == 60) >= 1 and at["a"] <= 60 for at in rows))
        self.assertEqual(len({json.dumps(at) for at in rows + [at for at, *_ in ran]}), len(rows) + len(ran))   # all of them are new
        self.assertEqual(deeper.more(ran), [])   # and once is enough
        more = ran + [({"a": 51, "b": 60}, ["Some", 1], None)] * 30   # still rare, because the first ones say what is
        self.assertTrue(deeper.more(more) and deeper.used == [{"a": 50, "b": 60}, {"a": 51, "b": 60}])
        self.assertEqual(hunt.Deeper(f, self.said(f), hunt.Limits(""), 99).more(ran[:40]), [])
        self.assertEqual(hunt.shape(["Some", {"a": 3, "b": 0}, ["negsuc", 4], [], [1], "true"]), ["Some", {"a": 1, "b": 0}, "negsuc", 0, 1, "true"])
        self.assertEqual(hunt.told({"x": ["negsuc", 4], "result": ["Ok", {"0": 7, "1": [1, 2]}, "true"]}),
                         {".x": -5, ".result": "Ok", ".result.Ok.0.0": 7, ".result.Ok.0.1": 2, ".result.Ok.1": "true"})

    def test_what_counts_as_a_rare_end(self):
        """A number with only a few different values is often a code. Of any other, only zero is special. Panics count by their place."""
        f = self.crate(lib="pub fn f(a: u8) -> (u8, u8) { (a, 0) }\n")["f"]
        rare = lambda ran: hunt.Deeper(f, self.said(f), hunt.Limits(""), 99).rare(ran)
        ran = [({"a": n}, {"0": n + 1, "1": 0}, None) for n in range(30)]
        self.assertEqual(rare(ran), [])
        self.assertEqual(rare(ran + [({"a": 40}, {"0": 3, "1": 2}, None)]), [[{"a": 40}]])
        self.assertEqual(rare(ran + [({"a": 41}, {"0": 0, "1": 0}, None)]), [[{"a": 41}]])
        some = [({"a": n}, ["Err", 1 if n < 88 else 2], None) for n in range(100)]   # nothing is that rare here, so a code that fewer than half have will do
        self.assertEqual(rare(some), [[{"a": n} for n in range(88, 100)]])
        self.assertEqual(rare(some + [({"a": 100}, ["Err", 3], None)]), [[{"a": 100}]])
        self.assertEqual(rare([({"a": n}, max(n - 30, 0), None) for n in range(100)]), [])   # a zero isn't worth that
        at = lambda n, kind, *steps: ({"a": n}, None, {"kind": kind, "steps": list(steps)})
        self.assertEqual(rare([at(1, "panic", "[1]"), at(2, "panic", "[1]"), at(3, "panic", "[2]"), at(4, "fault", "[3]")]), [[{"a": 3}]])

    def test_a_text_that_is_checked_step_by_step(self):
        """Almost every input stops at the first check. Hunt has to build on the few that get further."""
        f = self.crate(lib="pub fn f(b: &[u8]) -> u8 { let (x, y) = (b'#', b';'); assert!(b.len() == 3); assert!(b[0] == x); assert!(b[2] == y); b[1] - b'0' }\n")["f"]
        f.never_panics, said, limits = False, self.said(f), hunt.Limits("")

        def feed(f, rows, stops):
            ran = []
            for at in rows:
                b = at["b"]
                step = 1 if len(b) != 3 else 2 if b[0] != 35 else 3 if b[2] != 59 else 4 if b[1] < 48 else None
                ran.append((at, None, {"kind": "fault" if step == 4 else "panic", "what": "", "steps": [f"[{step}]"]}) if step else (at, b[1] - 48, None))
                if sum(stop is not None for *_, stop in ran) == stops:
                    break
            return ran
        judge = SimpleNamespace(read={"f": (f, ("Unit", "", ""), None)}, late=set(), twice=lambda *_, **__: (set(), {}), ask=lambda *_, **__: (set(), {}))
        deeper = hunt.Deeper(f, said, limits, 250)
        runner, more = SimpleNamespace(feed=feed, spent=collections.Counter()), lambda name, ran: deeper.more(ran)
        found = [hunt.try_out(judge, runner, {"f": hunt.inputs_for(f, said, limits)}, {"f": said}, some)["f"].bad() for some in (None, more)]
        self.assertEqual([len(some) > 0 for some in found], [False, True])

    def test_what_the_code_compares_one_place_with(self):
        f = self.crate(lib="""const END: u8 = 0x3b;
            pub fn f(b: &[u8]) -> bool { if b.len() < 6 { return false; } b[0] == b'#' && (b[1] == b'+' || b[ 1 ] != 45) && END == b[3] && b[4] == END && b[5] != '\\n' }\n""")["f"]
        said = self.said(f)
        self.assertEqual(said.heads, [{0: 35, 1: 43, 4: 59, 5: 10}, {0: 35, 1: 45, 4: 59, 5: 10}])
        rows = hunt.values("&[u8]", said, 99)
        self.assertTrue(all(row in rows for row in ([35, 43, 0, 0, 59, 10], [35, 45, 0, 0, 59, 10], [35, 43, 0, 0, 59, 10, 0])))
        self.assertFalse(any(row[:1] == ["35"] for row in hunt.values("&[bool]", said, 99)))   # these are no numbers

    def test_long_texts_of_the_letters_that_the_code_names(self):
        found = self.crate(lib="".join(f"pub fn f{n}(s: {rust}) -> bool {{ s.len() <= 5 && s.bytes().all(|c| c >= b'0' && c <= b'9') }}\n" for n, rust in enumerate(("&str", "&[u8]"))))
        for name, rust in ("f0", "&str"), ("f1", "&[u8]"):
            rows = hunt.values(rust, self.said(found[name]), 75)
            self.assertEqual([some for some in ([48] * 5, [57] * 5, [57] * 6) if some not in rows], [])

    def test_what_a_called_function_names(self):
        f = self.crate(lib="const FAR: u8 = 91; fn no() -> u8 { 77 }\nfn step(c: u8) -> bool { c == b'\\n' || c == 58 }\npub fn f(b: &[u8]) -> bool { b.len() > 0 && step(b[0]) }\n")["f"]
        said = self.said(f)
        self.assertEqual([said.near, said.numbers[:5]], [[0], [0, 10, 58, 91, 77]])
        self.assertTrue(all([n] in hunt.values("&[u8]", said, 99) for n in (10, 58, 77, 91)))

    def test_a_number_right_at_a_limit(self):
        """Mistakes are often at the edge, as with `i <= xs.len()`. So some inputs put a number right at what the code works out."""
        f = self.crate(lib="pub fn f(xs: &[u8], i: usize, cap: u8, spent: u8) -> u8 { if i <= xs.len() { cap - spent } else { 0 } }\n")["f"]
        ways, at = hunt.moves(f, self.said(f)), {"xs": [7, 8, 9], "i": 0, "cap": 9, "spent": 4}
        near = [there for way in ways if (there := way(at))]
        self.assertEqual([row for row in (dict(at, i=2), dict(at, i=3), dict(at, i=4), dict(at, spent=8), dict(at, spent=9), dict(at, spent=10)) if row not in near], [])
        self.assertTrue(all(sum(here[p] != at[p] for p in at) <= 1 for here in near))
        rows = hunt.inputs_for(f, self.said(f), hunt.Limits(""))
        self.assertTrue(sum(len(row["xs"]) == row["i"] > 0 for row in rows) >= 5 and len(rows) == hunt.INPUTS)

    def test_values_one_step_away(self):
        f = self.crate(lib=Doors.TYPES + "pub fn f(p: Pair, v: Move, xs: &[u8]) -> bool { xs[0] == b'#' || xs[1] == 200 }\n")["f"]
        said = self.said(f)
        found = hunt.beside("&[u8]", [7, 8], said)
        self.assertEqual(found[:4], [[35, 8], [7, 35], [0, 8], [7, 0]])   # letters, then other numbers from the code
        self.assertEqual([v for v in ([7, 200], [7, 8, 35], [8], [7]) if v not in found], [])
        self.assertEqual({len(v) for v in hunt.beside("[u8; 2]", [7, 8], said)}, {2})
        self.assertIn({"lo": 200, "hi": ["pos", 5]}, hunt.beside("Pair", {"lo": 3, "hi": ["pos", 5]}, said))
        self.assertIn(["To", 200, "true"], hunt.beside("Move", ["To", 5, "true"], said))
        self.assertEqual((hunt.beside("Move", ["Stay"], said), hunt.beside("&[u8]", [], said)[0]), ([], [35]))

    def test_values_with_less_to_read(self):
        f = self.crate(lib=Doors.TYPES + "pub fn f(p: Pair, v: Move, xs: &[u8]) -> u8 { 0 }\n")["f"]
        for rust, value, some in [("u8", 255, [0, 9, 99]), ("i8", ["negsuc", 99], [["pos", 0], ["negsuc", 0], ["negsuc", 98]]), ("bool", "true", ["false"]), ("char", 0x10ffff, [97]),
                                  ("Pair", {"lo": 40, "hi": ["pos", 0]}, [{"lo": 9, "hi": ["pos", 0]}]), ("Option<u8>", ["Some", 40], [["None"], ["Some", 9]]),
                                  ("Move", ["To", 50, "true"], [["Stay"], ["To", 50, "false"]]), ("&[u8]", [70, 80, 90], [[70], [80, 90], [70, 90], [70, 9, 90]]),
                                  ("[u8; 2]", [70, 80], [[9, 80]]), ("&str", [98], [[], [9]])]:
            found = hunt.smaller(rust, value)
            self.assertEqual([v for v in some if v not in found], [], (rust, found))
            self.assertTrue(all(c.fits(rust, v, 64) for v in found), rust)
        self.assertEqual((hunt.smaller("()", {}), hunt.smaller("[u8; 0]", []), f.name), ([], [], "f"))
        f = self.crate(lib="pub fn f(xs: &[u8], ys: &[u8], i: usize) -> u8 { 0 }\n")["f"]
        found = hunt.lighter_inputs(f, {"xs": [70, 80, 90], "ys": [7, 8, 9], "i": 1})
        for at in ({"xs": [80], "ys": [7, 8, 9], "i": 0}, {"xs": [70, 90], "ys": [7, 9], "i": 1}, {"xs": [70], "ys": [7], "i": 1}):   # an index and its list, or two lists
            self.assertIn(at, found)
        self.assertEqual(found, sorted(found, key=lambda at: hunt.heavy(f, at)))
        f = self.crate(lib="pub fn f(xs: &[u8], i: usize, j: usize) -> u8 { 0 }\n")["f"]   # two numbers for the same place
        self.assertIn({"xs": [80], "i": 0, "j": 0}, hunt.lighter_inputs(f, {"xs": [70, 80, 90], "i": 1, "j": 1}))

    def test_the_lightest_input_comes_first(self):
        self.assertEqual(sorted([[1, 1, 1], [], [200], [0]], key=lambda v: hunt.weight("&[u8]", v)), [[], [0], [200], [1, 1, 1]])
        self.assertLess(hunt.weight("i8", ["pos", 1]), hunt.weight("i8", ["negsuc", 0]))


class Clauses(Hunt):
    def fit(self, source, good, bad, contract=""):
        f = self.crate(lib=source)["f"]
        names = [p for p, _ in f.params]
        rows = [[dict(zip(names, row)) for row in some] for some in (good, bad)]
        ideas = hunt.fitting(f, self.said(f, contract), *rows)
        for idea in ideas:
            self.assertEqual([all(hunt.holds(idea, at) for at in rows[0]), any(hunt.holds(idea, at) for at in rows[1])], [True, False])
        return ideas and ideas[0][0] or None

    def test_the_plainest_clause_that_fits(self):
        one, two = "pub fn f(x: u8) -> u8 { x }\n", "pub fn f(a: u32, b: u32) -> u32 { a }\n"
        lists = "pub fn f(xs: &[u8], ys: &mut [u8], n: usize) -> u8 { 0 }\n"
        for source, good, bad, clause in [
                (one, [[0], [100]], [[130], [255]], "x < 128"),   # nothing between 100 and 130 was run, and this is the round number there
                (one, [[0], [100]], [[101], [255]], "x < 101"),
                (one, [[1], [9]], [[0]], "0 < x"),
                (two, [[1, 2 ** 32 - 2], [5, 5]], [[1, 2 ** 32 - 1], [2 ** 31, 2 ** 31]], "a + b < 2 ^ 32"),
                (two, [[0, 0], [1, 5], [7, 7]], [[1, 0], [9, 3]], "a ≤ b"),
                (two, [[4, 4], [0, 0]], [[4, 5], [5, 4]], "a ≡ b"),
                (lists, [[[1], [], 0], [[1, 2], [3], 9]], [[[], [1], 4], [[], [], 0]], "0 < length xs.now"),
                (lists, [[[], [1, 2], 2], [[7], [], 0]], [[[], [1, 2], 3], [[7], [], 1]], "n ≤ length ys.old"),
                ("pub struct P { lo: u8, hi: u8 }\npub fn f(p: P) -> u8 { 0 }\n", [[{"lo": 1, "hi": 1}], [{"lo": 0, "hi": 7}]], [[{"lo": 3, "hi": 2}], [{"lo": 1, "hi": 0}]], "p.lo ≤ p.hi"),
                ("pub struct M(u16);\npub fn f(m: M) -> u8 { 0 }\n", [[{"field-0": 0}], [{"field-0": 255}]], [[{"field-0": 256}]], "m.field-0 < 256"),
                # A sum that stands in the code goes first, and a number from the code, too.
                ("pub fn f(xs: &[u8], i: usize) -> u8 { xs[i + 3] }\n", [[[1] * 4, 0], [[1] * 9, 5]], [[[1] * 3, 0], [[1] * 9, 6]], "i + 3 < length xs.now"),
                ("pub fn f(x: u8) -> u8 { 200 - x }\n", [[0], [200]], [[201], [255]], "x ≤ 200"),
                ("pub fn f(a: usize) -> usize { a * 3 }\n", [[0], [2 ** 64 // 3]], [[2 ** 64 // 3 + 1]], "a * 3 < 2 ^ usize_bits")]:
            self.assertEqual(self.fit(source, good, bad), clause)

    def test_two_clauses_if_one_does_not_do(self):
        found = self.fit("pub fn f(a: u8, b: u8) -> u8 { a }\n", [[5, 1], [0, 9], [127, 3]], [[5, 0], [0, 0], [128, 3], [255, 9]])
        self.assertEqual(set(found.split(" × ")), {"a < 128", "0 < b"})

    def test_nothing_if_nothing_simple_fits(self):
        self.assertIsNone(self.fit("pub fn f(x: u8) -> u8 { x }\n", [[1], [3], [5]], [[2], [4]]))
        self.assertIsNone(self.fit("pub fn f(b: bool) -> bool { b }\n", [["true"]], [["false"]]))
        self.assertIsNone(self.fit("pub fn f(x: u8) -> u8 { x }\n", [], [[1]]))   # nothing that works to compare with

    def test_a_clause_that_only_counts_when_there_is_something_to_do(self):
        source = "pub fn f(xs: &mut [u8], at: usize, n: usize) { for i in 0..n { xs[at + i] = 0; } }\n"
        good, bad = [[[1, 2], 0, 2], [[1, 2], 1, 1], [[], 5, 0], [[1], 9, 0]], [[[], 0, 1], [[1, 2], 1, 2], [[1, 2, 3], 3, 1]]
        self.assertEqual(self.fit(source, good, bad), "0 < n → at + n ≤ length xs.old")

    def test_what_the_code_works_out(self):
        types = "pub struct G { pub w: usize }\npub struct M(u32);\nconst ROW: usize = 16;\nfn at(g: &G, x: usize, y: usize) -> usize { y * g.w + x }\n"
        head = "pub fn f(g: &G, m: M, x: usize, y: usize, xs: &[u8]) -> usize"
        for body, terms in [
                ("{ (y - 1) * ROW }", ["y - 1", "(y - 1) * 16"]),
                ("{ let n = xs.len(); let mut k = 0; let j = n / 2 + x; xs[j + k] as usize }", ["length xs.now / 2", "length xs.now / 2 + x"]),
                ("{ x - (y - x) + (y as usize) }", ["y - x", "x - (y - x)", "x - (y - x) + y"]),
                ("{ (x << 3) + (y >> 2) + m.0 as usize }", ["x * 8", "y / 4", "x * 8 + y / 4", "y / 4 + m.field-0", "x * 8 + y / 4 + m.field-0"]),
                ("{ x * (y / 3) + (x + (y - 1)) }", ["y / 3", "y - 1", "x * (y / 3)", "x + (y - 1)", "x * (y / 3) + (x + (y - 1))"]),   # AnTT reads `x * y / 3` as `(x * y) / 3`
                ("{ xs[at(g, x, y)] as usize }", ["y * g.now.w", "y * g.now.w + x"]),
                ("{ x.max(y).min(3 * 4) + ((((", [])]:
            f = self.crate(lib=f"{types}{head} {{ 0 }}\n")["f"]
            said = self.said(f)
            said.code = said.code.replace("{ 0 }", body)
            if "at(" in body:
                self.assertNotIn("g.w", said.code)
                f = self.crate(lib=f"{types}{head} {body}\n")["f"]
                said = self.said(f)
            found = [term.text for term in hunt.terms_in(f, said) if term.said and term.size > 1]
            self.assertEqual(sorted(found, key=len), sorted(terms, key=len), body)
        places = hunt.places_in(f)
        self.assertEqual([(name, place.text) for name, place in places.items()], [
            ("g.w", "g.now.w"), ("m.0", "m.field-0"), ("x", "x"), ("y", "y"), ("xs.len()", "length xs.now")])
        at = {"g": {"w": 3}, "m": {"field-0": 4}, "x": 1, "y": 2, "xs": [7, 8]}
        self.assertEqual([place.get(at) for place in places.values()], [3, 4, 1, 2, 2])
        self.assertEqual([places["g.w"].put(at, 9)["g"], places["xs.len()"].put(at, 5)["xs"], places["xs.len()"].put(dict(at, xs=[]), 2)["xs"], at["g"]],
                         [{"w": 9}, [7, 8, 7, 8, 7], [0, 0], {"w": 3}])

    def test_inputs_that_tell_two_ideas_apart(self):
        f = self.crate(lib="pub fn f(xs: &mut [u8], i: usize, j: usize) { let kept = xs[i]; xs[i] = xs[j]; xs[j] = kept; }\n")["f"]
        good, bad = ([dict(zip(("xs", "i", "j"), row)) for row in some] for some in (
            [([1], 0, 0), ([1, 2], 0, 1), ([1, 2], 1, 0)], [([], 0, 0), ([1], 1, 0), ([1], 0, 1), ([1], 1, 1)]))
        ideas = [text for text, _ in hunt.fitting(f, self.said(f), good, bad)]
        self.assertTrue({"i < length xs.old × j < length xs.old", "i + j < length xs.old"} <= {*ideas})
        best, apart, yes, no = hunt.to_tell(f, self.said(f), hunt.Limits(""), good, bad, random.Random(1))
        self.assertTrue(any((at["i"] + at["j"] < len(at["xs"])) != (max(at["i"], at["j"]) < len(at["xs"])) for at in apart))
        self.assertEqual([all(hunt.holds(best, at) for at in yes), any(hunt.holds(best, at) for at in no)], [True, False])
        self.assertTrue(yes and no and not [at for at in apart + yes + no if at in good + bad])

    def suggested(self, source, works, how="fault", name="Overflow", contract="", wrong=lambda **_: False, no_other=lambda **_: True, before=(), ensures=True):
        """What Hunt suggests for f, if it stops wherever `works` says False. `wrong` is where `ensures` refuses its answer, or None where AnTT
        can't tell, `no_other` where it would refuse any other one, too, and `before` is what ran on the way to a lighter input: (input, how it
        failed or None), and its answer if that's not 0, which is always wrong."""
        f, stop, seen = self.crate(lib=source)["f"], {"kind": "fault", "name": "Overflow", "what": "", "in": "f", "place": None}, set()
        f.never_panics, f.has_ensures, ran = False, ensures, [[(at, *(answer or [0]), fault and {**stop, "name": fault}) for at, fault, *answer in before]]

        def feed(f, rows, stops=24):
            ran.append([(at, 0, None) if works(**at) else (at, None, stop) for at in rows])
            if sum(map(len, ran)) > 5000:
                raise c.CoupletError("couplet: over 60 seconds for one step")
            return ran[-1]

        def try_out(judge, runner, rows, said, more=None, first=0):
            tried = {name: hunt.Tried(f, feed(f, some), None if some else "nothing ran") for name, some in rows.items()}
            for row in tried.values():
                row.accepted, row.refused = [at for at, _ in row.answers if wrong(**at) is False], [(at, 0) for at, _ in row.answers if wrong(**at)]
                seen.update(("f", json.dumps(each)) for each in row.answers if ensures)
            return tried

        def ask(questions, label, **_):
            yes = set()
            for name, key, (word, at, answer) in questions:
                no = answer != 0 or wrong(**at)
                if {"accepted": no is False, "refused": no, "impossible": wrong(**at) is not False and no_other(**at)}[word]:
                    yes.add((name, key))
            return yes, {(name, key): [] for name, key, _ in questions if (name, key) not in yes}

        said, limits = self.said(f), hunt.Limits(contract)
        words = {word: lambda name, key, at, answer=0, *_, word=word: (name, key, (word, at, answer)) for word in ("accepted", "refused", "impossible")}
        judge = SimpleNamespace(read={"f": (f, ("Unit", "Unit", None), None)}, ask=ask, twice=ask, at_each=lambda *_: [], left=hunt.LIMIT, seen=seen, settled=set(), **words)
        runner = SimpleNamespace(feed=feed, spent=collections.Counter(), ran={"f": ran})
        with patch.object(hunt, "try_out", try_out):
            tried = try_out(judge, runner, {"f": hunt.inputs_for(f, said, limits)}, said)
            found = hunt.suggest(judge, runner, {"f": (tried["f"].bad()[0], {"kind": how, "name": name}, None)}, tried, {"f": said}, {"f": limits})
        if found:   # then AnTT has seen every answer that came back, or none if there's no `ensures` to compare them with
            back = {json.dumps(row) for some in ran for *row, fault in some if not fault}
            self.assertEqual(back - {key for _, key in seen}, set() if ensures else back)
        return found["f"][0] if found else None

    def test_the_clause_that_is_left(self):
        for source, works, clause in [
                ("pub fn f(xs: &mut [u8], i: usize, j: usize) { let kept = xs[i]; xs[i] = xs[j]; xs[j] = kept; }\n", lambda xs, i, j: max(i, j) < len(xs),
                 "i < length xs.old × j < length xs.old"),
                ("pub fn f(xs: &[u8], n: usize) -> u8 { xs[xs.len() - n] }\n", lambda xs, n: 0 < n <= len(xs), "0 < n × n ≤ length xs.now"),
                ("pub fn f(xs: &[u8], y: usize, x: usize) -> u8 { xs[y * 8 + x] }\n", lambda xs, y, x: y * 8 + x < len(xs), "y * 8 + x < length xs.now"),
                ("pub fn f(m: u8) -> u8 { DAYS[m as usize - 1] }\n", lambda m: 0 < m < 13, "0 < m × m < 13"),
                ("pub fn f(x: u8) -> u8 { x }\n", lambda x: x % 3 != 1, None)]:
            self.assertEqual(self.suggested(source, works), clause)

    def test_the_clause_for_the_few_inputs_that_a_requires_allows(self):   # all of them ran, so there's no new one to try it on
        self.assertEqual(self.suggested("pub fn f(n: u8) -> u32 { 1u32 << n }\n", lambda n: n < 32, contract="in_n ≤ 32"), "n < 32")

    def test_a_wrong_answer_gets_no_clause(self):   # the code can be at fault
        source = "pub fn f(x: u8) -> u8 { x + 1 }\n"
        self.assertEqual([self.suggested(source, lambda x: x < 255, how) for how in ("fault", "answer")], ["x + 1 < 256", None])
        for how in ("fault", "impossible"):   # unless no other answer would do, at any input with a wrong one
            self.assertEqual([self.suggested(source, lambda x: x < 255, how, wrong=lambda x: x in (253, 254), no_other=no_other) for no_other in (lambda x: True, lambda x: x != 254)],
                             ["x < 253", None])
        self.assertEqual([self.suggested(source, lambda x: x < 255, how, wrong=lambda x: {253: True, 254: None}.get(x, False)) for how in ("fault", "impossible")], [None, "x < 253"])
        self.assertEqual(self.suggested("pub fn f(x: u32) -> u32 { x + 1000 }\n", lambda x: True, "impossible", wrong=lambda x: 1000 <= x), "x < 1000")

    def test_a_wrong_use_of_memory_gets_no_clause(self):   # the interpreter only sees some of them
        source = "pub fn f(x: u8) -> u8 { x + 1 }\n"
        self.assertEqual([self.suggested(source, lambda x: x < 255, name=name) for name in ("Overflow", "UseAfterFree", "OutOfBounds", "InvalidValue")], ["x + 1 < 256", None, None, None])
        self.assertIsNone(self.suggested(source, lambda x: x < 255, before=[({"x": 255}, "OutOfBounds")]))   # not even if it's lighter to break in another way

    def test_a_clause_fits_all_that_ran_before(self):
        source = "pub fn f(x: u8) -> u8 { x + 1 }\n"
        self.assertEqual([self.suggested(source, lambda x: x < 255, before=[row]) for row in (({"x": 7}, None), ({"x": 7}, "Overflow"), ({"x": 255}, "Overflow"), ({"x": 255}, None))],
                         ["x + 1 < 256", None, "x + 1 < 256", None])

        for row, clause in (({"x": 7}, "x + 1 < 256"), ({"x": 255}, None)):   # without an `ensures`, coming back is all that counts
            self.assertEqual(self.suggested(source, lambda x: x < 255, before=[(row, None)], ensures=False), clause)

    def test_a_clause_lets_in_no_wrong_answer(self):
        """An input from the way to a lighter one can come back with an answer that AnTT hasn't seen yet."""
        source, before = "pub fn f(x: u32) -> u32 { x + 1 }\n", [({"x": 9999}, None)]
        for said, clause in [(False, "x + 1 < 2 ^ 32"), (True, None), (None, "x + 1 < 2 ^ 32")]:   # fine, wrong, or AnTT can't tell
            self.assertEqual(self.suggested(source, lambda x: x < 2 ** 32 - 1, before=before, wrong=lambda x: x == 9999 and said), clause)
        for answer, clause in [(0, "x + 1 < 2 ^ 32"), (1, None)]:   # AnTT has seen 0 for this input, and after other calls it can give 1
            self.assertEqual(self.suggested(source, lambda x: x < 2 ** 32 - 1, before=[({"x": 1}, None, answer)]), clause)
        source = "pub fn f(x: u32) -> u32 { x + 1000 }\n"   # and where no answer would do from 1000 on, it rules out none that works
        for said, clause in [(True, "x < 1000"), (False, None)]:
            self.assertEqual(self.suggested(source, lambda x: True, "impossible", before=before, wrong=lambda x: 1000 <= x and (x != 9999 or said)), clause)
        many = [({"x": x}, None) for x in range(2000, 2100)]   # AnTT has to see all of them, also once it refuses the first ones
        self.assertEqual(self.suggested(source, lambda x: True, "impossible", before=many, wrong=lambda x: 1000 <= x), "x < 1000")
        source = "pub fn f(x: u32) -> u32 { x + 1 }\n"   # and also where it can't tell for the others
        for bad, clause in [(2099, None), (None, "x + 1 < 2 ^ 32")]:
            self.assertEqual(self.suggested(source, lambda x: x < 2 ** 32 - 1, before=many, wrong=lambda x: x == bad or None), clause)

    def test_the_edge_between_inputs_that_work_and_ones_that_do_not(self):
        f = self.crate(lib="pub fn f(x: u32, y: u32) -> u32 { x }\n")["f"]
        f.never_panics = False
        stop = {"kind": "fault", "name": "Overflow", "what": "", "in": "f", "place": None}
        runner = SimpleNamespace(feed=lambda f, rows, stops: [(at, None, stop) if at["x"] > 99_999 else (at, 1, None) for at in rows])
        good, bad = [{"x": 1, "y": 3}], [{"x": 2 ** 32 - 1, "y": 3}]
        hunt.edges(f, runner, good, bad, hunt.Limits(""))
        self.assertEqual((max(at["x"] for at in good), min(at["x"] for at in bad)), (99_999, 100_000))

    def test_a_clause_that_does_not_build_leaves_the_others(self):
        found = self.crate(lib="pub fn f(x: u8) -> u8 { x }\npub fn g(x: u8) -> u8 { x }\npub fn h(x: u8) -> u8 { x }\n")
        copy, asked = self.root / "mine", []
        source = (copy / "src/lib.rt").read_text()

        class Judge(hunt.Judge):
            def twice(self, questions, label, split=True):
                text = (copy / "src/lib.rt").read_text()
                asked.append(text.count("requires"))
                return set() if "odd" in text else {(name, key) for name, key, _ in questions}, {}

        judge = Judge(copy, "mine", {name: (f, ("", "", ""), None) for name, f in found.items()})
        clauses = {name: (clause, [{"x": 1}], [{"x": 9}]) for name, clause in [("f", "x < 9"), ("g", "odd x"), ("h", "x < 8")]}
        self.assertEqual(sorted(hunt.confirmed(judge, clauses)), ["f", "h"])
        self.assertEqual(asked[0], 3)
        self.assertEqual((copy / "src/lib.rt").read_text(), source)   # and the copy is as it was


class Answers(Hunt):
    def test_what_a_function_promises(self):
        source = """CRATE
pub fn a() -> u8 { 0 }
#[total]
pub fn b() -> u8 { 0 }
#[partial]
/// Some words. #[total]

#[allow(
    dead_code
)] #[inline]
pub fn c() -> u8 { 0 }
pub fn d(x: u8) -> u8 panics_only_if { x ≡ 0 } { x }
pub fn e(x: u8) -> u8 total_if { x ≡ 0 } { x }
pub fn g(x: u8) -> u8 panics_only_if { ⊥ } { x }
pub fn h(spec: u8) -> u8 ensures { result ≡ spec } { spec }
pub fn i(x: u8) -> u8 ensures { result ≡ spec.same x } { x }
pub fn j(x: u8) -> u8 spec { λ run. run } { x }
"""
        # A clause of its own replaces what the crate says about panics, and #[partial] only takes back that every function is total. The crate can
        # say it anywhere in its root file, and a macro can have the same words in its own text. `spec` can be a name in a contract. The clause with
        # that name could say anything about panics, so nobody runs j.
        for crate, expected in [("", "bg"), ("#![never_panics]", "abceghi"), ("#![total]", "abeghi"), ("// #![total]", "bg"), ("#![total(derives)]", "bg"),
                                ("macro_rules! m { ($n:ident) => { mod $n { #![total] } }; }", "bg"), ("mod low;\nconst A: char = '{';\n# ! [ total ]", "abeghi")]:
            text = source.replace("CRATE", crate)
            found = self.crate(lib=text)
            for f in found.values():
                hunt.promises(f, text, text)
            self.assertEqual("".join(sorted(name for name, f in found.items() if f.never_panics and not f.skip)), expected, crate)
        self.assertIn("spec clause", found["j"].skip)
        found["a"].never_panics = False
        stops = [{"kind": kind} for kind in ("fault", "panic", "end", "other")]
        self.assertEqual([hunt.is_bad(found["b"], stop) for stop in stops], [True, True, False, False])
        self.assertEqual([hunt.is_bad(found["a"], stop) for stop in stops], [True, False, False, False])   # Rattle allows a panic

    def test_what_there_is_to_say_where_nothing_turned_up(self):
        f = self.crate(lib="pub fn f(x: u8) -> u8 ensures { result ≡ x } { x }\n")["f"]
        f.never_panics = False
        fault, panic = [{"kind": kind, "what": what} for kind, what in (("fault", "a division by zero"), ("panic", "panics: no"))]
        row = hunt.Tried(f, [({"x": 77}, None, panic), ({"x": 7}, None, panic), ({"x": 1}, 1, None)])
        self.assertEqual(list(row.notes()), ["at x=7 it panics: no"])   # the simplest one
        row.unclear, row.unread = "AnTT settled none of its 1 answers", 4
        self.assertEqual(list(row.notes()), ["at x=7 it panics: no", row.unclear, "Hunt can't read 4 of its answers"])
        self.assertEqual(list(hunt.Tried(f, [({"x": 99}, None, panic), ({"x": 3}, None, panic)]).notes()), ["none of them got to the end: at x=3 it panics: no"])
        slow = hunt.Tried(f, [({"x": 1}, 1, None), ({"x": 2}, None, {"kind": "other", "what": "the interpreter gave up"})], left=9, slow=True)
        self.assertEqual((list(slow.notes()), slow.stops), (["1 more was too much for the interpreter", "it's slow, so its time was up after that"], []))
        many = hunt.Tried(f, [({"x": n}, None, panic) for n in range(3, 27)] + [({"x": 1}, 1, None)], left=225)
        self.assertEqual(list(many.notes()), ["at x=3 it panics: no", "24 of them ended like that, so Hunt left 225 more out"])
        # It broke among other calls, but not in a run of its own, or it wouldn't be here.
        self.assertEqual(list(hunt.Tried(f, [({"x": 9}, None, fault), ({"x": 3}, None, panic)]).notes()), ["at x=9 it breaks, but only after other calls"])
        self.assertEqual(list(hunt.Tried(f, [({"x": 3}, 3, None)]).notes()), [])

    def test_the_inputs_to_go_on_with_after_many_stops(self):
        """A check at the start turns the same kind of input down again and again. What comes after it needs the others."""
        panic, no = {"kind": "panic", "what": "panics"}, lambda at: None
        for source, works in [("pub fn f(xs: &[u8], i: usize) -> u8 { assert!(i < xs.len()); xs[i] }\n", lambda xs, i: i < len(xs)),
                              ("pub fn f(x: Option<u8>, y: bool) -> u8 { x.unwrap() }\n", lambda x, y: x[0] == "Some")]:
            f = self.crate(lib=source)["f"]
            said = self.said(f)
            rows = hunt.inputs_for(f, said, hunt.Limits(""), 600)
            ran = [(at, 1 if works(**at) else None, None if works(**at) else panic) for at in rows[:40]]
            left = hunt.further(f, said, ran, rows[40:])
            self.assertTrue(len(left) > 50 and all(works(**at) for at in left[:50]))   # the ones that every idea lets through come first
            self.assertEqual(sum(works(**at) for at in left), sum(works(**at) for at in rows[40:]))   # and none of these gets lost
        f = self.crate(lib="pub fn f(b: &[u8]) -> u8 { assert!(b.len() == 5); b[0] }\n")["f"]   # if every kind stops, then one of each new length first
        said = self.said(f)
        rows = hunt.inputs_for(f, said, hunt.Limits(""))
        at = next(k for k, row in enumerate(rows) if len(row["b"]) == 5)
        left = hunt.further(f, said, [(row, None, panic) for row in rows[:at]], rows[at:])
        self.assertEqual(sorted(map(str, left)), sorted(map(str, rows[at:])))
        self.assertIn(5, [len(row["b"]) for row in left[:9]])

    def test_what_ensures_says_about_every_number(self):
        f = self.crate(lib="pub fn f(xs: &[u8]) -> bool ensures { (i : ℕ) → i < length xs.now → result ≡ true } { true }\n")["f"]
        ens = "(i : ℕ) → i < length in_xs.now → Path Bool result true"
        judge = hunt.Judge(self.root, "mine", {"f": (f, ("Unit", ens, ""), None)})
        facts = judge.at_each("f", {"xs": [4, 5, 6]}, "true")
        self.assertEqual([fact.split()[-1] for fact in facts], ["0", "1", "2"])
        self.assertEqual(judge.at_each("f", {"xs": []}, "true"), [])

    def test_which_answers_come_first(self):
        """There may be no time for all of them, so AnTT gets one of each kind by turns: a simple one or one by chance."""
        kinds = hunt.kinds_of([["None"]] * 90 + [["Some", n] for n in range(10)])
        self.assertEqual([json.dumps(kind) for kind in kinds[89:92]], ['[["", "None"]]', '[["", "Some"], [".Some.0", true]]', '[["", "Some"], [".Some.0", false]]'])
        self.assertEqual(hunt.kinds_of([3, 0, 4]), [[("", 3)], [("", 0)], [("", 4)]])   # so few of them can be codes
        line = hunt.by_turns(kinds, random.Random(7))
        self.assertEqual((line[:3], sorted(line)), ([0, 90, 91], list(range(100))))
        self.assertGreater(len([k for k in line[:40] if k > 90]), 8)
        self.assertEqual(hunt.by_turns([], random.Random(7)), [])

    def test_a_requires_counts_even_if_couplet_reads_nothing_in_it(self):   # as in f, whose contract takes one more argument
        found = self.crate(lib="pub fn f(x: u8) -> u8 where u8: Copy requires { x < 10 } { x }\npub fn g(x: u8) -> u8 { x }\n")
        asked, rows = [], {"f": [{"x": 255}], "g": [{"x": 255}]}
        judge = SimpleNamespace(read={name: (f, ("Unit {𝓁}", "Unit {𝓁}", None), None) for name, f in found.items()}, late=set(),
                                allowed=lambda name, key, at: (name, key, at), twice=lambda questions, *_, **__: asked.extend(questions) or (set(), {}))
        runner = SimpleNamespace(feed=lambda f, rows, stops: [(at, 0, None) for at in rows], spent=collections.Counter())
        tried = hunt.try_out(judge, runner, rows, {name: self.said(f) for name, f in found.items()})
        self.assertEqual((asked, {name: (len(row.answers), row.error is None) for name, row in tried.items()}), ([("f", 0, {"x": 255})], {"f": (0, False), "g": (1, True)}))

    def test_more_answers_once_most_are_settled(self):
        """AnTT gets a few answers first. If it can tell for some of them, it gets more and more, until its time for that is up. After a
        wrong one, only simpler ones are news."""
        f = self.crate(lib="pub fn f(x: u8) -> u8 ensures { result ≡ x } { x }\n")["f"]
        f.never_panics, rows = False, [{"x": n} for n in range(200)]

        class Judge:
            """Couplet's questions as plain words, and answers without AnTT."""
            read, late = {"f": (f, ("Unit", "Path U8 result in_x", ""), None)}, set()

            def __init__(self, wrong, open, cost=.01):
                self.wrong, self.open, self.cost, self.asked, self.left, self.seen, self.settled, self.order = wrong, open, cost, [], hunt.LIMIT, set(), set(), ""

            def accepted(self, name, key, at, answer):
                return name, key, ("fine", at["x"])

            def refused(self, name, key, at, answer, more=()):
                return name, key, ("wrong", at["x"])

            def at_each(self, name, at, answer):
                return []

            def twice(self, questions, label, extra=False):
                self.asked.append((label, len(questions)))
                self.order += "".join(name for name, _, (word, _) in questions if word == "fine")
                self.left -= self.cost * len(questions)
                yes = {(name, key) for name, key, (word, x) in questions if x not in self.open and (x in self.wrong) == (word == "wrong")}
                return yes, {(name, key): [] for name, key, _ in questions if (name, key) not in yes}

            def ask(self, questions, label, extra=False, most=None):
                return self.twice(questions, label)

        runner = SimpleNamespace(feed=lambda f, rows, stops: [(at, at["x"], None) for at in rows], spent=collections.Counter())
        judge = Judge(wrong={61, 130}, open=set())
        row = hunt.try_out(judge, runner, {"f": rows}, {})["f"]
        self.assertEqual(min(at["x"] for at, _ in row.refused), 61)
        self.assertEqual([at for at in row.accepted if at["x"] < 61], rows[:61])   # and nothing simpler is wrong
        self.assertEqual([some for some in judge.asked if some[1]][0], ("answers", 24))
        self.assertNotIn(("f", '[{"x": 131}, 131]'), judge.seen)
        yes, refused = hunt.settle(judge, {"f": [(at, at["x"]) for at in rows]}, 24, every=True)   # unless every one counts
        self.assertEqual((len(yes), refused, len(judge.seen)), (198, {("f", 61), ("f", 130)}, 200))
        row = hunt.try_out(Judge(wrong=set(), open=set()), runner, {"f": rows}, {})["f"]
        self.assertEqual((len(row.accepted), row.refused, row.unclear), (200, [], None))
        # It can't tell for most of them, so more would only take time.
        judge = Judge(wrong={100}, open={*range(196)} - {100})
        row = hunt.try_out(judge, runner, {"f": rows}, {})["f"]
        self.assertEqual(sum(n for label, n in judge.asked if label == "more"), 0)
        self.assertRegex(row.unclear, r"^AnTT settled \w+ of its 200 answers$")
        # Where every one counts, it still gets them all, but the other functions go first.
        judge, answers = Judge(wrong={100}, open={*range(196)} - {100}), [(at, at["x"]) for at in rows]
        judge.read = {"f": Judge.read["f"], "g": Judge.read["f"]}
        yes, refused = hunt.settle(judge, {"f": answers, "g": [(at, x) for at, x in answers if x > 195] * 30}, 24, 30, every=True)
        self.assertEqual((judge.order, refused), ("f" * 24 + "g" * 24 + "g" * 96 + "f" * 176, {("f", 100)}))
        # Each one takes half a second, so it gets as many more as fit into the time for that.
        judge = Judge(wrong=set(), open=set(), cost=.5)
        row = hunt.try_out(judge, runner, {"f": rows}, {})["f"]
        self.assertEqual([some for some in judge.asked if some[1]], [("answers", 24), ("more", 2 * hunt.EXTRA)])
        self.assertEqual(row.unclear, f"AnTT settled {24 + 2 * hunt.EXTRA} of its 200 answers")

    def test_a_slow_function_only_holds_up_itself(self):
        """AnTT gets the questions in one file, or in more of them if there are many. If a file takes too long or doesn't build, each
        function in it gets one of its own, and all of that within the time for the crate."""
        found = self.crate(lib="".join(f"pub fn {name}(x: u8) -> u8 {{ x }}\n" for name in ("a", "slow", "c", "odd", "e")))
        asked = []

        def asker(copy, target, log):
            def collect(lemmas, label):
                names = [f.name for f in lemmas.functions]
                asked.append((names, len(lemmas.ranges), c.CRATE_LIMIT))
                broken = "timeout" if "slow" in names else "build" if "odd" in names else None
                return {("e", 0): ["no"]} if "e" in names and not broken else {}, broken
            return None, collect

        judge = hunt.Judge(self.root, "mine", {name: (f, ("Unit", "", ""), None) for name, f in found.items()})
        questions = [(name, k, lambda tag, unfold: f"pub it{tag} : ⊤") for name in found for k in range(300)]
        with patch.object(c, "asker", asker), patch.object(c, "CRATE_LIMIT", 0):
            yes, no = judge.ask(questions, "all")
            self.assertEqual(yes, {(name, k) for name in ("a", "c", "e") for k in range(300)} - {("e", 0)})
            self.assertEqual((no, judge.late), ({("e", 0): ["no"]}, {"slow"}))
            self.assertEqual([(names, n) for names, n, _ in asked],   # at most 1,000 in one file
                             [(["a", "slow", "c"], 900), (["a"], 300), (["slow"], 300), (["c"], 300), (["odd", "e"], 600), (["odd"], 300), (["e"], 300)])
            self.assertLessEqual(asked[0][2], hunt.LIMIT / 4)   # so the slow one can't use up the time of the others
            self.assertGreater(asked[4][2], hunt.LIMIT / 3)
            asked.clear()
            self.assertEqual(judge.ask(questions, "all", split=False)[0], set())
            self.assertEqual(([(names, n) for names, n, _ in asked], judge.late), ([(list(found), 1500)], {*found}))
            judge.left = 0
            self.assertEqual(judge.ask(questions, "all"), (set(), {}))
            self.assertEqual(len(asked), 1)

    def test_a_proof_about_usize_bits_knows_its_two_values(self):
        lemma = "couplet-answer-grind-it ct = (omega, record { lower = grind }, grind, λ hr. grind (hr, a))"
        told = "couplet-answer-grind-it ct = (omega, record { lower = grind (usize_bits_cases) }, grind (usize_bits_cases), λ hr. grind (usize_bits_cases, hr, a))"
        self.assertEqual(hunt.sized(lemma, "Lift (x < 2 ^ usize_bits)", ""), told)
        self.assertEqual(hunt.sized(lemma, "Unit", "x < 2 ^ usize_bits"), told)
        self.assertEqual((hunt.sized(lemma, "Unit", ""), hunt.sized(told, "2 ^ usize_bits")), (lemma, told))

    def test_a_smaller_input_can_have_other_numbers_in_its_message(self):
        f = self.crate(lib="pub fn f(xs: &[u8], i: usize) -> u8 { xs[i] }\n")["f"]

        def feed(f, rows, stops=24):
            ends = [None if at["i"] < len(at["xs"]) else {"kind": "fault", "what": f"the len is {len(at['xs'])} but the index is {at['i']}", "in": "f", "place": None} for at in rows]
            return [(at, None if end else 0, end) for at, end in zip(rows, ends)]
        runner = SimpleNamespace(functions=[f], feed=feed, spent=collections.Counter(), pieces=None)
        judge = SimpleNamespace(read={"f": (f, ("Unit", "", ""), None)}, late=set(), twice=lambda *_, **__: (set(), {}), ask=lambda *_, **__: (set(), {}))
        with patch.object(hunt, "inputs_for", lambda *_: [{"xs": [70, 80], "i": 90}]), patch.object(hunt, "explain"), patch.object(hunt, "suggest", lambda *_: {}):
            entry = hunt.look(self.root / "mine", None, runner, judge, {"f": self.said(f)})["f"]
        self.assertEqual((entry["hole"]["inputs"], entry["hole"]["what"]), ({"xs": [], "i": 0}, "the len is 0 but the index is 0"))

    def test_no_time_left_for_a_clause(self):
        """The report says so, but not about a wrong use of memory, which never gets one."""
        f, notes = self.crate(lib="pub fn f(x: u8) -> u8 { x }\n")["f"], []
        judge = SimpleNamespace(read={"f": (f, ("Unit", "", ""), None)}, late={"f"}, twice=lambda *_, **__: (set(), {}), ask=lambda *_, **__: (set(), {}))
        for name in ("Overflow", "UseAfterFree"):
            stop = {"kind": "fault", "name": name, "what": "", "in": "f", "place": None}
            runner = SimpleNamespace(functions=[f], feed=lambda f, rows, stops=24, stop=stop: [(at, None, stop) for at in rows], spent=collections.Counter(), pieces=None)
            with patch.object(hunt, "inputs_for", lambda *_: [{"x": 0}]), patch.object(hunt, "explain"), patch.object(hunt, "suggest", lambda *_: {}):
                notes.append(hunt.look(self.root / "mine", None, runner, judge, {"f": self.said(f)})["f"].get("note"))
        self.assertEqual(notes, ["AnTT ran out of time before it could check a requires for this", None])

    def test_how_many_answers_nobody_judged(self):
        """The report says so next to a clause, because one of them could be wrong. That counts the ones that AnTT didn't get to, too."""
        stop = {"kind": "fault", "name": "Overflow", "what": "", "in": "f", "place": None}

        def noted(open=(), none=(), clause="x + 1 < 256", cost=0, before=(), ensures="ensures { result ≡ x + 1 } "):
            """What the report says about f, which breaks at 255, how many of its answers got no verdict, and how many came back. AnTT can't tell at
            `open`, and at `none` it refuses any answer. It takes `cost` seconds for each question, and `before` is what else came back."""
            f, ran, judged = self.crate(lib=f"pub fn f(x: u8) -> u8 {ensures}{{ x + 1 }}\n")["f"], [[(at, answer, None) for at, answer in before]], set()
            f.never_panics = False

            def feed(f, rows, stops=24):
                ran.append([(at, at["x"] + 1, None) if at["x"] < 255 else (at, None, stop) for at in rows])
                return ran[-1]

            def ask(questions, label, **_):
                yes = {(name, key) for name, key, (word, at, *answer) in questions if word in ("allowed", "ruled_out") or at["x"] not in open
                       and (at["x"] not in none and answer == [at["x"] + 1] if word == "accepted" else at["x"] in none)}
                judged.update(at["x"] for name, key, (word, at, *_) in questions if word in ("accepted", "refused") and (name, key) in yes)
                judge.left -= cost * len(questions)
                return yes, {(name, key): [] for name, key, _ in questions if (name, key) not in yes}

            words = {word: lambda name, key, *more, word=word: (name, key, (word, *more)) for word in ("allowed", "ruled_out", "accepted", "refused", "impossible")}
            judge = SimpleNamespace(copy=self.root / "mine", read={"f": (f, ("Unit", "Unit", None), None)}, left=hunt.LIMIT, late=set(), seen=set(), settled=set(),
                                    ask=ask, twice=ask, at_each=lambda *_: [], **words)
            runner = SimpleNamespace(functions=[f], feed=feed, spent=collections.Counter(), pieces=None, ran={"f": ran})
            with patch.object(hunt, "explain"):
                entry = hunt.look(self.root / "mine", None, runner, judge, {"f": self.said(f, f.clauses_text)})["f"]
            self.assertEqual(entry["requires"], clause)
            came = len({(at["x"], answer) for some in ran for at, answer, end in some if not end})
            return entry.get("note"), came - len(judged), came

        said = "AnTT couldn't judge {} of the {} answers behind this, so the requires may be wrong there"
        small = {"ensures": "ensures { (result ≡ x + 1) × (x < 10) } ", "none": range(10, 256), "clause": "x < 10"}   # no answer would do from 10 on
        self.assertEqual(noted()[:2], (None, 0))
        self.assertEqual(noted(**small)[:2], (None, 0))   # a refused one is judged, too
        note, left, came = noted(**small, open={101})
        self.assertEqual((note, left), (said.format(1, came), 1))
        note, left, came = noted(open={3, 7, 9})
        self.assertEqual((note, left), (said.format(3, came), 3))
        note, left, came = noted(open=range(256))
        self.assertEqual((note, left), (said.format("any", came), came))
        self.assertIsNone(noted(open=range(256), ensures="")[0])   # then any answer is fine
        note, left, more = noted(before=[({"x": 9}, 77), ({"x": 8}, None)])   # another answer than the next time, and one that Hunt can't read
        self.assertEqual((note, left, more), (said.format(2, more), 2, came + 2))
        note, left, came = noted(cost=1)
        self.assertEqual((note, 50 < left < came), (said.format(left, came), True))

    def test_a_stop_reaches_every_thread(self):
        self.addCleanup(c.STOPPED.clear)
        # A shell starts a job in the background with this signal turned off.
        self.addCleanup(signal.signal, signal.SIGINT, signal.signal(signal.SIGINT, signal.default_int_handler))
        threading.Timer(0.5, os.kill, (os.getpid(), signal.SIGINT)).start()
        start = time.time()
        with self.assertRaises(KeyboardInterrupt):
            hunt.at_once(lambda seconds: c.run_group(["sleep", seconds], 60), ["30"] * 9)
        self.assertLess(time.time() - start, 9)

    def test_some_from_all_over(self):
        self.assertEqual(hunt.spread(list(range(5)), 24), [0, 1, 2, 3, 4])
        some = hunt.spread(list(range(100)), 10)
        self.assertEqual((some[:5], len(some) <= 10, some[-1] > 80), ([0, 1, 2, 3, 4], True, True))


class Report(Hunt):
    HOLE = {"function": "f", "found": "hole", "inputs": 40, "ensures": True,
            "hole": {"kind": "fault", "inputs": {"x": 255}, "what": "attempt to add with overflow", "in": "f", "place": "src/lib.rt:3"}, "requires": "x < 255"}
    WRONG = {"function": "g", "found": "hole", "inputs": 9, "ensures": True, "hole": {"kind": "answer", "inputs": {"x": 0}, "what": "ensures refuses its answer", "in": "g", "answer": 4, "other": 5}}
    MOVED = {**WRONG, "function": "j", "hole": {**WRONG["hole"], "in": "j", "answer": {"x": 2}, "other": {"x": 1}}, "changes": ["x"]}
    FINE = {"function": "h", "found": "nothing", "inputs": 250, "ensures": False, "note": "at x=3 it panics: no"}
    LEFT = {"function": "i", "found": "not run", "why": "it has a type parameter"}

    def test_one_line_for_each_function(self):
        self.assertEqual(hunt.details(self.HOLE), "x=255: attempt to add with overflow (src/lib.rt:3)")
        self.assertEqual(hunt.details(self.WRONG), "x=0: it returns 4, and ensures refuses that. 5 would pass")
        impossible = {**self.WRONG, "hole": {**self.WRONG["hole"], "kind": "impossible"}}
        del impossible["hole"]["other"]
        self.assertEqual(hunt.details(impossible), "x=0: it returns 4, and no answer meets ensures here")
        self.assertEqual(hunt.details(self.MOVED), "x=0: after the call x=2, and ensures refuses that. x=1 would pass")
        deeper = {**self.HOLE, "hole": {**self.HOLE["hole"], "in": "a::help"}}
        self.assertEqual(hunt.details(deeper), "x=255: attempt to add with overflow in a::help (src/lib.rt:3)")
        self.assertEqual(hunt.details(self.FINE), "in 250 inputs. At x=3 it panics: no")
        self.assertEqual(hunt.details({"function": "k", "found": "nothing", "inputs": 1}), "in 1 input")
        self.assertEqual(hunt.details(self.LEFT), "it has a type parameter")

    def run_with(self, report, *, as_json=False, checker=c.CHECKOUT):
        """(exit code, what it prints)"""
        out = io.StringIO()
        with patch.object(hunt, "hunt_crate", lambda crate_dir, only: json.loads(json.dumps(report))), patch.object(hunt, "knows_builder", lambda *_: True), \
                patch.object(c, "find_crate", Path), patch.object(c, "require_builder", lambda _: None), patch.object(c, "checker_of", lambda _: checker), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            code = hunt.run_hunt(SimpleNamespace(crate="cases/mine", fn=None, json=as_json))
        return code, out.getvalue()

    def test_the_table(self):
        code, out = self.run_with({"crate": "cases/mine", "target": "mine", "functions": [self.LEFT, self.FINE, self.WRONG, self.HOLE]})
        self.assertEqual(code, 1)
        self.assertEqual(re.sub(r"in \d+ s", "in 0 s", out).splitlines(), [
            "Hunted through mine in 0 s: 299 inputs for 3 functions",
            "  g  PLOT HOLE      x=0: it returns 4, and ensures refuses that. 5 would pass",
            "  f  PLOT HOLE      x=255: attempt to add with overflow (src/lib.rt:3)",
            "                    requires { x < 255 } rules that out",
            "  h  nothing found  in 250 inputs. At x=3 it panics: no",
            "  i  not run        it has a type parameter",
            "1 of the functions that ran has no ensures, so any answer is fine there. Hunt only sees whether a step fails.",
            "Finding nothing isn't a proof."])
        _, out = self.run_with({"crate": "cases/mine", "target": "mine", "functions": [self.FINE]}, checker="another build")
        self.assertEqual(out.splitlines()[-2:], ["Checked with another build.", "Finding nothing isn't a proof."])
        unsure = {**self.HOLE, "note": "AnTT couldn't judge 3 of them"}
        self.assertIn("rules that out\n                    AnTT couldn't judge 3 of them\n", self.run_with({"crate": "cases/mine", "target": "mine", "functions": [unsure]})[1])
        late = {key: value for key, value in self.HOLE.items() if key != "requires"} | {"note": "AnTT ran out of time"}
        self.assertIn("(src/lib.rt:3)\n                    AnTT ran out of time\n", self.run_with({"crate": "cases/mine", "target": "mine", "functions": [late]})[1])
        code, out = self.run_with({"crate": "cases/mine", "target": "mine", "error": "it doesn't compile: no `f` here"})
        self.assertEqual((code, out), (2, "mine: it doesn't compile: no `f` here\n"))

    def test_what_it_uses_of_couplet_is_there(self):
        # If something in couplet.py gets another name, nothing else notices until a crate needs that line.
        used = {node.attr for node in ast.walk(ast.parse(Path(hunt.__file__).read_text())) if isinstance(node, ast.Attribute) and ast.unparse(node.value) == "couplet"}
        self.assertGreater(len(used), 40)
        self.assertEqual([name for name in sorted(used) if not hasattr(c, name)], [])

    def test_exit_codes(self):
        for report, expected in [({"functions": [self.HOLE, self.FINE]}, 1), ({"functions": [self.FINE, self.LEFT]}, 0), ({"functions": []}, 2),
                                 ({"functions": [self.LEFT]}, 2), ({"error": "no"}, 2)]:   # 2 if nothing ran
            for as_json in (False, True):
                code, out = self.run_with({"crate": "cases/mine", "target": "mine", **report}, as_json=as_json)
                self.assertEqual(code, expected)
                if as_json:
                    said = json.loads(out)
                    self.assertEqual((said["exit_code"], said["crates"][0].get("functions")), (expected, report.get("functions")))


if __name__ == "__main__":
    unittest.main()
