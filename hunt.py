"""`couplet hunt`: run a crate's functions on small inputs, and look for one that breaks them.

`couplet check` asks what a contract allows, and never runs the code. Hunt does. Rattle's compiler has an interpreter that stops
at nearly every step a proof would have to rule out, like a sum that doesn't fit its type. In `unsafe` code it misses some. So Hunt
copies the crate, puts a door in each module, and sends inputs through it. No function has to be proved first, so it also works on
one that Rattle refuses, and the code can't reach a file or the network from in there. AnTT says whether `requires` allows an input
and whether `ensures` accepts an answer. What Hunt finds is real for that input. Finding nothing proves nothing."""

import collections
import concurrent.futures
import hashlib
import itertools
import json
import os
import random
import re
import shutil
import sys
import time
from pathlib import Path

import couplet
from couplet import SIGNED, TEXTS, WIDTHS, Ty
from skim import NextDoor, knows_builder

INPUTS = 250           # inputs for one function, and up to four times as many in a small crate
STOPS = 24             # after this many that stop it, enough is known. Three that don't end are enough, too
AGAIN = 3              # rounds, if Rattle allows all of those stops. Each one goes on with the inputs that may get further
DEEPER = 4             # rounds with new inputs, each one step from the few that got further than the others
SEEDS = 12             # of those in one round, and of them
ALIKE = 4              # with the same rare end
UNREAD = 40            # inputs to ask AnTT about if Hunt can't read all of `requires`
ASKED = 24             # answers of one function that go to AnTT first
STEPS = 20_000_000     # of the interpreter, which takes about two seconds for them
SECONDS = 30           # for running one function, and as many again for its `requires`
BLOCK = 2 ** 26        # bytes that the code can ask for at once. The interpreter needs many times as much for them
EDGES = 40             # runs of one function to find where exactly it breaks
TURNS = 8              # so often Hunt tests its ideas for a clause against each other
ROUNDS = 4             # and so often once more, with AnTT
LIMIT = 180            # seconds for AnTT, for one crate
MANY = 1000            # questions for AnTT in one file, so that a slow function only holds up a few others
EXTRA = 30             # of them for more of the answers, once AnTT has looked at the first ones of each function
DOOR = "couplet_hunt"
KEYWORDS = """abstract as async await become box break const continue do dyn else ensures enum extern false final fn for gen ghost if impl in let loop macro
match mod move mut override priv pub ref requires return static struct trait true try type typeof unsafe unsized use virtual where while yield""".split()
SAYS_ITS_NAME = re.compile(r"\b(?:module_path|type_name|type_name_of_val|type_id|TypeId)\b")   # all of these come from the crate's name
LIBRARY = ("access", "alloc", "arena", "bump", "core", "global", "heap", "os", "std")   # Rattle's own crates
SAY = "::std::print!"

# What the interpreter calls a step that no proof could allow, in words. In Rust's dialect, the first four panic.
FAULTS = {"Overflow": "a number that doesn't fit its type, or an index past the end", "DivisionByZero": "a division by zero", "IndexOutOfRange": "an index past the end",
          "ShiftOutOfRange": "a shift by too many bits", "LossyCast": "an `as` that loses a part of the number", "NanResult": "a result that isn't a number",
          "Unreachable": "a line that says it can't be reached", "WrongVariant": "the wrong case of an enum",
          "OutOfBounds": "a read or a write outside its memory", "Uninitialized": "a read of memory that nothing wrote",
          "UseAfterFree": "a use of memory that was freed", "InvalidValue": "a value that its type can't have",
          "InvalidFree": "a free of memory that it can't free", "ReadOnly": "a write to memory that can only be read",
          **dict.fromkeys(["Misaligned", "NoProvenance", "OverlappingCopy", "DifferentBlocks", "DataRace", "InvalidFunctionPointer"], "a use of memory that isn't allowed")}
MEMORY = [name for name, words in FAULTS.items() if "memory" in words or name == "InvalidValue"]   # the interpreter counts that one, too
# Rattle allows these. They get a note.
ENDS = {"aborted: StackOverflow": "runs out of stack", "aborted: HeapOverflow": "runs out of memory",
        "ran out of steps": f"is still running after {STEPS // 10 ** 6} million steps", "deadlocked": "waits forever"}


# ---------------------------------------------------------------- values on their way in and out
# Inputs go in as numbers and answers come out as numbers. The door is in Rust's dialect, where `as` keeps the low bits.

def as_numbers(rust, value):
    """The numbers that `made` builds this value from."""
    ty = Ty(rust)
    if rust == "bool":
        return [int(value == "true")]
    if rust in SIGNED:
        return [value[1] if value[0] == "pos" else 2 ** 128 - value[1] - 1]
    if ty.fields is not None:
        return [n for name, t in ty.fields for n in as_numbers(t, value[name])]
    if ty.variants:
        case = next(k for k, (ctor, _, _) in enumerate(ty.variants) if ctor == value[0])
        return [case] + [n for (_, t), v in zip(ty.payload(value), value[1:]) for n in as_numbers(t, v)]
    if ty.item:
        return [len(value)] * (ty.length is None) + [n for v in value for n in as_numbers(ty.item, v)]
    return [value]


def as_value(rust, words):
    """The value that `printed` wrote, from an iterator over its words."""
    ty = Ty(rust)
    if rust == "bool":
        return next(words)
    if rust in SIGNED:
        n = int(next(words))
        return ["pos", n] if n >= 0 else ["negsuc", -n - 1]
    if ty.fields is not None:
        return {name: as_value(t, words) for name, t in ty.fields}
    if ty.variants:
        ctor, _, fields = ty.variants[int(next(words))]
        return [ctor] + [as_value(t, words) for _, t in fields]
    if ty.item:
        return [as_value(ty.item, words) for _ in range(int(next(words)) if ty.length is None else ty.length)]
    return int(next(words))


def module_of(rust):
    """The module whose door handles this type: the one that defines it, since only that one sees private fields. A type from next door
    has none, so the root does."""
    return "" if rust in couplet.NEXT_DOOR else couplet.HOMES[rust][1]


def home(rust):
    return "::".join(filter(None, ["crate", module_of(rust), DOOR]))


def with_parts(name, fields, parts):
    """`P { lo: a, hi: b }`, `Some(a)` or `Dot`: a value, or a pattern for one."""
    if fields and fields[0][0].startswith("field-"):
        return f"{name}({', '.join(parts)})"
    return name + " { " + ", ".join(f"{field}: {part}" for (field, _), part in zip(fields, parts)) + " }"


def made(rust):
    """Rust that builds a value of this type from the next numbers."""
    ty, number = Ty(rust), "couplet_t.next()"
    if rust in couplet.own_types():
        return f"{home(rust)}::make_{rust}(couplet_t)"
    if rust == "bool":
        return f"({number} == 1)"
    if rust == "char":
        return f"::core::char::from_u32({number} as u32).unwrap()"
    if rust == "()":
        return "()"
    if ty.is_tuple:
        return "(" + "".join(made(t) + ", " for _, t in ty.fields) + ")"
    if ty.variants and rust not in SIGNED:
        return cases_made(ty, "::" + couplet.BUILT_IN[rust.split("<")[0]] + "::")
    if ty.item and ty.length is not None:
        return "[" + ", ".join([made(ty.item)] * ty.length) + "]"
    if ty.item:
        kind, item = ("::std::string::String", "::core::char::from_u32(couplet_t.next() as u32).unwrap()") if rust in TEXTS else ("::std::vec::Vec", made(ty.item))
        whole = f"&*{kind}::leak(couplet_v)" if ty.wrapped else "couplet_v"
        return f"{{ let couplet_n = {number}; let mut couplet_v = {kind}::new(); for _ in 0..couplet_n {{ {kind}::push(&mut couplet_v, {item}); }} {whole} }}"
    return f"({number} as {rust})"


def cases_made(ty, path):
    arms = [f"{k} => " + path + with_parts(name.rpartition("::")[2], fields, [made(t) for _, t in fields]) if fields else f"{k} => {path}{name.rpartition('::')[2]}"
            for k, (_, name, fields) in enumerate(ty.variants)]
    return "match couplet_t.next() { " + ", ".join(arms[:-1] + [re.sub(r"^\d+", "_", arms[-1])]) + " }"


def printed(rust, place, depth=0):
    """Rust that prints the value behind the reference `place`, in the same order. It names everything by its full path and calls no
    method, because the crate can have a `print!` or an `iter` of its own."""
    ty = Ty(rust)
    if rust in couplet.own_types():
        return f"{home(rust)}::show_{rust}({place});"
    if rust == "char":
        return f'{SAY}(" {{}};", *{place} as u32);'
    if ty.is_tuple:
        return " ".join(printed(t, f"(&{place}.{i})", depth) for i, (_, t) in enumerate(ty.fields))
    if ty.variants and rust not in SIGNED:
        return cases_printed(ty, "::" + couplet.BUILT_IN[rust.split("<")[0]] + "::", place, depth)
    if ty.item:
        whole, item = f"<str>::as_bytes(&{place}[..])" if rust in TEXTS else f"&{place}[..]", f"couplet_x{depth}"
        long = "" if ty.length is not None else f'{SAY}(" {{}};", <[_]>::len({whole})); '
        each = f'{SAY}(" {{}};", *{item});' if rust in TEXTS else printed(ty.item, item, depth + 1)
        if ty.length is None:   # a longer one can't be read anyway, and printing it can take more steps than the function
            whole = f"::core::iter::Iterator::take(<[_]>::iter({whole}), {couplet.SLICE_LIMIT + 1})"
        return f"{long}for {item} in {whole} {{ {each} }}"
    return "" if rust == "()" else f'{SAY}(" {{}};", *{place});'


def cases_printed(ty, path, place, depth):
    arms = []
    for k, (_, name, fields) in enumerate(ty.variants):
        parts = [f"couplet_p{depth}_{i}" for i in range(len(fields))]
        case = path + name.rpartition("::")[2]
        inside = " ".join(printed(t, part, depth + 1) for part, (_, t) in zip(parts, fields))
        arms.append(f'{with_parts(case, fields, parts) if fields else case} => {{ {SAY}(" {k};"); {inside} }}')
    return f"match {place} {{ {', '.join(arms)} }}"


# ---------------------------------------------------------------- the copy that runs

# Each input starts with `MARK@` on a line of its own, and its answer with `MARK=`. Each run has another mark, so nothing that the code prints looks like one.
# A `;` follows each number of an answer. If a thread that still runs prints something in between, the answer can't be read, but it's never a wrong one.
ROOT = """pub struct CoupletNumbers { pub all: &'static [u128], pub at: usize, pub mark: &'static str }
impl CoupletNumbers { pub fn next(&mut self) -> u128 { let couplet_x = self.all[self.at]; self.at += 1; couplet_x } }
#[unconfined] pub fn go(all: &'static [u128], mark: &'static str) { let mut couplet_t = CoupletNumbers { all, at: 0, mark }; while couplet_t.at < couplet_t.all.len() { ::std::print!("\\n{}@\\n", mark); let couplet_f = couplet_t.next(); arms(couplet_f, &mut couplet_t); } }"""


def printing_order(parts):
    """The parts of an answer as the door prints them: the result first, because it can point into what the function changed."""
    return [*parts[-1:], *parts[:-1]]


def arm(f):
    """One line of a door: build the inputs, call the function, print the answer. Nothing gets dropped, because Rattle has types that can't be."""
    lines, args, leave = [], [], ["couplet_r"] * (not f.returns_ref)
    for i, (p, t) in enumerate(f.params):
        ref = f.refs.get(p)
        lines.append(f"let {'mut ' * (ref == '&mut')}couplet_{i} = {made(t)};")
        args.append({"&": "&", "&mut": "&mut "}.get(ref, "") + f"couplet_{i}" + "[..]" * (couplet.is_open_list(t) and ref == "&mut"))
        leave += [f"couplet_{i}"] if ref else []
    lines.append(f"let couplet_r = super::{f.name.removeprefix(f.module + '::') if f.module else f.name}({', '.join(args)}); {SAY}(\"\\n{{}}=\", couplet_t.mark);")
    places = {p: (t, f"(&couplet_{i})") for i, (p, t) in enumerate(f.params) if f.refs.get(p) == "&mut"}
    places["result"] = f.returns, "couplet_r" if f.returns_ref else "(&couplet_r)"
    lines += [printed(*places[name]) for name in printing_order(f.answer)]
    return " ".join(lines + [f"unsafe {{ ::core::mem::forget_linear({name}) }};" for name in leave])


def doors(functions, modules):
    """{file: [(line, whose)]}: the module that goes at the end of each source file, line by line, and what each line is for."""
    files, below = {module: file for file, module in modules.items()}, {}
    for f in functions:
        parts = f.module.split("::") if f.module else []
        for n in range(len(parts)):
            below.setdefault("::".join(parts[:n]), {}).setdefault(parts[n], []).append(f)
    own = {}   # module: its types that take part
    for rust in dict.fromkeys(p for f in functions for t in f.types for p in couplet.parts_of(t) if p in couplet.own_types()):
        own.setdefault(module_of(rust), []).append(rust)
    found = {}
    for module in dict.fromkeys(["", *below, *own, *(f.module for f in functions)]):
        lines = [(f"pub mod {DOOR} {{", None), ("#![dialect(Rust)]", None), ("use super::*;", None)]
        lines += [(line, None) for line in ROOT.split("\n")] if not module else [(f"use crate::{DOOR}::CoupletNumbers;", None)]
        for rust in own.get(module, []):
            ty, v, way = Ty(rust), "couplet_v", couplet.NEXT_DOOR.get(rust, (None, f"super::{rust}"))[1]
            if ty.variants:
                make, show = cases_made(ty, f"{way}::"), cases_printed(ty, f"{way}::", v, 0)
            else:
                make = with_parts(way, ty.fields, [made(t) for _, t in ty.fields])
                show = " ".join(printed(t, f"(&{v}.{name.removeprefix('field-')})") for name, t in ty.fields)
            lines += [(f"#[unconfined] pub fn make_{rust}(couplet_t: &mut CoupletNumbers) -> {way} {{ {make} }}", rust),
                      (f"#[unconfined] pub fn show_{rust}({v}: &{way}) {{ {show} }}", rust)]
        lines.append(("#[unconfined] pub fn arms(couplet_f: u128, couplet_t: &mut CoupletNumbers) { match couplet_f {", None))
        lines += [(f"{f.number} => {{ {arm(f)} }}", f.name) for f in functions if f.module == module]
        lines += [(f"{' | '.join(str(f.number) for f in inside)} => super::{name}::{DOOR}::arms(couplet_f, couplet_t),", None)
                  for name, inside in below.get(module, {}).items()]
        found[files[module]] = lines + [("_ => {} } } }", None)]
    return found


class Pieces:
    """The crate's name, the compiler, the words that go before this crate's files, like its features, the crates below it, ready to run, and
    the names of those that aren't Rattle's own."""

    def __init__(self, name, compiler, words, ready, others=()):
        if name in KEYWORDS:   # no other crate can call it by that name
            name, words = "couplet_crate", ["couplet_crate" if was == "--crate-name" else word for was, word in zip(["", *words], words)]
        self.name, self.compiler, self.words, self.ready, self.project = name, str(compiler), words, [str(path) for path in ready], {name, *others}
        self.below = [word for pair in zip(words[::2], words[1::2]) if pair[0] in ("--interface", "--codegen-interface") for word in pair]   # where those are


def for_running(words, made_at, place=str):
    """The words that compile a crate for the interpreter, from the ones that make its interface."""
    kept, pairs = [], iter(words[1:-1])
    for option in pairs:
        value = next(pairs)
        if option not in ("--threads", "--output", "--codegen-output"):
            kept += [option, place(value)]
    return ["mir", *kept, "--output", str(made_at), words[-1]]


def pieces_of_kit(copy, name):
    """Skim's round has left the words that cargo-rattle used. The library comes as source and proofs, so compile it once."""
    kept = (copy / "target" / "kept").resolve()
    said = json.loads((kept / "steps.json").read_text())
    compiler, library = said["compiler"], said["library"]
    about = os.stat(compiler)
    key = hashlib.sha256(json.dumps([compiler, about.st_size, about.st_mtime_ns, library]).encode()).hexdigest()[:12]
    shelf = couplet.WORK / f"library-{key}"
    shelf.mkdir(parents=True, exist_ok=True)

    def compile_one(words, made_at, cwd, place=str):
        if not made_at.exists():
            half = made_at.with_name(f"{made_at.name}.{os.getpid()}")
            run = couplet.run_group([compiler, *for_running(words, half, place)], 300, cwd=cwd)
            if run.returncode:
                raise couplet.CoupletError(f"couplet: Rattle can't get {made_at.stem} ready to run: {first_error(run.stdout + run.stderr)}")
            half.replace(made_at)
        return made_at

    def in_library(path):
        crate = Path(path).stem
        return str(Path(library["built"]) / crate / Path(path).name) if path.endswith((".rti", ".rtc")) else path

    ready = at_once(lambda step: compile_one(step, shelf / f"{step[2]}.rtm", library["source"], in_library), library["steps"])
    own = next(step for step in said["crates"] if step[2] == name)
    is_kept = lambda path: str(kept / Path(path).name) if (kept / Path(path).name).exists() else path
    for step in said["crates"]:
        if step[2] != name and not step[2].startswith("couplet_skim"):
            (kept / f"{step[2]}.rtm").unlink(missing_ok=True)
            ready.append(compile_one(step, kept / f"{step[2]}.rtm", copy, is_kept))
    words = for_running(own, "", is_kept)[1:-3]
    for path in ["core", "std"]:
        if not any(word.endswith(f"/{path}.rti") for word in words):
            words += ["--interface", in_library(f"{path}.rti"), "--codegen-interface", in_library(f"{path}.rtc")]
    return Pieces(name, compiler, words, ready, [step[2] for step in said["crates"]])


RULE = """load("//bazel:proofs.bzl", "crate_words")
load("//bazel:rules.bzl", "CrateInfo")

def _pieces(ctx):
    crates = {crate[CrateInfo].interface.path: crate[CrateInfo] for crate in [ctx.attr._core, ctx.attr._std] + ctx.attr.deps}.values()
    ready = depset(transitive = [crate.mir for crate in crates])
    words = crate_words(ctx) + [word for crate in crates for word in ["--interface", crate.interface.path, "--codegen-interface", crate.codegen_interface.path]]
    said = ctx.actions.declare_file(ctx.label.name + ".json")
    ctx.actions.write(said, json.encode({"compiler": ctx.executable._rattle.path, "words": words, "ready": [file.path for file in ready.to_list()]}))
    files = [said, ctx.executable._rattle] + [file for crate in crates for file in [crate.interface, crate.codegen_interface]]
    return [DefaultInfo(files = depset(files, transitive = [ready]))]

# The compiler, and what the crates below need to run in its interpreter. Nothing here proves anything.
pieces = rule(implementation = _pieces, attrs = {
    "deps": attr.label_list(providers = [CrateInfo]),
    "crate_features": attr.string_list(),
    "crate_edition": attr.string(),
    "crate_env": attr.string_dict(),
    "debug_assertions": attr.bool(default = True),
    "_core": attr.label(default = "//library/core"),
    "_std": attr.label(default = "//library/std"),
    "_rattle": attr.label(default = "//bazel:rattle", executable = True, cfg = "target"),
})
"""


def pieces_of_checkout(door, name):
    """Bazel builds the pieces and says where they are."""
    folder = door.folder / "pieces"
    folder.mkdir()
    (folder / "pieces.bzl").write_text(RULE)
    given = "".join(f", {key} = {value}" for key, value in door.given.items())
    (folder / "BUILD.bazel").write_text(f'load(":pieces.bzl", "pieces")\n\npieces(name = "{name}"{given})\n')
    label = f"//{couplet.module_path(folder)}:{name}"
    run = couplet.run_group(["bazel", "build", "--check_visibility=false", label], couplet.CRATE_LIMIT, cwd=couplet.ROOT)
    if run.returncode:
        raise couplet.CoupletError(f"couplet: Bazel can't get the crates below this one ready to run: {first_error(run.stdout + run.stderr)}")
    where = dict(re.findall(r"(?m)^([\w-]+): (.*)$", couplet.run_group(["bazel", "info", "bazel-bin", "execution_root"], 60, cwd=couplet.ROOT).stdout))
    said = json.loads((Path(where["bazel-bin"]) / couplet.module_path(folder) / f"{name}.json").read_text())
    full = lambda path: str(Path(where["execution_root"]) / path)
    return Pieces(name, full(said["compiler"]), [full(word) if was in ("--interface", "--codegen-interface") else word for was, word in zip(["", *said["words"]], said["words"])],
                  map(full, said["ready"]))


def first_error(output):
    """The first error in what the compiler said, on one line. A Python traceback says it at its end."""
    lines = [line.strip() for line in output.splitlines() if line.strip()]
    if lines and lines[0].startswith("Traceback"):
        return lines[-1][:200]
    errors = [re.sub(r"^(?:error(?:\[[\w-]+\])?|cargo rattle): ", "", line) for line in lines if re.match(r"error|ERROR|cargo rattle: (?!warning|note)", line)]
    return [*errors, *lines, "no word why"][0][:200]


def no_build(said):
    """Why a crate doesn't build, and where, from what cargo-rattle or Bazel said."""
    place = re.search(r"^ *--> ((?:src|specs|lemmas|proofs)/\S+?:\d+)", said, re.M)
    older = re.search(r"^help: this compiler does not know .*?\b(the compiler is older\. Use [^(]*?) *(?:\(|$)", said, re.M)
    return f"it doesn't build: {first_error(said)}" + (f" ({place[1]})" if place else f", because {older[1]}" if older else "")


def plain_path(path):
    """`a::One::next` for the interpreter's own `a::impl-One-2::next::closure-1::FnOnce::call_once`: it numbers the impl blocks and the closures."""
    return re.sub(r"(^|::)impl-(?:[^:]*-for-)?([^:-]+)[^:]*", r"\1\2", re.sub(r"::closure-.*", "", path))


class Runner:
    """A copy of the crate with its doors, compiled for the interpreter."""

    def __init__(self, crate_dir, folder, pieces, functions, rust=False):
        self.folder, self.pieces, self.rust, self.dropped, self.broken = folder, pieces, rust, {}, None   # why nothing in it can run
        root = couplet.root_file(crate_dir)
        self.modules = {path.relative_to(crate_dir / "src").as_posix(): module for path, module in couplet.module_files(crate_dir, root)}
        self.root = f"src/{root.name}"
        if folder.exists():
            shutil.rmtree(folder)
        couplet.copy_tree(crate_dir / "src", folder / "src")
        self.texts = {}
        for file, module in self.modules.items():
            text = (folder / "src" / file).read_text()
            code = couplet.strip_comments(text)
            if rust and not re.search(r"#\s*!\s*\[\s*dialect\b", code):
                text, code = (re.sub(r"^\ufeff?", lambda m: m[0] + "#![dialect(Rust)] ", said) for said in (text, code))
            for m in reversed([] if module else [*re.finditer(r"\bfn\s+(main)\b", code)]):
                if code.count("{", 0, m.start()) == code.count("}", 0, m.start()):   # two programs in one run would each bring an allocator
                    text = text[:m.start(1)] + "couplet_main" + text[m.end(1):]
            self.texts[file] = text + "\n" * (not text.endswith("\n"))
        self.spent = collections.Counter()   # seconds, for each function
        self.ran = collections.defaultdict(list)   # what `feed` found, each time, for each function
        self.functions = self.compile(functions)

    def tool(self, words, timeout=60):
        # The code under test can ask for a lot of memory.
        try:
            return couplet.run_group(["sh", "-c", 'ulimit -v 4000000; exec "$0" "$@"', self.pieces.compiler, *words], timeout, cwd=self.folder, errors="replace")
        except couplet.subprocess.TimeoutExpired:
            raise couplet.CoupletError(f"couplet: over {timeout} seconds for one step")

    def compile(self, functions):
        """The functions that a door can call. One that doesn't compile there is left out, with the reason."""
        while functions:
            lines = {}
            for file, text in self.texts.items():
                (self.folder / "src" / file).write_text(text)
            for file, door in doors(functions, self.modules).items():
                first = self.texts[file].count("\n") + 1
                lines.update({(file, first + i): whose for i, (_, whose) in enumerate(door)})
                (self.folder / "src" / file).write_text(self.texts[file] + "\n".join(line for line, _ in door) + "\n")
            output = ""
            for step, made_at in (("interface", "crate.rti"), ("mir", "crate.rtm")):
                run = self.tool([step, *self.pieces.words, "--output", made_at, self.root])
                output += run.stdout + run.stderr if run.returncode else ""
            if not output:
                return functions
            bad = {}
            for block in re.split(r"\n(?=error)", output):
                m = re.search(r"-->\s*(?:\./)?src/(\S+?):(\d+)", block)
                place = (m[1], int(m[2])) if m else None
                if not block.startswith("error"):
                    continue
                if lines.get(place) is None:
                    self.broken = first_error(block)
                    return []
                bad.setdefault(lines[place], first_error(block))
            hit = [f for f in functions if f.name in bad or any(p in bad for t in f.types for p in couplet.parts_of(t))]
            if not hit:
                self.broken = first_error(output)
                return []
            for f in hit:
                why = bad.get(f.name) or next(bad[p] for t in f.types for p in couplet.parts_of(t) if p in bad)
                self.dropped[f.name] = f"Hunt can't call it: {why}"
            functions = [f for f in functions if f not in hit]
        return []

    def one_run(self, f, rows):
        """Run f on these inputs in one go: its answer for each one that it got to, or None if Hunt can't read it, and how it stopped, or None."""
        numbers, mark = [], f"couplet{os.urandom(6).hex()}"
        for row in rows:
            numbers += [f.number] + [n for p, t in f.params for n in as_numbers(t, row[p])]
        (self.folder / f"main{f.number}.rt").write_text(f"static NUMBERS: [u128; {len(numbers)}] = [{', '.join(map(str, numbers))}];\n"
                                                        f"#[unconfined] fn main() {{ ::{self.pieces.name}::{DOOR}::go(&NUMBERS, \"{mark}\"); }}\n")
        run = self.tool(["mir", "--crate-name", "couplet_main", *self.pieces.below, "--interface", "crate.rti", "--output", f"main{f.number}.rtm", f"main{f.number}.rt"])
        if run.returncode:
            raise couplet.CoupletError(f"couplet: Hunt can't hand its inputs to {f.name}: {first_error(run.stdout + run.stderr)}")
        end = self.folder / f"main{f.number}.out"
        end.unlink(missing_ok=True)
        run = self.tool(["interpret", "--crate-name", "couplet_main", "--max-interpreted-steps", str(STEPS), "--max-interpreted-block-bytes", str(BLOCK),
                         "--output", end.name, *self.pieces.ready, "crate.rtm", f"main{f.number}.rtm"])
        _, *parts = run.stdout.split(f"\n{mark}@")   # one for each input that it got to
        answers = [self.answer(f, words) if done else None for _, done, words in (part.rpartition(f"\n{mark}=") for part in parts)]
        return answers, self.stop(end.read_text(errors="replace") if end.exists() else "", run.stderr, (parts or [""])[-1])

    def feed(self, f, rows, stops=STOPS):
        """Run f on these inputs. A stop ends the program, so go on after it. Gives [(input, answer or None, stop or None)]."""
        found, most, dear = [], len(rows), STOPS // 3   # the ones that take long or say nothing are enough after three
        self.ran[f.name].append(found)
        while rows and self.spent[f.name] < SECONDS and sum(dear if stop["name"] == "ran out of steps" or stop["kind"] == "other" else 1 for *_, stop in found if stop) < stops:
            batch, start = rows[:most], time.time()
            answers, stop = self.one_run(f, batch)
            self.spent[f.name] += time.time() - start
            if not stop and len(answers) < len(batch):
                raise couplet.CoupletError(f"couplet: Hunt can't run {f.name}: its answers are missing")
            if stop and not answers and len(batch) > 1:   # it gave up without a word, maybe over a single input
                most = len(batch) // 2
                continue
            k = len(answers) - 1
            if stop and stop["name"] == "ran out of steps" and k > 0:   # the ones before it may have used them up
                found += zip(batch, answers[:k], [None] * k)
                rows, most = rows[k:], 1
                continue
            found += [(at, answer, None) for at, answer in zip(batch, answers[:k] if stop else answers)]
            if stop:
                k = max(k, 0)
                found.append((batch[k], None, stop))
            rows, most = rows[k + 1:], len(rows)
        return found

    @staticmethod
    def answer(f, words):
        """The printed answer as a value, or None if it isn't one."""
        words = words.split()
        if not all(word.endswith(";") for word in words):
            return None
        words = iter(word[:-1] for word in words)
        try:
            if len(f.answer) > 1:
                found = {k: as_value(t, words) for k, t in printing_order(Ty(f.ret).fields)}
                value = {k: found[k] for k, _ in Ty(f.ret).fields}
            else:
                value = as_value(f.ret, words)
        except (ValueError, IndexError, StopIteration, RuntimeError):
            return None
        return value if next(words, None) is None and couplet.fits(f.ret, value, 64) else None

    def stop(self, end, said, printed=""):
        """How the run ended, from the interpreter's own words and from what the program said last. None if it went through."""
        first, *trace = end.splitlines() or [""]
        if first.startswith("returned"):
            return None
        frames = [m.groups() for line in trace if (m := re.search(r"\bin (\w+)::(\S+) at (\[[\d, ]*\]|\S+)", line))]
        frames = list(itertools.takewhile(lambda frame: DOOR not in frame[1].split("::"), frames))
        inside = [plain_path(path) if crate == self.pieces.name else f"{crate}::{plain_path(path)}" for crate, path, _ in frames
                  if crate in self.pieces.project or crate not in LIBRARY]   # a project can call a crate `arena`, too
        if not any(crate == self.pieces.name for crate, *_ in frames):   # it went wrong outside of the function, like in the door
            inside = []
        fault = first.removeprefix("faulted: ")
        panics = list(re.finditer(r"\bpanicked(?: at src/(\S+?):(\d+):\d+)?(?: at \S+)?:\s*(.*)", printed + "\n" + said))
        panic = panics[-1] if panics else None   # the last one, because the code can print such words itself
        if inside and fault in FAULTS:
            kind, what = "fault", FAULTS[fault]
        elif inside and first == "aborted: UserAbort":
            kind, what = "panic", f"panics: {panic[3]}" if panic else "panics"
        elif inside and (first in ENDS or first.startswith("exited")):
            kind, what = "end", ENDS.get(first, "ends the program")
        elif fault.startswith("UnknownItem"):
            kind, what = "other", "it calls code that the interpreter doesn't have, like a function in C"
        else:
            kind, what = "other", f"the interpreter can't go on: it {first}" if first else "the interpreter gave up" + (f": {first_error(said)}" if said.strip() else " without a word")
        return {"kind": kind, "name": fault, "what": what, "in": inside[0] if inside else None, "steps": [step for *_, step in frames],
                "place": (panic[1], int(panic[2])) if panic and panic[1] else None}


# ---------------------------------------------------------------- inputs to try

NUMBER = re.compile(r"(?<!\w)(?<![^.]\.)(0x[0-9a-fA-F_]+|0b[01_]+|0o[0-7_]+|\d[\d_]*)(?:[ui](?:8|16|32|64|128|size))?(?!\w)")


def numbers_said(text):
    """The numbers written in this code or contract, in order, also `2 ^ 32`, `1 << 5` and `u8::MAX`."""
    found = []
    for m in re.finditer(r"\b2\s*\^\s*(\d+)|\b1(?:[ui]\w+)?\s*<<\s*(\d+)|\b([ui]\d+)::(MAX|MIN)|" + NUMBER.pattern, text):
        if m[1] or m[2]:
            found.append(2 ** min(int(m[1] or m[2]), 128))
        elif m[3]:
            bits = {**WIDTHS, **SIGNED}.get(m[3])
            found += [] if bits is None else [2 ** (bits - (m[3][0] == "i")) - (m[4] == "MAX")]
        else:
            found.append(int(m[5].replace("_", ""), 0 if m[5][:2] in ("0x", "0b", "0o") else 10))   # `0_010` is ten
    return list(dict.fromkeys(found))


LETTER = re.compile(r"""'(?:([^'\\\n])|\\x([0-9a-fA-F]{2})|\\u\{([0-9a-fA-F_]+)\}|\\([nrt0\\'"]))'""")


def letters_said(text):
    """The characters written in this code, like `b'a'` or `'\\n'`, as numbers."""
    return list(dict.fromkeys(ord(m[1]) if m[1] else int(m[2] or m[3], 16) if m[2] or m[3] else {"n": 10, "r": 13, "t": 9, "0": 0}.get(m[4], ord(m[4]))
                              for m in LETTER.finditer(text)))


class Said:
    """What a function's own code and contract name: numbers, letters and texts. A limit is often right next to one."""

    def __init__(self, f, sources, contract, usize="2 ^ usize_bits"):
        text = sources[f.file.as_posix()]
        code = couplet.strip_comments(text)
        letters = letters_said(text[f.start:f.end])
        numbers = numbers_said(contract) + numbers_said(code[f.start:f.end]) + letters
        words = set(re.findall(r"\w+", code[f.start:f.end]))
        # Then the constants it names, and the rest of its file.
        for source in sources.values():
            numbers += [n for m in re.finditer(r"\bconst\s+(\w+)\s*:[^=;]*=([^;]*);", source) if m[1] in words for n in numbers_said(m[2])]
        self.near, self.letters = list(dict.fromkeys(numbers)), letters
        self.code, more = code[f.start:f.end], []
        for m in re.finditer(r"\bfn\s+(\w+)[^{;]*\{", code):   # and what the functions that it calls say, because names are often the same there
            if m[1] in words and not f.start <= m.start() < f.end:
                end = couplet.matching_close(code, m.end() - 1, "{", "}")
                self.code += "\n" + code[m.start():end]
                more += letters_said(text[m.start():end]) + numbers_said(code[m.start():end])
        self.constants = {m[1]: numbers_said(m[2])[0] for source in sources.values() for m in re.finditer(r"\bconst\s+(\w+)\s*:[^=;]*=\s*(\w+)\s*;", source) if numbers_said(m[2])}
        # What it compares single places of a list with, as in `b[0] == b'#'`: {place: number}. If it names two for a place, both ways.
        first, second = {}, {}
        for m in re.finditer(r"\[\s*(\d+)\s*\]\s*[!=]=\s*(b?'(?:[^'\\]|\\[^']*)'|\w+)", text[f.start:f.end]):
            number = letters_said(m[2]) if "'" in m[2] else [self.constants[m[2]]] if m[2] in self.constants else numbers_said(m[2])
            if number and int(m[1]) < couplet.SLICE_LIMIT:
                (second if int(m[1]) in first else first).setdefault(int(m[1]), number[0])
        self.heads = [first] * bool(first) + [{**first, **second}] * bool(second)
        self.usize = usize
        self.numbers = list(dict.fromkeys(numbers + [WIDTHS[t] for t in f.types if t in WIDTHS] + more + numbers_said(code)))[:20]
        self.texts = [t for t in dict.fromkeys(re.findall(r'"([^"\\\n]{0,40})"', text[f.start:f.end])) if t.isascii()][:6]
        self.texts += ["".join(chr(n) for n in letters if n < 128)[:40]] * bool(letters)


def mixed(columns, most):
    """Combinations of these values, each column with its simplest first: every value once with the rest at their simplest, then
    the ones that take the fewest steps from there."""
    if not all(columns):
        return []
    found = [tuple(c[0] for c in columns)]
    for k in range(1, max(map(len, columns), default=1)):
        found += [tuple(c[k] if i == j else d[0] for j, d in enumerate(columns)) for i, c in enumerate(columns) if k < len(c)]

    def places(steps, sizes):
        if not sizes:
            yield from [()] * (steps == 0)
        elif steps <= sum(size - 1 for size in sizes):
            for k in range(min(steps, sizes[0] - 1), -1, -1):
                for rest in places(steps - k, sizes[1:]):
                    yield (k, *rest)

    sizes = [len(c) for c in columns]
    by_steps = (tuple(c[k] for c, k in zip(columns, row)) for steps in range(sum(sizes) - len(sizes) + 1) for row in places(steps, sizes))
    return found + list(itertools.islice(by_steps, max(most - len(found), most // 2)))


def signed(n):
    return ["pos", n] if n >= 0 else ["negsuc", -n - 1]


def values(rust, said, most=32):
    """Values of this type to try, the simplest first."""
    ty = Ty(rust)
    if rust == "bool":
        found = ["false", "true"]
    elif rust in SIGNED:
        top = 2 ** (SIGNED[rust] - 1) - 1
        numbers = [0, 1, -1, 2, top, -top - 1, -2] + [n for m in said.numbers for n in (m, -m, m + 1, m - 1)] + [3, -3, top - 1, -top, 10, -10]
        found = [signed(n) for n in numbers if -top - 1 <= n <= top]
    elif rust == "char":
        found = [ord(c) for c in ["a", "b", "0", " ", "\n", "Z", *"".join(said.texts), "\0", "é", "\U0010ffff"]]
        found += [n for m in said.near for n in (m, m + 1, m - 1) if 0 <= n < 0xd800 or 0xe000 <= n < 0x110000]
    elif ty.bound:
        top, half = ty.bound - 1, 2 ** (ty.bound.bit_length() // 2)
        found = [0, 1, 2, top] + [256] * (top > 255) + [n for m in said.numbers for n in (m, m + 1, m - 1)]
        found = [n for n in found + [3, half, (top + 1) // 2, half - 1, top // 2, 255, top - 1, 5, 10] if 0 <= n <= top]
    elif ty.fields is not None:
        found = [dict(zip([name for name, _ in ty.fields], row)) for row in mixed([values(t, said, 12) for _, t in ty.fields], most)]
    elif ty.variants:
        cases = [[[ctor, *row] for row in mixed([values(t, said, 12) for _, t in fields], most)] for ctor, _, fields in ty.variants]
        found = [v for group in itertools.zip_longest(*cases) for v in group if v is not None]
    elif rust in TEXTS:
        found = [[ord(c) for c in t] for t in ["", "a", "b", "ab", *said.texts, *(t[:-1] for t in said.texts), *(t + "a" for t in said.texts),
                                               " ", "0", "ba", "12", "-1", "a b", "aaa", "a" * 16]]
        found += [[c] * n for m in said.near for n in (m, m + 1, m - 1) if 3 < n <= couplet.SLICE_LIMIT for c in [c for c in said.letters if c < 128][:3] or [97]]
    else:
        items = values(ty.item, said, 12)
        turn = lambda n: [items[k % min(len(items), 8)] for k in range(n)]
        if ty.length == 0:
            found = [[]]
        elif ty.length:
            n = ty.length
            found = [[v] * n for v in items] + [turn(n), turn(n)[::-1]] + [[v] + [items[0]] * (n - 1) for v in items[1:2]] + [[items[0]] * (n - 1) + [v] for v in items[1:2]]
        else:
            long = lambda numbers: [make(n) for m in numbers for n in (m, m + 1, m - 1) if 5 < n <= couplet.SLICE_LIMIT for make in (lambda n: [items[0]] * n, turn)]
            found = [[]] + [[v] for v in items[:5]] + [items[:2], items[1::-1], [items[-1]] * 2] + [turn(3), turn(3)[::-1], [items[0]] * 4]
            if ty.item == "u8":   # bytes are often text, and some of them would be a letter that there isn't
                found += [list(text.encode()) for text in ["12", "é", "a b", *said.texts, "€", "\U0001f600", "-1.5"]] + [[237, 160, 128], [192, 128], [244, 144, 128, 128]]
            for head in said.heads:
                if ty.item in WIDTHS and max(head.values()) < 2 ** WIDTHS[ty.item]:
                    least = max(head) + 1
                    sizes = [least, least + 1, *(n for m in said.near for n in (m, m + 1) if least + 1 < n <= couplet.SLICE_LIMIT)]
                    found += [[head.get(k, items[0]) for k in range(n)] for n in dict.fromkeys(sizes)][:6]
            if ty.item == "u8":
                found += [[c] * n for m in said.near for n in (m, m + 1, m - 1) if 3 < n <= couplet.SLICE_LIMIT and n not in said.letters for c in said.letters[:3] if c < 256][:9]
            found += long(said.near[:2]) + [turn(5), turn(8), [items[0]] * 16, turn(33)] + long(said.numbers) + [[v] for v in items[5:]]
            found += [[n] for n in said.numbers if n < (Ty(ty.item).bound or 0)]
    return [v for k, v in enumerate(found) if v not in found[:k]][:most]


def by_chance(rust, dice, usual):
    """A value picked by chance: often a usual one."""
    ty = Ty(rust)
    if rust in ("bool", "()") or dice.random() < 0.4:
        return dice.choice(usual) if usual else {}
    if rust == "char":
        return dice.randrange(32, 127) if dice.random() < 0.6 else dice.choice((dice.randrange(0xd800), dice.randrange(0xe000, 0x110000)))
    if rust in TEXTS:   # letters from the usual ones, and some others
        letters = [n for v in usual for n in v] + [*b"a0 _.Z"]
        return [dice.choice(letters) for _ in range(dice.choice((dice.randrange(12), len(dice.choice(usual)), dice.randrange(couplet.SLICE_LIMIT))))]
    if ty.variants and rust not in SIGNED:
        ctor, *_ = dice.choice(usual)
        return [ctor] + [by_chance(t, dice, [v[k] for v in usual if v[0] == ctor]) for k, (_, t) in enumerate(ty.payload([ctor]), 1)]
    if ty.fields is not None:
        return {name: by_chance(t, dice, [v[name] for v in usual]) for name, t in ty.fields}
    if ty.item:
        items = [x for v in usual for x in v]
        items = [x for k, x in enumerate(items) if x not in items[:k]]
        length = ty.length if ty.length is not None else dice.choice((dice.randrange(12), dice.randrange(couplet.SLICE_LIMIT + 1), len(dice.choice(usual))))
        few = dice.choices(items, k=dice.randint(1, 4)) if items else []   # with only a few different items, patterns come up
        same = dice.random() < 0.5
        return [dice.choice(few) if same else by_chance(ty.item, dice, items) for _ in range(length)] if items else dice.choice(usual)
    n = dice.getrandbits(dice.randint(1, SIGNED.get(rust, 1) - 1 or WIDTHS.get(rust, 1)))
    return signed(dice.choice((n, -n))) if rust in SIGNED else n


def moves(f, said):
    """Ways to change an input: each one puts a number or a length right at something that the code works out from the others, or one beside it."""
    def move(place, term, by):
        return lambda at: place.put(at, n) if 0 <= (n := term.get(at) + by) <= place.top else None
    terms = [term for term in terms_in(f, said) if term.said]
    return [move(place, term, by) for place in places_in(f).values() for term in terms if place.text not in term.places for by in (0, 1, -1)]


def chance(f, dice, columns, ways=()):
    """An input picked by chance. Two values of the same type are sometimes equal, and lists are often as long as each other, because
    much of what a function does depends on that. The same goes for a number that is right at a limit, so sometimes it takes one of `ways`."""
    at = {p: by_chance(t, dice, columns[p]) for p, t in f.params}
    alike = [(p, q) for (p, t), (q, u) in itertools.combinations(f.params, 2) if t == u]
    if alike and dice.random() < 0.3:
        p, q = dice.choice(alike)
        at[q] = at[p]
    lists = [p for p, t in f.params if Ty(t).item and Ty(t).length is None]
    if len(lists) > 1 and dice.random() < 0.6:
        most = max(len(at[p]) for p in lists)
        at.update({p: list(itertools.islice(itertools.cycle(at[p] or max(columns[p], key=len)), most)) for p in lists})
    return ways and dice.random() < 0.4 and dice.choice(ways)(at) or at


class Limits:
    """The parts of a `requires` that only compare numbers, lengths and plain values, read from the text that AnTT prints. An input
    that fails one isn't allowed. This only picks inputs worth asking about: AnTT decides."""

    WORD = re.compile(r"\s*(≤ℤ|<ℤ|[^\s(){}:;,+*/%^≤<×⊎→⊥∷-]+(?:-[^\s(){}:;,+*/%^≤<×⊎→⊥∷-]+)*|\S)")
    WORK = {"+": lambda x, y: x + y, "-": lambda x, y: max(x - y, 0), "*": lambda x, y: x * y, "/": lambda x, y: x // y if y else 0,
            "%": lambda x, y: x % y if y else x, "^": lambda x, y: x ** min(y, 999), "==": lambda x, y: x == y, "≤": lambda x, y: x <= y, "<": lambda x, y: x < y,
            "≤ℤ": lambda x, y: plain(x) <= plain(y), "<ℤ": lambda x, y: plain(x) < plain(y)}
    CALLS = {"suc": lambda n: n + 1, "length": len, "pos": lambda n: ["pos", n], "negsuc": lambda n: ["negsuc", n]}

    def __init__(self, text):
        text = re.sub(r"^\s*Lift \{0, 𝓁\}\s*", "", text)
        text = m[1] if (m := re.fullmatch(r"record \{(.*)\}|\((.*)\)", text.strip(), re.S)) and m[1] else m[2] if m else text
        self.whole, self.tests = True, []   # whether this is all of it
        for field in text.split(";") if text.strip() else []:
            field = re.sub(r"^\s*[^\s:()]+ : ", "", field)
            for part in [field] if len(couplet.split_top(field.replace("⊎", "→"), "→")) > 1 else couplet.split_top(field, "×"):
                try:
                    self.words = self.WORD.findall(part)
                    test = self.claim()
                    if self.words:
                        raise ValueError(part)
                    self.tests.append(test)
                except (ValueError, IndexError, KeyError):
                    self.whole = False

    def both(self, sign, a, b):
        work = self.WORK[sign]
        return lambda at: work(a(at), b(at))

    def claim(self, signs="→⊎×"):
        if not signs:
            return self.one()
        found = self.claim(signs[1:])
        if not self.words or self.words[0] != signs[0]:
            return found
        sign, rest = self.words.pop(0), self.claim(signs)
        return lambda at: (not found(at) or rest(at)) if sign == "→" else (found(at) or rest(at)) if sign == "⊎" else found(at) and rest(at)

    def one(self):
        if self.words[0] == "⊥":
            self.words.pop(0)
            return lambda at: False
        if self.words[0] == "(":   # around a claim, or around a number
            before = self.words[1:]
            try:
                self.words.pop(0)
                found = self.claim()
                if self.words.pop(0) == ")" and (not self.words or self.words[0] in ")→⊎×"):
                    return found
            except (ValueError, IndexError, KeyError):
                pass
            self.words = ["(", *before]
        if self.words[0] == "Path":
            self.words.pop(0)
            self.atom()   # the type
            return self.both("==", self.atom(), self.atom())
        a, sign = self.sum(), self.words.pop(0)
        return self.both(sign, a, self.sum())

    def chain(self, signs, inner):
        found = inner()
        while self.words and self.words[0] in signs:
            found = self.both(self.words.pop(0), found, inner())
        return found

    def sum(self):
        return self.chain("+-", lambda: self.chain("*/%", lambda: self.chain("^", self.call)))

    def call(self):
        if self.words[0] not in self.CALLS:
            return self.atom()
        work, inside = self.CALLS[self.words.pop(0)], self.atom()
        return lambda at: work(inside(at))

    def atom(self):
        word = self.words.pop(0)
        if word == "(":
            found = self.sum()
            if self.words.pop(0) != ")":
                raise ValueError(word)
            return found
        if word.isdigit() or word == "usize_bits":
            return lambda at: int(word) if word.isdigit() else 32   # a contract has to hold on a computer with 32 bits, too
        if word in ("true", "false", "ℕ", "ℤ", "Bool"):
            return lambda at: word
        if not word.startswith("in_"):
            raise ValueError(word)
        name, *fields = word.removeprefix("in_").split(".")

        def look_up(at):
            found = at[name]
            for field in fields:
                found = found[field] if isinstance(found, dict) and field in found else found
            return found
        return look_up

    def broken(self, at):
        """How many of these parts the input fails."""
        out = 0
        for test in self.tests:
            try:
                out += not test(at)
            except (KeyError, TypeError, IndexError, OverflowError):
                pass
        return out


def plain(value):
    return value if isinstance(value, int) else value[1] if value[0] == "pos" else -value[1] - 1


def inputs_for(f, said, limits, most=INPUTS):
    """The inputs to run f on: simple ones, near misses, and some by chance. The same ones every time."""
    names, columns = [p for p, _ in f.params], [values(t, said, max(32, most * 3 // 10 // len(f.params))) for _, t in f.params]
    dice, ways = random.Random(f.name), moves(f, said)

    def mended(at):
        """This input, with one value after another changed until it passes the limits, or None."""
        for p, column in dice.sample(list(zip(names, columns)), len(names)) * 2:
            if not (out := limits.broken(at)):
                return at
            near = [at, *(dict(at, **{p: v}) for v in column), *(dict(at, **{p: by_chance(dict(f.params)[p], dice, column)}) for _ in range(8))]
            at = min(near, key=limits.broken) if out else at
        return None if limits.broken(at) else at

    rows = [dict(zip(names, row)) for row in mixed(columns, most * 3 // 5)]
    rows += [chance(f, dice, dict(zip(names, columns)), ways) for _ in range(2 * most)] * bool(names)
    found = []
    for at in itertools.chain((at for at in rows if not limits.broken(at)), map(mended, (at for at in rows if limits.broken(at)))):
        if at and at not in found or not names and not found:
            found.append(at)
        if len(found) == most:
            break
    return found


def shape(value):
    """The kind of a value: which case it is, and what is zero or empty in it."""
    if isinstance(value, dict):
        return {name: shape(v) for name, v in value.items()}
    if isinstance(value, list) and value and isinstance(value[0], str):
        return value[0] if value[0] in ("pos", "negsuc") else [value[0], *map(shape, value[1:])]
    return value if isinstance(value, str) else int(bool(value))


def told(answer, place=""):
    """What can be told apart in an answer: {place: the case, the number, or the length of the list that stands there}."""
    if isinstance(answer, dict):
        return {k: v for name, part in answer.items() for k, v in told(part, f"{place}.{name}").items()}
    if isinstance(answer, list) and answer and isinstance(answer[0], str):
        if answer[0] in ("pos", "negsuc"):
            return {place: plain(answer)}
        return {place: answer[0], **{k: v for n, part in enumerate(answer[1:]) for k, v in told(part, f"{place}.{answer[0]}.{n}").items()}}
    return {place: len(answer) if isinstance(answer, list) else answer}


def kinds_of(answers):
    """What kind each of these answers is: [(place, what stands there)]. A number with only a few different values is often a code, so
    each of them counts. Of any other number, only zero is special."""
    parts, seen = [told(answer) for answer in answers], {}
    for part in parts:
        for place, here in part.items():
            seen.setdefault(place, set()).add(here)
    return [[(place, here if len(seen[place]) <= 8 else here == 0) for place, here in part.items()] for part in parts]


def beside(rust, value, said):
    """Values one step from this one. In a list, that's another item at one place, one more or one less: first the letters and
    numbers that the code names, because one of them may be what the next check looks for."""
    ty = Ty(rust)
    if ty.item:
        items = sorted(values("u8" if rust in TEXTS else ty.item, said), key=lambda v: (v not in said.letters, v not in said.near))
        other = [value[:k] + [v] + value[k + 1:] for v in items for k in range(min(len(value), 24)) if v != value[k]]
        return other + ([] if ty.length is not None else [value + [v] for v in items[:9]] + [value[1:], value[:-1]] * bool(value))
    if ty.fields is not None:
        return [dict(value, **{name: v}) for name, t in ty.fields for v in beside(t, value[name], said)]
    if ty.variants:
        return [[*value[:k], v, *value[k + 1:]] for k, (_, t) in enumerate(ty.payload(value), 1) for v in beside(t, value[k], said)]
    return values(rust, said)


class Deeper:
    """Finds more inputs for f, each one step from one that got further than most. A check with many conditions often says no early, and
    the few inputs that get past it are the ones to build on."""

    def __init__(self, f, said, limits, most):
        self.f, self.said, self.limits, self.most = f, said, limits, most
        self.dice, self.columns, self.ways = random.Random(f"{f.name} deeper"), {p: values(t, said) for p, t in f.params}, moves(f, said)
        self.first, self.used = None, []   # how many inputs ran first, and the ones that it has built on

    def rare(self, ran):
        """The inputs with a rare end, in groups, the smallest first: a panic in a place where fewer than half of the first ones end, or
        something in the answer that fewer than one in ten of the first ones have. If there's no such thing, a case or a code that fewer
        than half of them have will do."""
        self.first = self.first or len(ran)
        ends = iter(kinds_of([answer for _, answer, _ in ran if answer is not None]))
        ends = [next(ends) if answer is not None else [("panics", *stop["steps"])] if stop and stop["kind"] == "panic" else [] for _, answer, stop in ran]
        groups, usual = {}, collections.Counter(end for some in ends[:self.first] for end in some)
        for (at, *_), some in zip(ran, ends):
            for end in some:
                groups.setdefault(end, []).append(at)
        panics = sum(n for end, n in usual.items() if end[0] == "panics")
        rare = [end for end in groups if (usual[end] * 2 < max(panics, 1) if end[0] == "panics" else usual[end] * 10 < self.first)]
        rare = rare or [end for end in groups if end[0] != "panics" and not isinstance(end[1], bool) and usual[end] * 2 < self.first]
        return sorted((groups[end] for end in rare), key=len)

    def more(self, ran):
        groups, seeds = self.rare(ran), []
        for turn, group in itertools.product(range(ALIKE), groups):   # by turns the simplest one that is new, and one by chance
            if len(seeds) < SEEDS and (new := [at for at in group if at not in self.used]):
                seeds.append(self.dice.choice(new) if turn % 2 else min(new, key=lambda at: heavy(self.f, at)))
                self.used.append(seeds[-1])
        steps, others = [], [there for at in seeds for way in self.ways if (there := way(at))]
        for at, (p, t) in itertools.product(seeds, self.f.params):
            steps.append([dict(at, **{p: value}) for value in beside(t, at[p], self.said)])
            for value in [*self.columns[p], *(by_chance(t, self.dice, self.columns[p]) for _ in range(8))]:
                others.append(dict(at, **{p: value}))
                alike = [q for q, u in self.f.params if q != p and u == t and at[q] == at[p]]
                others += [dict(others[-1], **{q: value for q in alike})] * bool(alike)
        self.dice.shuffle(others)
        steps = [at for some in itertools.zip_longest(*steps) for at in some if at]
        found, seen = [], {json.dumps(at) for at, *_ in ran}
        for at in (at for pair in itertools.zip_longest(steps, others) for at in pair if at):
            if len(found) < self.most and (text := json.dumps(at)) not in seen and not self.limits.broken(at):
                seen.add(text)
                found.append(at)
        return found


def weight(rust, value):
    """How much there is to read in a value. The input with the least comes first in a report."""
    ty = Ty(rust)
    if rust in SIGNED:
        return weight("u128", abs(plain(value))) + (value[0] != "pos")
    if rust == "char":
        return 1 if chr(value).isalnum() and value < 128 else 3
    if ty.fields is not None:
        return sum(weight(t, value[name]) for name, t in ty.fields)
    if ty.variants:
        return 1 + sum(weight(t, v) for (_, t), v in zip(ty.payload(value), value[1:]))
    if ty.item:
        return sum(2 + weight("u8" if rust in TEXTS else ty.item, v) for v in value)
    return int(value == "true") if rust == "bool" else len(str(value)) + 1 if value > 1 else value


def heavy(f, at):
    return sum(weight(t, at[p]) for p, t in f.params)


def smaller(rust, value):
    """Values of this type with less to read, each one step from this one."""
    ty = Ty(rust)
    if rust == "bool":
        return ["false"]
    if rust == "char":
        return [ord("a")]
    if rust in SIGNED:
        return [signed(way * n) for n in smaller("u128", abs(plain(value))) for way in (1, -1)]
    if ty.fields is not None:
        return [dict(value, **{name: v}) for name, t in ty.fields for v in smaller(t, value[name])]
    if ty.variants:
        return [[ctor] for ctor, _, fields in ty.variants if not fields] + [[*value[:k], v, *value[k + 1:]] for k, (_, t) in enumerate(ty.payload(value), 1) for v in smaller(t, value[k])]
    if ty.item:
        half, places = len(value) // 2, range(len(value))
        shorter = [value[:half], value[half:], *(value[:k] + value[k + 1:] for k in places)] if ty.length is None else []
        return shorter + [value[:k] + [v] + value[k + 1:] for k in places for v in smaller("u8" if rust in TEXTS else ty.item, value[k])]
    return [0, 1, 2, *(10 ** n - 1 for n in range(1, len(str(value))))]


def lighter_inputs(f, at):
    """Inputs with less to read, each one step from this one."""
    lists, found = [p for p, t in f.params if Ty(t).item and Ty(t).length is None], [dict(at, **{p: v}) for p, t in f.params for v in smaller(t, at[p])]
    for p, (q, t) in itertools.product(lists, f.params):   # only what an index points to, also if two are the same
        if t in WIDTHS and at[q] < len(at[p]):
            same = {r: 0 for r, u in f.params if u in WIDTHS and at[r] == at[q]}
            found += [dict(at, **{p: [at[p][at[q]]], q: 0}), dict(at, **{p: [at[p][at[q]]], **same})]
    for n in {len(at[p]) for p in lists if at[p]}:   # and lists that are as long as each other
        for cut in (lambda v: v[:n // 2], lambda v: v[n // 2:], *(lambda v, k=k: v[:k] + v[k + 1:] for k in range(n))):
            found.append(dict(at, **{p: cut(at[p]) for p in lists if len(at[p]) == n}))
    return sorted([row for row in found if heavy(f, row) < heavy(f, at)], key=lambda row: heavy(f, row))


# ---------------------------------------------------------------- what the contract says about them

def sized(text, *says):
    """A lemma about a contract that speaks of `usize_bits`: its proof has to be told that this is 32 or 64."""
    if "usize_bits_cases" in text or not any("usize_bits" in part for part in says):
        return text
    return re.sub(r"(?<![\w.-])grind(?: \(|(?![\w.-]))", lambda m: "grind (usize_bits_cases" + (", " if "(" in m[0] else ")"), text)


class Judge:
    """Asks AnTT which inputs `requires` allows, and whether `ensures` accepts an answer."""

    def __init__(self, copy, target, read):
        self.copy, self.target, self.read = copy, target, read
        self.unfold, self.rounds = {name: "" for name in read}, 0
        self.left, self.late = LIMIT, set()   # the seconds that AnTT has left, and the functions that it had no time for
        self.seen = set()   # each (function's name, [input, answer]) that it was asked about: after other calls, an input can give another answer
        self.settled = set()   # and each of those that it could tell for

    def ask(self, questions, label, split=True, extra=False, most=LIMIT):
        """[(function's name, key, how to write the lemma)]: the ones with a proof, and AnTT's words for the others. `extra` ones are good
        to have, so they don't get much time."""
        files, yes, no, end = [[]], set(), {}, self.left - min(self.left, most, EXTRA if extra else LIMIT)
        for _, some in itertools.groupby(questions, key=lambda question: question[0]):
            some = list(some)
            if split and files[-1] and len(files[-1]) + len(some) > MANY:
                files.append([])
            files[-1] += some
        for k, some in enumerate(files):
            names, stop = list(dict.fromkeys(name for name, _, _ in some)), self.left - (self.left - end) / (len(files) - k)
            more = split and len(names) > 1   # then half of the time is for asking about each one alone
            fine, others, broken = self.ask_file(some, names, label, (self.left - stop) / (1 + more))
            if broken and more:   # one of them breaks the file for all, or takes too long
                for n, name in enumerate(names):
                    alone = self.ask([q for q in some if q[0] == name], label, split, extra, (self.left - stop) / (len(names) - n))
                    fine, others = fine | alone[0], others | alone[1]
            elif broken == "timeout" and not extra:
                self.late |= {*names}
            yes, no = yes | fine, no | others
        return yes, no

    def ask_file(self, questions, names, label, seconds):
        if not questions or seconds < 1:
            self.late |= {*names}
            return set(), {}, None
        lemmas = couplet.Lemmas(self.target, [self.read[name][0] for name in names], couplet.USIZE_IMPORTS)
        for n, (name, key, lemma) in enumerate(questions):
            lemmas.add((name, key), sized(lemma(f"-hunt{n}", self.unfold[name]), *self.read[name][1][:2]))
        self.rounds += 1
        couplet.CRATE_LIMIT, start = seconds, time.time()
        _, collect_errors = couplet.asker(self.copy, self.target, lambda text: None)
        failed, broken = collect_errors(lemmas, f"hunt-{self.rounds}-{label}")
        self.left -= time.time() - start
        return (set(), {}, broken) if broken else ({key for _, _, key in lemmas.ranges if key not in failed}, failed, None)

    def twice(self, questions, label, split=True, extra=False):
        """Like `ask`, and once more for the refused ones whose refusal names a spec to look into."""
        yes, no = self.ask(questions, label, split, extra)
        wider = {name: couplet.names_to_unfold([b for (other, _), blocks in no.items() if other == name for b in blocks], self.unfold[name]) for name in self.read}
        again = [q for q in questions if (q[0], q[1]) in no and wider[q[0]] != self.unfold[q[0]]]
        self.unfold = wider
        more, still = self.ask(again, label + "-again", extra=extra)
        return yes | more, {**{key: text for key, text in no.items() if key not in more}, **still}

    def allowed(self, name, key, at, clause=""):
        """`clause` is one that the copy has now, on top of what `requires` says."""
        f, (known, _, _), _ = self.read[name]
        return name, key, lambda tag, unfold: sized(couplet.allowed_lemma(f, at, "Lift" if clause else known, tag, unfold), clause)

    def ruled_out(self, name, key, at, clause):
        return name, key, lambda tag, unfold: sized(couplet.ruled_out_lemma(self.read[name][0], at, tag, unfold), clause)

    def accepted(self, name, key, at, answer):
        f, (req, ens, _), _ = self.read[name]
        return name, key, lambda tag, unfold: couplet.answer_lemma(f, at, answer, req, ens, tag, unfold)

    def impossible(self, name, key, at):
        f, (req, _, _), _ = self.read[name]
        return name, key, lambda tag, unfold: couplet.impossible_lemma(f, at, req, tag, True, unfold)

    def refused(self, name, key, at, answer, more=()):
        f, (req, ens, _), _ = self.read[name]
        return name, key, lambda tag, unfold: couplet.refused_lemma(f, at, answer, req, ens, tag, unfold, more)

    def at_each(self, name, at, answer):
        """What `ensures` says about every number, `(i : ℕ) → …`, at each place of the longest list here. AnTT tries these by itself
        only if the contract gives a small limit."""
        f, (_, ens, _), _ = self.read[name]
        most = min(12, max([len(v) for v, t in [*((at[p], t) for p, t in f.params), (answer, f.ret)] if Ty(t).item], default=0))
        found = []
        for way, text in couplet.said_by(couplet.whole_ensures(f, ens)):
            slots = []
            while cut := couplet.cut_at(text, ("→",)):
                about = re.fullmatch(r"\(([^():]+) : ℕ\)", cut[0].strip())
                slots += [range(most)] * len(about[1].split()) if about else "_"
                text = cut[2]
            while slots and slots[-1] == "_":
                slots.pop()
            found += [" ".join([f"hr{way}", *map(str, row)]) for row in itertools.product(*slots)] if slots else []
        return found[:60]


def limited(read):
    """Whether `requires` can rule out an input. If the source has one, it counts even where Couplet reads `Unit` for it: a `where` that asks
    for a trait gives the contract one more argument, and then that `Unit` is about the argument."""
    f, (req, *_), _ = read
    return f.has_requires or not couplet.is_unit(req)


def spread(rows, most):
    """Some of these: the first half as they come, then others from all over the rest."""
    head, rest = rows[:most // 2], rows[most // 2:]
    return [*head, *rest[::max(1, -(-len(rest) // max(most - len(head), 1)))]]


def by_turns(kinds, dice):
    """The numbers of these answers in the order to ask AnTT about them: one of each kind by turns, the simplest one or one by chance.
    A wrong answer is often of a kind that's rare, and there may be no time for all of them."""
    groups = {}
    for k, kind in enumerate(kinds):
        groups.setdefault(json.dumps(kind), []).append(k)
    lines = [dict.fromkeys(k for pair in zip(some, dice.sample(some, len(some))) for k in pair) for some in groups.values()]
    return [k for turn in itertools.zip_longest(*lines) for k in turn if k is not None]


def is_bad(f, stop):
    """Whether this stop breaks a promise. Rattle allows a panic, unless the function says that it never panics."""
    return stop is not None and (stop["kind"] == "fault" or stop["kind"] == "panic" and f.never_panics)


# ---------------------------------------------------------------- a `requires` that rules it out

# A number or a length in the input that a clause can name: how AnTT writes it, its type, the most it can be, how to get it, and how to
# make an input with another number there.
Place = collections.namedtuple("Place", "text kind top get put")
# What a clause compares: the text, the type, how to get its number, how much there is to read, what binds it (0 for a sum, 1 for a product,
# 2 for a single thing), the places in it, and whether it stands in the code.
Term = collections.namedtuple("Term", "text kind get size binds places said")


def places_in(f):
    """{how the code writes it: Place}"""
    found = {}

    def look_into(code, text, now, t, get, put):
        ty = Ty(t)
        if t in WIDTHS:
            found[code] = Place(text + now, t, ty.bound - 1, get, put)
        elif ty.item and ty.length is None:
            some = Ty(ty.item).samples()[:1]
            found[f"{code}.len()"] = Place(f"length {text}{now or '.now' * ty.wrapped}", "usize", couplet.SLICE_LIMIT, lambda at: len(get(at)),
                                           lambda at, n: put(at, list(itertools.islice(itertools.cycle(get(at) or some), n))))
        for name, kind in ty.fields or ():
            look_into(f"{code}.{name.removeprefix('field-')}", f"{text}{now}.{name}", "", kind, lambda at, name=name: get(at)[name],
                      lambda at, v, name=name: put(at, dict(get(at), **{name: v})))

    for p, t in f.params:
        if p not in f.unnamed:
            look_into(p, p, {"&": ".now", "&mut": ".old"}.get(f.refs.get(p), ""), t, lambda at, p=p: at[p], lambda at, v, p=p: dict(at, **{p: v}))
    return found


def terms_in(f, said, most=30):
    """What a clause can compare: these places, what the code works out from them, like `row * width + col`, and then a few sums and products
    that don't stand in the code."""
    places, found = [Term(place.text, place.kind, place.get, 1, 2, {place.text}, True) for place in places_in(f).values()], []
    number = lambda n: Term(str(n), None, lambda at: n, 1, 2, set(), True)
    names = {**{name: number(n) for name, n in said.constants.items()}, **dict(zip(places_in(f), places))}
    words = re.findall(r"\w+(?:\.\w+)*(?:\(\))?|<<|>>|\S", said.code) + [""] * 3

    def joined(sign, a, b):
        level = int(sign in "*/%")
        x, y = f"({a.text})" if a.binds < level else a.text, f"({b.text})" if b.binds <= level else b.text   # `a * b / 3` is `(a * b) / 3`
        return Term(f"{x} {sign} {y}", a.kind or b.kind, lambda at: Limits.WORK[sign](a.get(at), b.get(at)), a.size + b.size + (sign == "-"), level, a.places | b.places, True)

    def read(k, levels=("+-", "*/%")):
        """The sum, the product or the single thing at this word, and where it ends."""
        if levels:
            signs, (term, k) = levels[0], read(k, levels[1:])
            while words[k] and (words[k] in signs or signs != "+-" and words[k] in ("<<", ">>") and words[k + 1].isdigit()):
                sign, (other, end) = words[k], (number(2 ** min(int(words[k + 1]), 128)), k + 2) if words[k] in ("<<", ">>") else read(k + 1, levels[1:])
                term, k = joined({"<<": "*", ">>": "/"}.get(sign, sign), term, other), end
                found.extend([term] * bool(term.kind))
            return term, k
        while words[k] in ("*", "&"):
            k += 1
        if words[k] == "(":
            term, k = read(k + 1)
            if words[k] != ")":
                raise ValueError(words[k])
        else:
            term = names.get(words[k]) or number(numbers_said(words[k])[0])
        k += 1
        while words[k] == "as":
            term, k = term._replace(kind=term.kind and words[k + 1]), k + 2
        return term, k

    for k, word in enumerate(words):
        try:
            if word == "let" and "=" in words[k:k + 6]:   # a name for one of these
                names.pop(words[k + 1], None)
                term, end = read(words.index("=", k) + 1)
                names.update({words[k + 1]: term} if words[end] == ";" else {})
            elif not (word in ("*", "&") and re.search(r"[\w)\]]$", words[k - 1]) or words[k - 1] in ("-", "*", "/", "%", "<<", ">>")):
                read(k)   # elsewhere, it belongs to what is on its left
        except (ValueError, IndexError, RecursionError):
            pass
    found.sort(key=lambda term: term.size)
    more = [joined(sign, a, b) for a, b in itertools.combinations(places[:6], 2) for sign in "+*"]
    more += [joined("*", a, number(n)) for a in places[:6] for n in said.near if 1 < n <= 4096]
    different = {}
    for term in [*places, *found, *(term._replace(size=term.size + 3, said=False) for term in more)]:
        different.setdefault(term.text, term)
    return list(different.values())[:max(most, len(places))]


def clauses(f, said, good, bad):
    """Simple clauses that hold for every good input and rule out some bad ones, the plainest first: [(how much there is to read, the clause,
    a test, the bad ones it still lets through, as the bits of a number)]."""
    found, every, widths, known = {}, 2 ** len(bad) - 1, {8, 16, 32, 64, 128}, {0, 1, 2, *said.near}
    near = {n for m in known | widths for n in (m, m + 1)}
    powers = {2 ** k for w in widths for k in (w - 1, w)}
    fair = powers | {abs(m + way * n) for m in known for n in known for way in (1, -1)}
    fits_in = lambda n, kind: kind != "usize" or not 2 ** 32 < n < 2 ** 64 or said.usize == "2 ^ 64"   # `n < 2 ^ 63` isn't enough with 32 bits

    def add(size, clause, test):
        if clause not in found and (left := sum(1 << k for k, at in enumerate(bad) if test(at))) != every:
            found[clause] = size, clause, test, left

    def written(n, kind):
        """A number as people write it in a contract."""
        return said.usize if n == 2 ** 64 and kind == "usize" else f"2 ^ {n.bit_length() - 1}" if n > 2 ** 16 and n & (n - 1) == 0 else str(n)

    different = {}
    for term in terms_in(f, said):
        different.setdefault((*map(term.get, good), *map(term.get, bad)), term)   # one way to write each is enough
    rows = [(term, numbers[:len(good)], numbers[len(good):]) for numbers, term in different.items()]
    for (text, kind, get, size, binds, places, stands), fine, broke in rows:
        most, least, usual = max(fine), min(fine), {2 ** WIDTHS.get(kind, 64)}
        price = lambda n: 0 if n in near | usual else 1 if n in fair else 4
        for n in sorted(n for n in near | usual | fair | {most + 1} & {*broke} if max(most, 2 * (binds < 2)) < n <= max(broke) and fits_in(n, kind))[:4]:
            ends_there = n - 1 in known | widths and n not in known | widths | usual | powers
            add(size + price(n),
                f"{text} ≤ {written(n - 1, kind)}" if ends_there else f"{text} < {written(n, kind)}", lambda at, get=get, n=n: get(at) < n)
        for n in sorted((n for n in near | fair | {least} & {n + 1 for n in broke} if min(broke) < n <= least and fits_in(n, kind)), reverse=True)[:4]:
            add(size + price(n), f"{written(n - 1, kind)} < {text}" if n == 1 or n - 1 in known and n not in known else f"{written(n, kind)} ≤ {text}",
                lambda at, get=get, n=n: n <= get(at))
        if most == least and most > 2 * (binds < 2) and (most in known or {most - 1, most + 1} & {*broke}):
            add(size + 1 + price(most), f"{text} ≡ {written(most, kind)}", lambda at, get=get, n=most: get(at) == n)
        for (other, _, limit, more, _, others, stand), fits, breaks in rows:
            shared = bool(places & others)
            if other == text or size + more > 6 or shared and not (stands and stand):
                continue
            room, short = min(b - a for a, b in zip(fine, fits)), {b - a for a, b in zip(broke, breaks)}
            if fine == fits:
                add(size + more + 1, f"{text} ≡ {other}", lambda at, get=get, limit=limit: get(at) == limit(at))
            offsets = {0, 1} if shared else {m * way for m in known for way in (1, -1)} | {room} & {n + 1 for n in short}
            for n in sorted((n for n in offsets if min(short) < n <= room and abs(n) < 2 ** 16), reverse=True)[:4]:
                clause = f"{text} < {other}" if n == 1 else f"{text} + {n} ≤ {other}" if n > 0 else f"{text} ≤ {other}" + f" + {-n}" * (n < 0)
                add(size + more + (0 if n in (0, 1) else 1.5 if abs(n) in said.near else 2 if abs(n) in known else 4), clause, lambda at, get=get, limit=limit, n=n: get(at) + n <= limit(at))
    return sorted(found.values(), key=lambda row: (row[0], len(row[1])))


def holds(idea, at):
    return all(test(at) for test in idea[1])


def fitting(f, said, good, bad, always=True):
    """Every idea that fits, the plainest first: one to three clauses that hold for every good input and for no bad one, and a test for each.
    If there are none, some that only count when a number isn't 0. A loop that never starts can't go wrong."""
    rows = clauses(f, said, good, bad) if good and bad else []
    found, part = [(row[0], [row]) for row in rows if not row[3]], [row for row in rows if row[3]]
    for some, most in ((2, 80), (3, 30)):
        if some == 3 and found:
            break
        for chosen in itertools.combinations(part[:most], some):
            left = -1
            for row in chosen:
                left &= row[3]
            if not left:
                found.append((sum(row[0] for row in chosen) + some, chosen))
    ideas = [(size, " × ".join(row[1] for row in chosen), [row[2] for row in chosen]) for size, chosen in found]
    ideas = [(text, tests) for _, text, tests in sorted(ideas, key=lambda idea: (idea[0], len(idea[1])))]
    for text, _, _, get, _ in places_in(f).values() if always and not ideas else ():
        if all(map(get, bad)):
            ideas += [(f"0 < {text} → {idea}", [lambda at, get=get, test=test: not get(at) or test(at) for test in tests])
                      for idea, tests in fitting(f, said, [at for at in good if get(at)], bad, False)]
    return ideas


def edges(f, runner, good, bad, limits):
    """Look for the exact edge between the inputs that work and the ones that stop f, one number or length at a time, and add what turns up."""
    left = EDGES

    def run(rows, stops):
        """Gives {position: whether it worked}."""
        nonlocal left
        new = [at for at in rows if at not in good and at not in bad and not limits.broken(at)]
        left -= bool(new)
        for at, _, stop in runner.feed(f, new, stops) if new else ():
            (bad if is_bad(f, stop) else good if stop is None else []).append(at)
        return {k: at in good for k, at in enumerate(rows) if at in good or at in bad}

    for at, place in [(at, place) for at in sorted(bad, key=lambda at: heavy(f, at))[:6] for place in places_in(f).values()]:
        beside = lambda: next((place.get(g) for g in good if place.put(g, 0) == place.put(at, 0)), None)
        if beside() is None:
            run([place.put(at, n) for n in (0, 1, place.top)], 3)
        for stops in (place.get(at), 0, place.top):   # below and above what works
            fine = beside()
            if fine is None or run([place.put(at, stops)], 1).get(0) is not False:
                continue
            while abs(stops - fine) > 1 and left > 0:
                step = max(1, abs(stops - fine) // 17) * (1 if stops > fine else -1)
                line = [n for n in (fine + step * k for k in range(1, 18)) if min(fine, stops) < n < max(fine, stops)]
                result = run([place.put(at, n) for n in line], 1)
                stops, was = next((line[k] for k, worked in result.items() if not worked), stops), (fine, stops)
                fine = next((line[k] for k, worked in reversed(result.items()) if worked), fine)
                if (fine, stops) == was:
                    break


def to_tell(f, said, limits, good, bad, dice):
    """The plainest idea that fits, inputs where it and another one that fits disagree, inputs that should work if it's right, and some that
    should break f: only one of its clauses rules them out."""
    fits, known, places = fitting(f, said, good, bad)[:60], good + bad, list(places_in(f).values())
    if not fits:
        return None, [], [], []
    columns, best = {p: values(t, said) for p, t in f.params}, fits[0]
    pool = [chance(f, dice, columns) for _ in range(300)]
    for at in dice.choices(known, k=300):
        p = dice.choice([p for p, _ in f.params])
        pool += [dict(at, **{p: v}) for v in dice.choices(columns[p], k=1)]
        if len(places) > 1:   # two numbers next to each other
            one, two = dice.sample(places, 2)
            pool.append(one.put(at, min(one.top, max(0, two.get(at) + dice.choice((-2, -1, 0, 1))))))
    for at, place, idea in itertools.product(dice.choices(known, k=8), places, fits[:12]):   # right where an idea changes its mind
        for a, b in ((place.get(at), 0), (place.get(at), place.top)):
            if holds(idea, place.put(at, a)) != holds(idea, place.put(at, b)):
                while abs(a - b) > 1:
                    half = (a + b) // 2
                    a, b = (half, b) if holds(idea, place.put(at, half)) == holds(idea, place.put(at, a)) else (a, half)
                pool += [place.put(at, a), place.put(at, b)]
    seen = {json.dumps(at) for at in known}
    pool = sorted({key: at for at in pool if (key := json.dumps(at)) not in seen and not limits.broken(at)}.values(), key=lambda at: heavy(f, at))
    apart, failed = [], [[k for k, test in enumerate(best[1]) if not test(at)] for at in pool]
    for other in fits[1:]:
        if all(holds(best, at) == holds(other, at) for at in apart):
            apart += next(([at] for at, out in zip(pool, failed) if holds(other, at) == bool(out)), [])
    yes = spread([at for at, out in zip(pool, failed) if not out and at not in apart], 120)
    no = [at for k in range(len(best[1])) for at in spread([at for at, out in zip(pool, failed) if out == [k] and at not in apart], 12 // len(best[1]))]
    return best, apart[:40], yes, no


def suggest(judge, runner, broken, tried, said, limits):
    """{name: (a clause for `requires`, inputs that work, inputs that break the function)}. The clause has to tell these apart, and then
    new ones, too. A wrong answer only gets one where no other answer would do, because otherwise the code can be at fault. And a wrong
    use of memory gets none: the interpreter only sees some of them, so an input that seems to work may not."""
    found, good, bad, wrong = {}, {}, {}, {}
    runner.spent.clear()
    for name, (_, how, _) in broken.items():
        if how["kind"] != "answer" and how.get("name") not in MEMORY:
            row = tried[name]
            good[name], bad[name] = row.accepted if how["kind"] == "impossible" else row.worked(), row.bad()
            wrong[name] = [at for at, _ in row.refused]

    def narrow(name):
        """Rule out ideas by running the function, which is quick. AnTT comes in later."""
        f, looked = judge.read[name][0], False
        try:
            for turn in range(TURNS):
                idea, apart, yes, no = to_tell(f, said[name], limits[name], good[name], bad[name], random.Random(f"{name} {turn}"))
                if not idea and not looked:   # maybe the number to name stands nowhere in the code
                    looked = edges(f, runner, good[name], bad[name], limits[name]) or True
                    continue
                if not idea:
                    break
                if not (ran := [row for rows, stops in ((apart, STOPS), (yes, 3), (no, STOPS)) if rows for row in runner.feed(f, rows, stops)]):
                    break
                for at, _, stop in ran:
                    (bad[name] if is_bad(f, stop) else good[name] if stop is None else []).append(at)
                if not apart and all(holds(idea, at) != is_bad(f, stop) for at, _, stop in ran):
                    break
        except couplet.CoupletError:   # such as an input that takes too long
            pass

    at_once(narrow, [name for name in good if broken[name][1]["kind"] != "impossible" and limits[name].whole])
    for turn in range(ROUNDS):
        rows = {}
        for name in [name for name in good if name not in found]:
            f, dice = judge.read[name][0], random.Random(f"{name} last {turn}")
            idea, apart, yes, no = to_tell(f, said[name], limits[name], good[name], bad[name], dice)
            if idea:
                found[name], rows[name] = idea, apart + spread(yes, 40) + no
            elif not turn:   # a few more to learn from
                columns = {p: values(t, said[name]) for p, t in f.params}
                rows[name] = [at for at in (chance(f, dice, columns) for _ in range(300)) if not limits[name].broken(at)][:40]
        if not rows:
            break
        for name, row in try_out(judge, runner, {name: some for name, some in rows.items() if some}, said, first=2 * ASKED).items():
            worked, broke = row.accepted if broken[name][1]["kind"] == "impossible" else row.worked(), row.bad()
            if name in found and (row.error or not all(holds(found[name], at) for at in worked) or any(holds(found[name], at) for at in broke)):
                del found[name]
            good[name] += worked
            bad[name] += broke
            wrong[name] += [at for at, _ in row.refused]
    rest = {}   # the last word has everything that ran, also on the way to a lighter input and to the clause, and AnTT hasn't seen all of those answers
    for name in found:
        f = judge.read[name][0]
        back = {json.dumps(row): row for some in runner.ran[name] for *row, stop in some if f.has_ensures and not stop and row[1] is not None}
        rest[name] = sorted((row for key, row in back.items() if (name, key) not in judge.seen), key=lambda row, f=f: heavy(f, row[0]))
    yes, no = settle(judge, rest, 2 * ASKED, min(EXTRA, judge.left / 2), every=True)
    for name, k in sorted(yes | no):
        (wrong if (name, k) in no else good)[name].append(rest[name][k][0])
    none, _ = judge.twice([judge.impossible(name, k, at) for name in found for k, at in enumerate(wrong[name])], "none")
    for name, idea in [*found.items()]:
        f, ran = judge.read[name][0], [row for some in runner.ran[name] for row in some]
        works = good[name] if broken[name][1]["kind"] == "impossible" else [at for at, _, stop in ran if not stop and at not in wrong[name]]
        if (any(stop and stop["name"] in MEMORY for *_, stop in ran) or any((name, k) not in none for k in range(len(wrong[name])))
                or any(holds(idea, at) for at in wrong[name] + [at for at, _, stop in ran if is_bad(f, stop)]) or not all(holds(idea, at) for at in works)):
            del found[name]
    return {name: (clause, good[name], sorted(bad[name], key=lambda at: heavy(judge.read[name][0], at))) for name, (clause, _) in found.items()}


def confirmed(judge, found, names=None):
    """The names whose clause AnTT accepts: put into the copy, it rules out the inputs that broke the function, and still allows
    one that works."""
    names, texts, questions = list(found) if names is None else names, {}, []
    for name in sorted(names, key=lambda name: -judge.read[name][0].body_open):
        f, (clause, good, bad) = judge.read[name][0], found[name]
        path = judge.copy / "src" / f.file
        text = path.read_text()
        texts.setdefault(path, text)
        path.write_text(f"{text[:f.body_open]}requires {{ {clause} }} {text[f.body_open:]}")
        questions += [judge.ruled_out(name, ("out", k), at, clause) for k, at in enumerate(spread(bad, 6))]
        questions += [judge.allowed(name, ("in", k), at, clause) for k, at in enumerate(spread(good, 6))]
    yes, _ = judge.twice(questions, "clause", split=False)
    for path, text in texts.items():
        path.write_text(text)
    if not yes and len(names) > 1:   # one that doesn't build breaks the copy for all
        half = len(names) // 2
        return confirmed(judge, found, names[:half]) + confirmed(judge, found, names[half:])
    return [name for name in names if all((name, key) in yes for other, key, _ in questions if other == name and key[0] == "out")
            and any((name, ("in", k)) in yes for k in range(6))]


# ---------------------------------------------------------------- one crate

def promises(f, text, root_text):
    """Whether f says that it never panics. Its crate can say so for all of them, and then a clause of its own may take that back."""
    text, root_text, clauses = map(couplet.strip_comments, (text, root_text, f.clauses_text))
    own = couplet.attributes_above(text, f.start)[0]
    crate = {m[1] for m in re.finditer(r"#\s*!\s*\[\s*(\w+)\s*\]", root_text)
             if not sum(map(couplet.bracket_delta, root_text[:m.start()]))}   # inside brackets, it's a macro's text and not the crate's
    by_crate = "never_panics" in crate or "total" in crate and not re.search(r"\bpartial\b", " ".join(own))
    # A function with a `spec` clause isn't read at all. Here that word is only a name, as in `result ≡ spec.sum_of items`.
    f.never_panics = bool({"total", "never_panics"} & set(own) or re.search(r"\bpanics_only_if\s*\{\s*⊥\s*\}", clauses)
                          or by_crate and not re.search(r"\bpanics_only_if\b", clauses))


def hunt_crate(crate_dir, only=None):
    """What Hunt finds in one crate, function by function."""
    usual, door = couplet.CRATE_LIMIT, NextDoor(crate_dir)
    couplet.CRATE_LIMIT, couplet.SKIM, door.note = LIMIT, door, True
    try:
        with couplet.only_run_in(couplet.work_name(crate_dir)):
            return hunt_held_crate(crate_dir, door, only)
    finally:
        couplet.CRATE_LIMIT, couplet.SKIM = usual, None


def not_run(name, why):
    return {"function": name, "found": "not run", "why": why}


def hunt_held_crate(crate_dir, door, only):
    report = couplet.check_held_crate(crate_dir, log=lambda text: None, among={only} if only else True)
    if "error" not in report and "log" in report and (said := Path(report["log"]).read_text(errors="replace")):   # nothing in it can run before it compiles
        why = next((e["why"] for e in report["functions"] if "proofs aren't checked" in e["why"]), None) or no_build(said).replace(f"`{door.name}`", f"`{crate_dir.name}`")
        report["error"] = "AnTT ran out of time for its contracts" if said.startswith("TIMEOUT") else why
    if "error" in report:
        return {key: report[key] for key in ("crate", "target", "error") if key in report}
    if only:
        report.pop("unread_public", None)   # it counts all the others
    read, entries = report.pop("read", {}), {e["function"]: not_run(e["function"], e["why"].removeprefix("not checked: ")) for e in report["functions"]}
    if only and not read and not entries:
        raise couplet.CoupletError(f"couplet: Couplet reads no public function {only} here. Use its module path, like tables::length.")
    if read:
        copy, target, root = couplet.WORK / couplet.work_name(crate_dir), report["target"], couplet.root_file(crate_dir)
        sources = {path.relative_to(crate_dir / "src").as_posix(): path.read_text() for path, _ in couplet.module_files(crate_dir, root)}
        said = {}
        usize = "2 ^ 64" if couplet.only_64_bits(sources[root.name]) else "2 ^ usize_bits"
        for k, (name, (f, (req, ens, _), _)) in enumerate(read.items()):
            f.number, f.usize_bits = k, 64   # the interpreter runs everything as on x86-64
            promises(f, sources[f.file.as_posix()], sources[root.name])
            said[name] = Said(f, sources, f"{req} {f.clauses_text} {ens}", usize)
        pieces = pieces_of_checkout(door, target) if door.checkout else pieces_of_kit(copy, target)
        if pieces.name != target and couplet.asks_where(crate_dir, SAYS_ITS_NAME, SAYS_ITS_NAME):   # its answers could be other ones
            return {"crate": report["crate"], "target": target,
                    "error": f"it may use `module_path!`, `type_name` or `TypeId`, and Hunt's copy of it has another name, because `{target}` is a keyword"}
        runner = Runner(crate_dir, door.folder / "plain", pieces, [f for f, _, _ in read.values()])
        if runner.broken:
            return {"crate": report["crate"], "target": target, "error": f"Hunt's copy of it doesn't compile: {runner.broken}"}
        judge = Judge(copy, target, {f.name: read[f.name] for f in runner.functions})
        entries.update({name: not_run(name, why) for name, why in runner.dropped.items()})
        entries.update(look(crate_dir, door, runner, judge, said))
    report["functions"] = [entries[name] for name in sorted(entries)]
    return report


def at_once(work, jobs):
    """Do this for each job, side by side."""
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        try:
            return list(pool.map(work, jobs))
        except KeyboardInterrupt:
            couplet.STOPPED.set()
            raise


class Tried:
    """What came of the inputs that one function ran on."""

    def __init__(self, f, ran=(), error=None, left=0, slow=False):
        self.f, self.error, self.left, self.slow = f, error, left, slow   # `left` inputs didn't run
        self.stops = [(at, stop) for at, _, stop in ran if stop and stop["kind"] != "other"]
        self.lost = sum(stop is not None and stop["kind"] == "other" for *_, stop in ran)
        self.unread = sum(answer is None and not stop for _, answer, stop in ran)
        self.answers = sorted([(at, answer) for at, answer, stop in ran if not stop and answer is not None], key=lambda row: heavy(f, row[0]))
        self.accepted = [] if f.has_ensures else [at for at, _ in self.answers]   # inputs whose answer meets `ensures`
        self.refused, self.unclear = [], None                                     # (input, answer) that doesn't, and why AnTT can't tell

    def bad(self):
        return [at for at, stop in self.stops if is_bad(self.f, stop)] + [at for at, _ in self.refused]

    def worked(self):
        refused = [at for at, _ in self.refused]
        return [at for at, _ in self.answers if at not in refused]

    def notes(self):
        """What there is to say about a function where nothing turned up."""
        at_first = lambda rows: "at " + couplet.shown_inputs(couplet.shown_at(self.f, min(rows, key=lambda at: heavy(self.f, at))))
        if bad := self.bad():   # not in a run of its own
            yield f"{at_first(bad)} it breaks, but only after other calls"
        elif self.stops:
            at, stop = min(self.stops, key=lambda row: heavy(self.f, row[0]))
            yield "none of them got to the end: " * (len(self.stops) > 1 and not self.answers and not self.unread) + f"{at_first([at])} it {stop['what']}"
            if self.left and not self.slow:
                yield f"{len(self.stops)} of them ended like that, so Hunt left {self.left} more out"
        if self.unclear:
            yield self.unclear
        if self.unread and self.f.has_ensures:
            yield f"Hunt can't read {self.unread} of its answers"
        if self.lost:
            yield f"{self.lost} more {'was' if self.lost == 1 else 'were'} too much for the interpreter"
        if self.slow:
            yield "it's slow, so its time was up after that"


def further(f, said, ran, left):
    """The inputs to go on with after many stops that Rattle allows. Often one check at the start turns the same kind of input down
    again and again, like `assert!(i < xs.len())`, and what comes after it would hardly run."""
    through, stopped = [at for at, _, stop in ran if not stop], [at for at, _, stop in ran if stop]
    if ideas := fitting(f, said, through, stopped)[:12]:   # the more of them let an input through, the sooner it runs
        votes = [(sum(holds(idea, at) for idea in ideas), at) for at in left]
        return [at for n, at in sorted(votes, key=lambda vote: -vote[0]) if n]
    known = [shape(at) for at in through], [shape(at) for at in stopped]
    if rows := [at for at in left if shape(at) in known[0] or shape(at) not in known[1]]:
        return rows
    size, rows = lambda at: json.dumps([len(v) if isinstance(v, list) else v for v in at.values()]), {}
    for at in left:   # all kinds of input stop it, so first one of each length and number that it hasn't seen
        rows.setdefault(size(at), []).append(at)
    seen = {size(at) for at in stopped}
    return [some[0] for key, some in rows.items() if key not in seen] + [at for key, some in rows.items() for at in some[key not in seen:]]


def try_out(judge, runner, rows, said, more=None, first=ASKED):
    """Ask AnTT which of these inputs `requires` allows, run each function on those, and ask AnTT whether `ensures` accepts the
    answers: {name: Tried}. `more` finds more inputs once the first ones have run."""
    def run(rows, extra=False):
        asked = {name: some for name, some in rows.items() if limited(judge.read[name])}
        yes, _ = judge.twice([judge.allowed(name, k, at) for name, some in asked.items() for k, at in enumerate(some)], "allowed", extra=extra)
        rows = rows | {name: [at for k, at in enumerate(some) if (name, k) in yes] for name, some in asked.items()}
        return dict(zip(rows, at_once(lambda name: run_one(judge.read[name][0], rows[name], 1 if extra else AGAIN), rows)))

    def run_one(f, rows, times):
        if not rows:
            return [], "AnTT ran out of time" if f.name in judge.late else "AnTT can't confirm that its contract allows any of Hunt's inputs", 0
        ran, planned = [], len(rows)
        try:
            for _ in range(times):
                ran += (new := runner.feed(f, rows, STOPS // (2 if ran else 1)))
                if len(new) == len(rows) or any(is_bad(f, stop) for *_, stop in ran):
                    break
                rows = further(f, said[f.name], ran, rows[len(new):])
        except couplet.CoupletError as error:
            return [], str(error).removeprefix("couplet: "), 0
        if all(stop and stop["kind"] == "other" for *_, stop in ran):
            return [], ran[0][2]["what"] if ran else "its time was up", 0
        return ran, None, planned - len(ran)

    ran = run(rows)
    for _ in range(DEEPER) if more else ():
        extra = {name: some for name, (known, *_) in ran.items() if (some := more(name, known))}
        for name, (known, _, left) in (run(extra, extra=True) if extra else {}).items():
            ran[name] = ran[name][0] + known, None, ran[name][2] + left
    tried = {name: Tried(judge.read[name][0], *found, slow=runner.spent[name] > SECONDS) for name, found in ran.items()}
    answers = {name: row.answers for name, row in tried.items() if row.f.has_ensures and row.answers}
    yes, refused = settle(judge, answers, first)
    for name, rows in answers.items():
        tried[name].accepted = [at for k, (at, _) in enumerate(rows) if (name, k) in yes]
        tried[name].refused = [row for k, row in enumerate(rows) if (name, k) in refused]
        if (settled := len(tried[name].accepted) + len(tried[name].refused)) < len(rows):
            tried[name].unclear = f"AnTT settled {settled or 'none'} of its {len(rows)} answers" + " before its time was up" * (name in judge.late)
    return tried


def settle(judge, answers, size, left=0, every=False):
    """Ask AnTT about these answers, {name: [(input, answer)]} with the lightest input first: the (name, number) of each one that `ensures`
    accepts, and of each one that it refuses. AnTT gets `size` of each function, and then more and more of them for EXTRA seconds, or for `left`
    seconds in all. After a refused one only a lighter input is news, and it gets no more of a function if it can't tell for most of them. If
    `every` one counts, it gets them all, the ones of such a function last."""
    yes, refused = set(), set()

    def compare(numbers, extra=0):
        """Ask whether `ensures` accepts these answers, {name: [their numbers]}, and whether it refuses the ones that AnTT finds no proof
        for. `extra` ones only get so many seconds."""
        ask = [judge.accepted(name, k, *answers[name][k]) for name, some in numbers.items() for k in some]
        judge.seen.update((name, json.dumps(answers[name][k])) for name, k, _ in ask)
        fine, no = judge.ask(ask, "more", extra=True, most=extra) if extra else judge.twice(ask, "answers")
        yes.update(fine)
        doubted = [(name, k) for name, k, _ in ask if (name, k) in no or not extra and (name, k) not in fine]
        refused.update(judge.twice([judge.refused(name, k, *answers[name][k]) for name, k in doubted], "refused")[0])
        each = {(name, k): judge.at_each(name, *answers[name][k]) for name, k in doubted if (name, k) not in refused}
        refused.update(judge.ask([judge.refused(name, k, *answers[name][k], facts) for (name, k), facts in each.items() if facts], "each")[0])
        judge.settled.update((name, json.dumps(answers[name][k])) for name, k, _ in ask if (name, k) in yes or (name, k) in refused)

    kinds = {name: kinds_of([answer for _, answer in rows]) for name, rows in answers.items()}
    todo, later = {name: by_turns(some, random.Random(f"{name} answers")) for name, some in kinds.items()}, {}
    while todo:   # AnTT gets the first ones, and then more and more of them for `left` seconds
        now, start = {name: line[:size] for name, line in todo.items()}, judge.left
        compare(now, extra=left)
        for name, some in now.items():
            todo[name] = todo[name][size:]
            if (wrong := [k for other, k in refused if other == name]) and not every:   # only a simpler one is news then, and it's often of the same kind
                todo[name] = sorted((k for k in todo[name] if k < min(wrong)), key=lambda k: kinds[name][k] != kinds[name][min(wrong)])
            if 4 * sum((name, k) in yes or (name, k) in refused for k in some) < len(some):   # AnTT can't tell for most of them
                later[name], todo[name] = todo[name], []
        todo, took = {name: line for name, line in todo.items() if line}, max(start - judge.left, .1)
        if every and not todo:
            todo, later = {name: line for name, line in later.items() if line}, {}
        left = left - took if left else EXTRA
        size = int(size * min(4, left / took))
        if left < 2 or size < 8:
            break
    return yes, refused


def look(crate_dir, door, runner, judge, said):
    """Run the functions, ask AnTT about what came back, and say what broke: {name: entry}."""
    limits = {name: Limits(read[1][0] if limited(read) else "") for name, read in judge.read.items()}
    most = max(INPUTS, min(4 * INPUTS, 20 * INPUTS // max(len(runner.functions), 1)))
    plan = {f.name: (f, said[f.name], limits[f.name], most if limits[f.name].whole else UNREAD) for f in runner.functions}
    deeper = {name: Deeper(*each) for name, each in plan.items()}
    tried = try_out(judge, runner, {name: inputs_for(*each) for name, each in plan.items()}, said, lambda name, ran: deeper[name].more(ran))

    def lightest(name):
        """The simplest input that breaks this function, also in a run of its own: (input, how, answer)."""
        row, f = tried[name], tried[name].f
        broke = [(at, None, stop) for at, stop in row.stops if is_bad(f, stop)] + [(at, answer, None) for at, answer in row.refused]
        for at, answer, stop in sorted(broke, key=lambda found: heavy(f, found[0]))[:3]:
            try:
                _, same, again = runner.feed(f, [at])[0]
            except (couplet.CoupletError, IndexError):   # or no time was left
                continue
            if stop and again and again["what"] == stop["what"] or not stop and same == answer:
                return at, stop or {"kind": "answer", "in": name, "what": "ensures refuses its answer", "place": None}, answer

    def lighter(name):
        """An input that stops this function in the same way and has less to read, step by step, and how it stops in a run of its own."""
        (at, how, _), f = broken[name], tried[name].f
        alike = lambda stop: is_bad(f, stop) and re.sub(r"\d+", "", stop["what"]) == re.sub(r"\d+", "", how["what"])   # `the len is 3`
        allowed = [(row, None, stop) for row, stop in tried[name].stops if not is_bad(f, stop)]
        others = [(row, None, None) for row in tried[name].worked() + tried[name].bad()]
        try:
            for _ in range(EDGES):
                rows = [row for row in lighter_inputs(f, at) if not limits[name].broken(row)]
                rows = further(f, said[name], others + allowed, rows) if allowed else rows
                ran = runner.feed(f, rows[:INPUTS], 4)
                if not (hit := next((row for row, _, stop in ran if alike(stop)), None)):
                    break
                at = hit
            alone = runner.feed(f, [at], 1) if at != broken[name][0] else []
        except couplet.CoupletError:
            return None
        return (at, alone[0][2]) if alone and alike(alone[0][2]) else None

    runner.spent.clear()
    entries = {name: not_run(name, row.error) for name, row in tried.items() if row.error}
    broken = {name: found for name, found in zip(tried, at_once(lightest, tried)) if found}
    names = [name for name, (_, how, _) in broken.items() if how["kind"] != "answer" and limits[name].whole]
    light = {name: found for name, found in zip(names, at_once(lighter, names)) if found}
    asked = [name for name in light if limited(judge.read[name])]
    yes, _ = judge.twice([judge.allowed(name, "light", light[name][0]) for name in asked], "light")
    for name, (at, how) in light.items():
        if name not in asked or (name, "light") in yes:
            broken[name] = at, how, None
            tried[name].stops.append((at, how))   # what `requires` has to rule out, too
    # Would another answer do? If not, the code isn't at fault. If so, AnTT's refusal often names one.
    wrong = {name: [at] + spread([row[0] for row in tried[name].refused], 5) for name, (at, how, _) in broken.items() if how["kind"] == "answer"}
    none, no = judge.twice([judge.impossible(name, k, at) for name, some in wrong.items() for k, at in enumerate(some)], "impossible")
    other = {name: couplet.results_to_try(tried[name].f, some[0], no[name, 0])[:4] for name, some in wrong.items() if (name, 0) in no}
    fine, _ = judge.twice([judge.accepted(name, k, wrong[name][0], answer) for name, some in other.items() for k, answer in enumerate(some)], "other")
    for name, some in wrong.items():
        if all((name, k) in none for k in range(len(some))):
            broken[name][1].update(kind="impossible", what="no answer meets ensures here")
        broken[name][1]["other"] = next((answer for k, answer in enumerate(other.get(name, [])) if (name, k) in fine), None)
    explain(crate_dir, door, runner.pieces, {name: (tried[name].f, *found) for name, found in broken.items()})
    found = suggest(judge, runner, broken, tried, said, limits)
    kept = confirmed(judge, found)
    for name, row in tried.items():
        if row.error:
            continue
        entries[name] = entry = {"function": name, "found": "nothing", "inputs": len(row.stops) + len(row.answers) + row.unread, "ensures": row.f.has_ensures}
        if name in broken:
            at, how, answer = broken[name]
            entry.update(found="hole", hole={"kind": how["kind"], "inputs": couplet.shown_at(row.f, at), "what": how["what"], "in": how["in"]})
            if how["place"]:
                entry["hole"]["place"] = f"src/{how['place'][0]}:{how['place'][1]}"
            for key, value in [("answer", answer), ("other", how.get("other"))]:
                if value is not None:
                    entry["hole"][key] = couplet.shown_answer(row.f, value)
            if couplet.late_params(row.f) and "answer" in entry["hole"]:
                entry["changes"] = [p for p, _ in couplet.late_params(row.f)]
            if name in kept:
                entry["requires"] = found[name][0]
                came = {(name, json.dumps(pair)) for some in runner.ran[name] for *pair, stop in some if row.f.has_ensures and not stop}
                if left := len(came - judge.settled):   # one of these could be wrong
                    entry["note"] = f"AnTT couldn't judge {left if left < len(came) else 'any'} of the {len(came)} answers behind this, so the requires may be wrong there"
            elif name in judge.late and how["kind"] != "answer" and how.get("name") not in MEMORY:   # those get no clause anyway
                entry["note"] = "AnTT ran out of time before it could check a requires for this"
        elif notes := list(row.notes()):
            entry["note"] = ". ".join([notes[0], *(note[0].upper() + note[1:] for note in notes[1:])])
    return entries


def explain(crate_dir, door, pieces, broken):
    """Rust's own words and line for each stop. In Rust's dialect these steps panic, and a panic says where it is."""
    wanted = {name: row for name, row in broken.items() if row[2]["kind"] == "panic" or row[2].get("name") in list(FAULTS)[:4]}
    if not wanted:
        return
    rust = Runner(crate_dir, door.folder / "rust", pieces, [f for f, *_ in wanted.values()], rust=True)
    for f in rust.functions:
        _, at, how, _ = wanted[f.name]
        try:
            stop = rust.feed(f, [at])[0][2]
        except couplet.CoupletError:
            continue
        if stop and stop["kind"] == "panic":
            how["what"], how["place"] = stop["what"].removeprefix("panics: " * (how["kind"] == "fault")), stop["place"]


# ---------------------------------------------------------------- the command

WORDS = {"hole": "PLOT HOLE", "nothing": "nothing found", "not run": "not run"}


def run_hunt(args):
    crate_dir = couplet.find_crate(args.crate)
    couplet.require_builder(crate_dir)
    if not knows_builder(crate_dir, b"self.recipe = ", b"def p(self, *parts):"):
        raise couplet.CoupletError(f"couplet: Hunt doesn't know this {couplet.cargo_rattle()}. If it's a script that starts another one, "
                                   "set COUPLET_CARGO_RATTLE to that.")
    print(couplet.visible(f"Hunting through {crate_dir.name}..."), file=sys.stderr)
    start = time.time()
    report = {**hunt_crate(crate_dir, args.fn), "checker": couplet.checker_of(crate_dir)}
    report["seconds"] = round(time.time() - start)
    found = [e["found"] for e in report.get("functions", [])]
    code = 2 if "error" in report or {*found} <= {"not run"} else int("hole" in found)
    if args.json:
        couplet.print_json([report], code)
        return code
    show(report, couplet.load_settings(False))
    couplet.name_checker([report])
    if "error" not in report:
        print("Finding nothing isn't a proof.")   # always the last word
    return code


def show(report, settings):
    color = sys.stdout.isatty() and not os.environ.get("NO_COLOR")
    name = report["crate"].rstrip("/").rsplit("/", 1)[-1]
    if "error" in report:
        print(couplet.visible(f"{name}: {report['error']}"))
        return
    rows = [e for word in WORDS for e in report["functions"] if e["found"] == word]
    ran = [e for e in rows if "inputs" in e]
    inputs = sum(e["inputs"] for e in ran)
    print(couplet.visible(f"Hunted through {name} in {report['seconds']} s: {inputs} input{'s' * (inputs != 1)} for {len(ran)} function{'s' * (len(ran) != 1)}"))
    width = max([len(couplet.visible(e["function"])) for e in rows], default=0)
    for e in rows:
        word = couplet.paint(WORDS[e["found"]].ljust(13), couplet.color_for({"hole": "impossible"}.get(e["found"], "unknown"), settings), color)
        print(f"  {couplet.visible(e['function']).ljust(width)}  {word}  {couplet.visible(details(e))}")
        if "requires" in e:
            print(f"  {' ' * width}  {' ' * 13}  requires {{ {couplet.visible(e['requires'])} }} rules that out")
        if e["found"] == "hole" and "note" in e:
            print(f"  {' ' * width}  {' ' * 13}  {e['note']}")
    if n := report.get("unread_public"):
        print(f"  {n} public function{'s' * (n != 1)} not read")
    elif not rows:
        print("  no public function here")
    if n := sum(not e["ensures"] for e in ran):
        print(f"{n} of the functions that ran ha{'s' if n == 1 else 've'} no ensures, so any answer is fine there. Hunt only sees whether a step fails.")


def details(e):
    if e["found"] == "hole":
        hole = e["hole"]
        what = hole["what"]
        if "answer" in hole:
            text = couplet.shown_inputs if "changes" in e else couplet.show_value
            what = f"{'after the call' if 'changes' in e else 'it returns'} {text(hole['answer'])}, and " + ("no answer meets ensures here" if hole["kind"] == "impossible" else "ensures refuses that")
        if "other" in hole:
            what += f". {text(hole['other'])} would pass"
        inside = f" in {hole['in']}" if hole["in"] not in (None, e["function"]) else ""
        return f"{couplet.shown_inputs(hole['inputs'])}: {what}{inside}" + (f" ({hole['place']})" if "place" in hole else "")
    if e["found"] == "nothing":
        return f"in {e['inputs']} input{'s' * (e['inputs'] != 1)}" + (f". {e['note'][0].upper()}{e['note'][1:]}" if "note" in e else "")
    return e["why"]
