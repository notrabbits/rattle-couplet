"""Tests for `couplet skim`, without Rattle. python3 -m unittest discover -s tests"""
import contextlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import couplet as c
import skim

# It works like cargo-rattle where Skim touches it: a class that checks the kit, and one that empties its folder and runs the steps.
TOOL = '''
import shutil, sys
from pathlib import Path

class Kit:
    def verify(self, say_to=None):
        print("checked the kit")

class Crate:
    def __init__(self, name, folder, root, kind, deps):
        self.name, self.kind = name, kind

class Prove:
    kit = type("", (), {"recipe": [{"mnemonic": kind, "label": label, "args": ["interface", "--crate-name", label]} for kind, label in
                                   [("RattleInterface", "std"), ("RattleInterface", "std.tests"), ("RattleTheorem", "std")]],
                        "p": lambda self, *parts: Path("kit", *parts)})()
    compiler = type("", (), {"exe": "rattle"})

    def run_step(self, argv, cwd, what, outputs):
        print(" ".join(argv))
        for made in outputs:
            Path(made).write_text(Path("source").read_text())

    def run(self):
        out = Path("target/prove")
        shutil.rmtree(out, ignore_errors=True)
        out.mkdir(parents=True)
        for crate in ("mine", "couplet_skim"):
            assert Crate(crate, ".", "src/main.rt", "bin", []).kind == "lib"
            made = lambda *ends: [out / f"{crate}.{end}" for end in ends]
            self.run_step(["interface", "--crate-name", crate], ".", "", made("rti", "rtc"))
            self.run_step(["theorem", "--crate-name", crate, "--tests"], ".", "", made("tests"))
            self.run_step(["contracts", "--crate-name", crate], ".", "", made("contracts"))
            self.run_step(["theorem", "--crate-name", crate], ".", "", made("theorem"))
            self.run_step(["typing", "--crate-name", crate], ".", "", made("typing"))
        print("contracts of", (out / "mine.contracts").read_text())

def main():
    assert sys.argv[1] == "prove"
    print(*sys.argv[2:], end="\\n" * bool(sys.argv[2:]))
    Kit().verify()
    Prove().run()
'''


class Skim(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.tool = self.root / "cargo-rattle"
        self.tool.write_text(TOOL)
        for change in (patch.object(c, "in_checkout", lambda path: False), patch.object(c, "cargo_rattle", lambda: str(self.tool)),
                       patch.object(c, "WORK", self.root / "work")):
            change.start()
            self.addCleanup(change.stop)

    def crate(self, source="pub fn f(x: u8) -> u8 ensures { result ≤ x } { x }\n", file="lib"):
        (self.root / "mine/src").mkdir(parents=True, exist_ok=True)
        (self.root / f"mine/src/{file}.rt").write_text(source)
        return self.root / "mine"

    def test_only_the_steps_that_the_questions_need(self):
        (self.root / "source").write_text("one")
        ask = lambda *when: subprocess.run([sys.executable, "-B", skim.__file__, self.tool, "couplet_skim", *when], cwd=self.root, capture_output=True, text=True, check=True).stdout.splitlines()
        contracts = ["interface --crate-name mine", "contracts --crate-name mine", "interface --crate-name couplet_skim", "contracts --crate-name couplet_skim"]
        question = "theorem --crate-name couplet_skim"
        self.assertEqual(ask("first"), [*contracts, question, "contracts of one"])
        # While the source stays the same, its contracts do too. They come back, although cargo-rattle has emptied its folder.
        self.assertEqual(ask("again"), [question, "contracts of one"])
        self.assertEqual(ask("again", "--compiler", "here"), ["--compiler here", question, "contracts of one"])
        (self.root / "source").write_text("two")
        self.assertEqual(ask("first"), [*contracts, question, "contracts of two"])

    def test_the_steps_that_hunt_needs(self):
        (self.root / "source").write_text("one")
        ask = lambda turn: subprocess.run([sys.executable, "-B", skim.__file__, self.tool, "couplet_skim", turn], cwd=self.root, capture_output=True, check=True)
        ask("first")
        kept = self.root / "target/kept/steps.json"
        self.assertFalse(kept.exists())   # only if it asks
        ask("note")
        self.assertEqual(json.loads(kept.read_text()), {
            "compiler": "rattle", "crates": [["interface", "--crate-name", "mine"], ["interface", "--crate-name", "couplet_skim"]],
            "library": {"steps": [["interface", "--crate-name", "std"]], "source": "kit/source", "built": "kit/prebuilt/library"}})

    def test_a_package_with_its_program_in_another_file(self):
        (self.root / "source").write_text("one")
        self.tool.unlink()
        self.tool.symlink_to(self.root / "package/cargo-rattle")   # as in ~/.local/bin
        (self.root / "package").mkdir()
        (self.root / "package/cargo-rattle").write_text("import sys\n")
        (self.root / "package/cargo_rattle.py").write_text(TOOL.replace("class Crate:", "    def still_whole(self): pass\n\nclass Crate:"))
        self.assertTrue(skim.knows_builder(self.crate()))
        said = subprocess.run([sys.executable, "-B", skim.__file__, self.tool, "couplet_skim", "first"], cwd=self.root, capture_output=True, text=True, check=True).stdout
        self.assertIn("theorem --crate-name couplet_skim\n", said)
        self.assertTrue(said.startswith("checked the kit\n"))   # it's quick there, and without it cargo-rattle takes its files for changed ones

    def test_the_empty_crate_next_door(self):
        crate = self.crate('#![targets("x86_64-linux")]\npub fn f(x: usize) -> usize { x }\n')
        copy = c.make_copy(crate)
        skim.NextDoor(crate).open(copy)
        self.assertEqual(json.loads((copy / "Rattle.json").read_text())["crates"],
                         {"mine": {"path": ".", "deps": ["std"]}, "couplet_skim": {"path": "next-door", "deps": ["std", "mine"]}})
        self.assertEqual((copy / "next-door/src/lib.rt").read_text(), '#![targets("x86_64-linux")]\n')   # its usize is as wide
        self.assertIn("pub mod Couplet", (copy / "next-door/proofs/Lib.antt").read_text())

    def test_the_empty_crate_never_takes_a_name_that_is_in_use(self):
        self.assertEqual([skim.free_name(text) for text in ('{"mine": {"deps": ["std"]}}', '"mine_couplet_skim"', "//near:couplet_skim", "couplet_skim couplet_skim1")],
                         ["couplet_skim", "couplet_skim", "couplet_skim1", "couplet_skim2"])
        crate, asked = self.crate(), []
        copy, door = c.make_copy(crate), skim.NextDoor(crate)
        (copy / "Rattle.json").write_text((copy / "Rattle.json").read_text().replace('"mine"', '"couplet_skim"'))
        (copy / "proofs/Couplet.antt").write_text("the questions")
        with patch.object(c, "run_group", lambda command, timeout, cwd, env: asked.append(command[4:])):
            door.ask(copy, 60)
        self.assertEqual((list(json.loads((copy / "Rattle.json").read_text())["crates"]), asked), (["couplet_skim", "couplet_skim1"], [["couplet_skim1", "first"]]))

    def test_when_the_contracts_are_the_same_as_before(self):
        crate, asked = self.crate(), []
        copy, door = c.make_copy(crate), skim.NextDoor(crate)
        (copy / "proofs/Couplet.antt").write_text("the questions")
        def run(command, timeout, cwd, env):
            asked.append(command[5])
            self.assertEqual((command[:5], timeout, cwd), ([sys.executable, "-B", skim.__file__, str(self.tool), "couplet_skim"], 60, copy))
            self.assertEqual(env["CARGO_RATTLE_HOME"], str(self.root / "work/cargo-rattle"))
        with patch.object(c, "run_group", run):
            door.ask(copy, 60)
            door.ask(copy, 60)
            (copy / "src/lib.rt").write_text("changed")
            door.ask(copy, 60)
        self.assertEqual(asked, ["first", "again", "first"])
        (self.root / "prove").mkdir()   # the compiler's own folder, next to cargo-rattle: Skim asks the same compiler as a check
        with patch.object(c, "run_group", lambda command, *_, **__: asked.append(command[5:])):
            door.ask(copy, 60)
        self.assertEqual(asked[-1], ["again", "--compiler", str(self.root)])
        self.assertEqual((copy / "next-door/proofs/Couplet.antt").read_text(), "the questions")

    def test_in_a_checkout_bazel_builds_the_crate_next_door(self):
        crate, calls = self.crate(), []
        copy = self.root / "work/mine"
        (crate / "BUILD.bazel").write_text(f'load("{c.RULES["rattle_library"]}", "rattle_library")\nrattle_library(name = "mine")\n')
        with patch.object(c, "in_checkout", lambda path: True), patch.object(c, "ROOT", self.root), \
                patch.object(c, "run_group", lambda command, timeout, cwd: calls.append((command, cwd))):
            door = skim.NextDoor(crate)
            (copy / "proofs").mkdir(parents=True)
            (copy / "proofs/Couplet.antt").write_text("the questions")
            door.ask(copy, 60)
            wants = lambda: re.search(r'name = "couplet_skim", deps = (.*)\)', (self.root / "work/mine__skim/BUILD.bazel").read_text())[1]
            self.assertEqual(wants(), '["//work/mine:mine"]')
            (self.crate("fn main() {}\n", "main") / "BUILD.bazel").write_text(f'load("{c.RULES["rattle_binary"]}", "rattle_binary")\nrattle_binary(name = "mine")\n')
            (crate / "src/lib.rt").unlink()
            door.open(copy)
            self.assertEqual(wants(), '["//work/mine:mine.tests"]')   # no crate can need a program
            # What the crate needs, the empty one needs too. A label of the crate's own folder has to keep its meaning.
            (copy / "BUILD.bazel").write_text((crate / "BUILD.bazel").read_text().replace('"mine")', '"mine", deps = ["//library/std", "//near:low"], logic = ":more")'))
            door.open(copy)
            self.assertEqual(wants(), """['//library/std', '//near:low'] + ["//work/mine:mine.tests"], logic = '//work/mine:more'""")
            self.assertEqual(door.given, {"deps": "['//library/std', '//near:low']"})
        self.assertEqual(calls, [(["bazel", "build", "--check_visibility=false", "//work/mine__skim:questions"], self.root)])

    def test_a_guess_never_reads_like_a_verdict(self):
        self.assertIn("the crate doesn't build; see why with: ", Path(c.__file__).read_text())   # guess() looks for these words
        pair = {"inputs": {"x": 3}, "r": 0, "s": 1}
        for entry, said, why in (({"verdict": "loose", "counterexample": pair}, "likely loose", "x=3 → both 0 and 1 pass"),
                                 ({"verdict": "tight", "strategy": "omega"}, "likely tight", "AnTT sees at most one result that passes"),
                                 ({"verdict": "impossible", "why": "no result meets ensures at this input", "example": {"x": 7}}, "likely impossible", "x=7 → no result meets ensures at this input"),
                                 ({"verdict": "impossible", "why": "requires is contradictory: no input is allowed"}, "likely impossible", "requires is contradictory: no input is allowed"),
                                 ({"verdict": "unknown", "reason": "undecided", "why": "omega gave up"}, "can't tell", "omega gave up"),
                                 ({"verdict": "unknown", "reason": "build", "why": "the crate doesn't build; see why with: cargo-rattle prove"}, "can't tell",
                                  "the crate's contracts don't build; see why with: cargo-rattle prove"),
                                 ({"verdict": "unknown", "reason": "timeout", "why": "over the 10 minute limit for one crate"}, "can't tell", "over Skim's 3 minutes for one crate")):
            with self.subTest(said=said, why=why):
                got = skim.guess({"function": "f", **entry})
                self.assertEqual((got["function"], got["guess"], got["why"]), ("f", said, why))
                self.assertNotIn("verdict", got)
        self.assertEqual(skim.guess({"function": "f", "verdict": "loose", "counterexample": pair})["pair"], pair)
        after = {"function": "f", "verdict": "loose", "changes": ["x"], "counterexample": {"inputs": {"x": 0}, "r": {"x": 1}, "s": {"x": 0}}}
        self.assertEqual((skim.guess(after)["why"], skim.guess(after)["changes"]), ("x=0 → after the call both x=1 and x=0 pass", ["x"]))
        self.assertEqual(skim.guess({"function": "f", "verdict": "tight", "changes": ["x"]})["changes"], ["x"])
        # A program reads a value as in the report of `check`.
        at = skim.guess({"function": "f", "verdict": "impossible", "why": "no result meets ensures at this input", "example": {"x": ["None"], "y": {"0": 7, "1": ["Some", 3]}}})
        self.assertEqual(json.loads(c.as_json(at))["at"], {"x": {"None": []}, "y": [7, {"Some": [3]}]})

    def test_a_cargo_rattle_that_it_cannot_stand_in_front_of(self):
        crate = self.crate()
        self.assertTrue(skim.knows_builder(crate))
        self.tool.write_text("#!/bin/sh\nexec python3 /opt/rattle/cargo-rattle \"$@\"\n")
        with self.assertRaisesRegex(c.CoupletError, r"Skim doesn't know this .*set COUPLET_CARGO_RATTLE to that"):   # once, however many crates there are
            self.run_skim("likely tight", crates=[str(crate) + "/nosuch", str(crate), str(crate)])

    def test_couplet_stops_before_its_verdicts(self):
        # AnTT refuses every lemma but the one that says "at most one result passes". A full check would go on from there.
        crate, rounds = self.crate(), []
        def ask(door, copy, timeout):
            text = (copy / "proofs/Couplet.antt").read_text()
            rounds.append(timeout)
            refused = "couplet-probe" if len(rounds) == 1 else ("couplet-impossible", "couplet-unique-grind")
            lines = [i for i, line in enumerate(text.splitlines(), 1) if line.startswith(refused)]
            why = "computed as far as they go, the two types are `⊥` (expected) and `Unit` (found)" if len(rounds) == 1 else "`omega`: the goal does not follow"
            said = "".join(f"error: {why}\n --> next-door/proofs/Couplet.antt:{i}:1\n" for i in lines) + f"found {len(lines)} errors"
            return subprocess.CompletedProcess([], 1, "", said)
        with patch.object(skim.NextDoor, "ask", ask), patch.object(c, "build_witness", side_effect=AssertionError("no body is needed")), \
                patch.object(c, "for_report") as shown:
            report = skim.skim_crate(crate)
        self.assertEqual([call.args[0].name for call in shown.call_args_list], ["f"])   # so it shows a value as check does
        self.assertEqual([(e["function"], e["guess"]) for e in report["functions"]], [("f", "likely tight")])
        self.assertEqual(len(rounds), 2)
        self.assertLessEqual(max(rounds), skim.LIMIT)
        self.assertNotIn("final_build", report)
        self.assertEqual((c.SKIM, c.CRATE_LIMIT), (None, 600))   # so the next check is a full one again

    def test_a_full_check_follows_even_after_a_crash(self):
        with patch.object(c, "check_crate", side_effect=OSError("disk full")), self.assertRaises(OSError):
            skim.skim_crate(self.crate())
        self.assertEqual((c.SKIM, c.CRATE_LIMIT), (None, 600))

    def test_a_crate_that_it_cannot_read_does_not_end_the_run(self):
        crate = str(self.crate())
        args = c.argparse.Namespace(command="skim", crates=[crate, crate + "/nosuch", crate], prove=False, json=False)
        good = {"crate": "mine", "functions": [{"function": "f", "guess": "likely tight", "why": ""}]}
        self.assertEqual(crate, str(self.root / "mine"))
        with patch.object(skim, "skim_crate", side_effect=[IsADirectoryError(21, "Is a directory", "src/other.rt"), good]), patch.object(c, "checker_of", lambda _: c.CHECKOUT), \
                contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()):
            code = skim.run_skim(c.argparse.Namespace(command="skim", crates=[crate, crate + "/"], prove=False, json=False))
        self.assertEqual(code, 2)
        self.assertIn("mine: [Errno 21] Is a directory: 'src/other.rt'\n", out.getvalue())
        self.assertTrue(out.getvalue().endswith(f"couplet check {crate}/\n"))
        with patch.object(skim, "skim_crate", side_effect=[c.CoupletError("couplet: Couplet can't tell what mine needs."), good]), \
                patch.object(c, "checker_of", lambda _: c.CHECKOUT), \
                contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()):
            code = skim.run_skim(args)
        self.assertEqual(code, 2)
        self.assertIn("mine: Couplet can't tell what mine needs.\n", out.getvalue())
        self.assertIn(f"nosuch: there is no folder {crate}/nosuch.", out.getvalue())
        self.assertIn("likely tight", out.getvalue())
        self.assertTrue(out.getvalue().endswith(f"couplet check {crate}\n"))   # only the one that it could read
        # A slash at the end doesn't hide the name, and a command that it suggests can be pasted, spaces and all.
        spaced = crate.replace("mine", "my crates") + "/"
        shutil.copytree(crate, spaced)
        args = c.argparse.Namespace(command="skim", crates=[crate + "/nosuch/", spaced], prove=False, json=False)
        with patch.object(skim, "skim_crate", return_value=good), patch.object(c, "checker_of", lambda _: c.CHECKOUT), \
                contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()):
            skim.run_skim(args)
        self.assertIn("\nnosuch: there is no folder", "\n" + out.getvalue())
        self.assertTrue(out.getvalue().endswith(f"couplet check '{spaced}'\n"))
        unread = {"crate": "mine", "functions": [], "error": "couldn't read the source"}   # nor does it suggest a check of what it couldn't read
        with patch.object(skim, "skim_crate", side_effect=[unread, good]), patch.object(c, "checker_of", lambda _: c.CHECKOUT), \
                contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(skim.run_skim(args.__class__(command="skim", crates=[crate, spaced], prove=False, json=False)), 2)
        self.assertTrue(out.getvalue().endswith(f"To settle it: couplet check '{spaced}'\n"))
        # With --prove, a check that finds nothing wrong doesn't hide that a crate couldn't be read.
        loose = {"crate": "mine", "functions": [{"function": "f", "guess": "likely loose", "why": ""}]}
        for skimmed, checked, code in ((crate, 0, 0), (crate, 1, 1), (crate + "/nosuch", 0, 2), (crate + "/nosuch", 1, 2)):
            args = c.argparse.Namespace(command="skim", crates=[skimmed, crate], prove=True, json=False)
            with self.subTest(skimmed=skimmed, checked=checked), patch.object(skim, "skim_crate", return_value=loose), patch.object(c, "run_check", return_value=checked), \
                    patch.object(c, "checker_of", lambda _: c.CHECKOUT), contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(skim.run_skim(args), code)
                self.assertIn("Likely isn't a verdict.", out.getvalue())

    def run_skim(self, *guesses, **more):
        """What `couplet skim` prints and its exit code, for one crate with these guesses."""
        crate = self.crate()
        args = c.argparse.Namespace(**{"command": "skim", "crates": [str(crate)], "prove": False, "json": False, **more})
        report = {"crate": "mine", "functions": [{"function": f"f{n}", "guess": g, "why": "x=0 → both 0 and 1 pass"} for n, g in enumerate(guesses)]}
        with patch.object(skim, "skim_crate", lambda *_: report), patch.object(c, "checker_of", lambda _: c.CHECKOUT), patch.object(c, "run_check", return_value=1) as check, \
                contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()), patch.dict(os.environ, {"NO_COLOR": "1"}):
            code = skim.run_skim(args)
        return out.getvalue(), code, [call.args[0].crates for call in check.call_args_list], str(crate)

    def test_the_table(self):
        text, code, checks, crate = self.run_skim("likely tight", "likely loose")
        self.assertEqual(text.splitlines(), ["Skimmed mine in 0 s", "  f1  likely loose       x=0 → both 0 and 1 pass", "  f0  likely tight       x=0 → both 0 and 1 pass",
                                             "", f"Likely isn't a verdict. To settle it: couplet check {crate}"])
        self.assertEqual((code, checks), (0, []))   # a guess never fails a build
        for word in ("COUPLET", "ONE-LINER", "DRAFT"):
            self.assertNotIn(word, text)

    def test_prove_checks_what_looks_wrong(self):
        self.assertEqual(self.run_skim("likely tight", "can't tell", prove=True)[1:3], (0, []))
        _, code, checks, crate = self.run_skim("likely tight", "likely impossible", prove=True)
        self.assertEqual((code, checks), (1, [[crate]]))
        with self.assertRaisesRegex(c.CoupletError, "couplet check --json"):
            self.run_skim("likely loose", prove=True, json=True)

    def test_json(self):
        text, code, _, _ = self.run_skim("likely loose", json=True)
        data = json.loads(text)
        self.assertEqual((data["exit_code"], code, data["crates"][0]["functions"][0]["guess"]), (0, 0, "likely loose"))
        self.assertNotIn('"verdict"', text)


if __name__ == "__main__":
    unittest.main()
