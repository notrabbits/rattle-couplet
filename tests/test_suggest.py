"""Tests for suggest.py: reading a body, making ideas, and keeping strange text out of a lemma. None of them needs Rattle."""
import contextlib
import io
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import couplet as c
import suggest

PAIR = "pub struct Pair { pub lo: u8, pub hi: u8 }\n"


def read(signature, body, contract="result ≤ 9", before=""):
    source = f"{before}pub fn {signature} ensures {{ {contract} }} {{ {body} }}\n"
    f = c.read_functions(source, True)[-1]
    return f, source


def idea(signature, body, before=""):
    """The clause from this body, or None."""
    f, source = read(signature, body, before=before)
    assert not f.skip, f.skip
    found = [i for i in suggest.ideas_for(f, "", source)]
    assert all(i["from"] == "body" for i in found)
    return found[0]["ensures"] if found else None


class Bodies(unittest.TestCase):
    def test_plain_expressions(self):
        for signature, body, clause in [
                ("f(x: u8) -> u8", "x", "result ≡ x"),
                ("f(x: u8) -> u8", "(x + 1_0u8) * 2 - x / 3 % 4", "result ≡ ((x + 10) * 2) - ((x / 3) % 4)"),
                ("f(x: u8, y: u8) -> u8", "if x < y { y } else { x }", "(x < y → result ≡ y) × (y ≤ x → result ≡ x)"),
                ("f(x: u8, y: u8) -> u8", "if x >= y { y } else { x }", "(y ≤ x → result ≡ y) × (x < y → result ≡ x)"),
                ("f(x: u8) -> bool", "x != 3", "(x ≢ 3 → result ≡ true) × (x ≡ 3 → result ≡ false)"),
                ("f(x: u8, up: bool) -> u8", "if up { x } else { 0 }", "(up ≡ true → result ≡ x) × (up ≡ false → result ≡ 0)"),
                ("f(x: u8) -> u8", "1 + if x == 0 { 2 } else { x } // a comment", "(x ≡ 0 → result ≡ 1 + 2) × (x ≢ 0 → result ≡ 1 + x)"),
                ("f(x: u8) -> u8", "if if x < 2 { true } else { false } { 1 } else { 0 }", "(x < 2 → result ≡ 1) × (2 ≤ x → result ≡ 0)"),
                ("f(x: u8, b: bool) -> (u8, bool)", "(x, b)", "(result.0 ≡ x) × (result.1 ≡ b)"),
                ("f(x: i32) -> i32", "if x < 0 { 0 - x } else { x }", "(x <ℤ pos 0 → result ≡ (pos 0) -ℤ x) × (pos 0 ≤ℤ x → result ≡ x)")]:
            with self.subTest(body=body):
                self.assertEqual(idea(signature, body.replace("// a comment", "/* a comment */")), clause)

    def test_structs(self):
        for body, clause in [("Pair { hi: x, lo: y }", "(result.lo ≡ y) × (result.hi ≡ x)"),
                             ("if x < y { Pair { lo: x, hi: y } } else { p }",
                              "(x < y → result.lo ≡ x) × (x < y → result.hi ≡ y) × (y ≤ x → result.lo ≡ p.lo) × (y ≤ x → result.hi ≡ p.hi)")]:
            with self.subTest(body=body):
                self.assertEqual(idea("f(x: u8, y: u8, p: Pair) -> Pair", body, PAIR), clause)
        self.assertEqual(idea("f(lo: u8, hi: u8) -> Pair", "Pair { lo, hi }", PAIR), "(result.lo ≡ lo) × (result.hi ≡ hi)")
        for body in ("Pair { lo: x }", "Pair { lo: x, lo: x, hi: y }", "Pair { lo: x, hi: y, mid: x }", "Other { lo: x, hi: y }", "Pair { lo: x, ..p }"):
            with self.subTest(body=body):
                self.assertIsNone(idea("f(x: u8, y: u8, p: Pair) -> Pair", body, PAIR))

    def test_anything_else_is_no_idea(self):
        for body in ("let y = x; y", "g(x)", "x.max(3)", "x as u8", "unsafe { x }", "return x", "return x;", "{ x }", "LIMIT", "x & 1", "x << 1", "x && x", "!x", "-x",
                     "0xff", "1.5", "if x < 3 { 1 }", "if x < 3 { 1 } else { }", "x + true", "true", "loop { }", "while x < 3 { } x", "match x { _ => 1 }", "x; x", "",
                     "(x", "x)", "x < 3 < 4", "x +", "\"a\"", "'a'", "x[0]", "x.y", "Self::N", "m!(x)", "(x,)", "9 +" * 200 + "9", "(" * 150 + "x" + ")" * 150 + "?",
                     " + ".join(["if x < 3 { 1 } else { 2 }"] * 5)):
            with self.subTest(body=body[:40]):
                try:
                    found = idea("f(x: u8) -> u8", body)
                except (ValueError, IndexError):   # Couplet can't even find where this function ends
                    continue
                self.assertIsNone(found)

    def test_a_signed_number_that_divides_is_no_idea(self):   # Rust rounds toward zero, and Rattle has to be asked for that sign
        self.assertIsNone(idea("f(x: i32) -> i32", "x / 2"))

    def test_what_a_clause_asks_for(self):
        f, source = read("f(x: u8, y: u8, p: Pair) -> Pair", "if x < y { Pair { lo: x - 1, hi: y } } else { p }", before=PAIR)
        lines = suggest.ideas_for(f, "", source)[0]["lines"]
        at = lambda x, y: suggest.answer_of(lines, "Pair", {"x": x, "y": y, "p": {"lo": 7, "hi": 8}})
        self.assertEqual((at(3, 9), at(9, 3), at(0, 1)), ({"lo": 2, "hi": 9}, {"lo": 7, "hi": 8}, None))   # no u8 is below 0
        f, source = read("f(x: i8) -> i8", "0 - x")
        self.assertEqual(suggest.answer_of(suggest.ideas_for(f, "", source)[0]["lines"], "i8", {"x": ["pos", 5]}), ["negsuc", 4])


    def test_the_whole_answer_way_by_way(self):   # for the proof that a clause leaves an answer everywhere
        f, source = read("f(x: u8, p: Pair) -> Pair", "if x < 3 { Pair { lo: x + 1, hi: 0 } } else { p }", before=PAIR)
        lines = suggest.ideas_for(f, "", source)[0]["lines"]
        self.assertEqual([(when, answer) for when, answer, _ in suggest.answers_of(f, lines)], [
            (["in_x < 3"], "record { lo = in_x + 1; hi = 0 }"), (["in_x < 3", "3 ≤ in_x"], "record { lo = in_x + 1; hi = in_p.hi }"),
            (["3 ≤ in_x", "in_x < 3"], "record { lo = in_p.lo; hi = 0 }"), (["3 ≤ in_x"], "record { lo = in_p.lo; hi = in_p.hi }")])
        with self.assertRaises(suggest.NoIdea):
            suggest.answers_of(f, [line for line in lines if line[1] == ".lo"])   # nothing about hi

    def test_a_usize_is_asked_about_at_both_sizes(self):
        f, source = read("f(x: usize) -> usize", "x")
        lemmas = "\n".join(suggest.exists_lemmas(f, suggest.ideas_for(f, "", source)[0]["lines"], "", "", "0"))
        self.assertIn(str(2 ** 32), lemmas)
        self.assertIn(str(2 ** 64), lemmas)


class Strangers(unittest.TestCase):
    """A crate can come from someone you don't know. Nothing in it may add a line to a lemma, or to the copy."""

    def test_a_body_gives_only_names_and_numbers(self):
        for body in ("x -- trust me", "x {- hm -}", "x }\nmod Evil where {", "x × ⊤", "x → x", "λ", "result ≡ x", "unproved", "x\n\nproved = false"):
            with self.subTest(body=body):
                try:
                    self.assertIn(idea("f(x: u8) -> u8", body), (None, "result ≡ x"))
                except (ValueError, IndexError):
                    continue

    def test_a_banned_word_as_a_name(self):
        for name in ("trusted", "sorry", "believe_me", "axiom", "admitted"):
            with self.subTest(name=name):
                self.assertIsNone(idea(f"f({name}: u8) -> u8", name))

    def test_the_last_gate(self):
        for clause in ("result ≡ x\nunproved", "result ≡ x -- y", "result ≡ {x}", "result ≡ ?", "result ≡ (x", "result ≡ x)", "result ≡ x; y", "sorry ≡ x", "result ≡ \"x\"", ""):
            with self.subTest(clause=clause):
                self.assertIsNotNone(suggest.clause_error(clause))
        self.assertIsNone(suggest.clause_error("(x % 2 ≡ 0 → result ≡ x / 2)"))

    def test_strange_text_in_the_contract(self):
        f, source = read("f(x: u8) -> u8", "g(x)")
        for ens in ("Lift {0, 𝓁} (res_r ≤ evil in_x)", "Lift {0, 𝓁} (res_r ≤ in_x -- y)", "Lift {0, 𝓁} (res_r ≤ (in_x", "Lift {0, 𝓁} (res_r ≤ trust)", "?", "… ≤ res_r"):
            with self.subTest(ens=ens):
                self.assertEqual(suggest.ideas_for(f, ens, source), [])


class Ideas(unittest.TestCase):
    def clauses(self, signature, ens, body="g(x)", before=""):
        f, source = read(signature, body, before=before)
        return [(i["ensures"], i["from"]) for i in suggest.ideas_for(f, ens, source)]

    def test_the_contract_goes_first(self):
        self.assertEqual(self.clauses("f(x: u8, y: u8) -> u8", "Lift {0, 𝓁} ((in_x ≤ res_r) × (in_y ≤ res_r))", "if x < y { y } else { x }"),
                         [("result ≡ x", "contract"), ("result ≡ y", "contract"), ("(x < y → result ≡ y) × (y ≤ x → result ≡ x)", "body")])

    def test_parts_of_a_struct(self):
        self.assertEqual(self.clauses("f(x: u8) -> Pair", "Lift {0, 𝓁} ((res_r.lo ≤ in_x) × (res_r.hi * 2 ≤ in_x))", before=PAIR),
                         [("(result.lo ≡ x) × (result.hi ≡ x / 2)", "contract")])

    def test_at_most_eight_and_the_body_gets_its_turn(self):
        ens = "Lift {0, 𝓁} (" + " × ".join(f"(res_r ≤ {n})" for n in range(20, 40)) + ")"
        found = self.clauses("f(x: u8) -> u8", ens, "x")
        self.assertEqual((len(found), found[-1]), (8, ("result ≡ x", "body")))

    def test_the_same_idea_comes_once(self):
        self.assertEqual(self.clauses("f(x: u8) -> u8", "Lift {0, 𝓁} (res_r ≤ in_x)", "x"), [("result ≡ x", "contract")])


class Covered(unittest.TestCase):
    def test_what_it_takes(self):
        for signature in ("f(x: u8) -> u8", "f(x: i64) -> (i64, bool)", "f(s: &[u8]) -> usize", "f(x: u8) -> Pair"):
            with self.subTest(signature=signature):
                self.assertIsNone(c.cant_suggest(read(signature, "g(x)", before=PAIR)[0]))
        for signature in ("f(x: &u8) -> u8", "f(x: &mut u8) -> u8", "f(x: u8) -> Option<u8>", "f(x: u8) -> Vec<u8>", "f(x: u8) -> char", "f(x: u8) -> (u8, Option<u8>)",
                          "f(_: u8) -> u8", "f(result: u8) -> u8", "f(min: u8) -> u8"):
            with self.subTest(signature=signature):
                self.assertTrue(c.cant_suggest(read(signature, "g(x)", before=PAIR)[0]))

    def test_examples(self):
        f, _ = read("f(x: u8, p: Pair) -> u8", "x", before=PAIR)
        job = suggest.Suggest(["x=3 p={lo: 1, hi: 2} result=9", "result=1 x=0 p={lo: 0, hi: 0}"])
        job.prepare(f)
        self.assertEqual(job.examples, [{"inputs": {"x": 3, "p": {"lo": 1, "hi": 2}}, "result": 9}, {"inputs": {"x": 0, "p": {"lo": 0, "hi": 0}}, "result": 1}])
        for text in ("", "x=3 result=9", "x=3 p={lo: 1, hi: 2}", "x=300 p={lo: 1, hi: 2} result=9", "x=3 x=3 p={lo: 1, hi: 2} result=9", "hello x=3 p={lo: 1, hi: 2} result=9",
                     "x=3 p={lo: 1, hi: 2} result=9 -- y"):
            with self.subTest(text=text), self.assertRaises(c.CoupletError):
                suggest.Suggest([text]).prepare(f)


class Runs(unittest.TestCase):
    """The order of things, with a made-up AnTT. Nothing may be shown unless every proof holds."""

    def go(self, refuse=lambda key: False, build=(True, ""), examples=(), broken=None, verdict="loose", body="if x < y { y } else { x }"):
        with tempfile.TemporaryDirectory() as folder:
            crate = Path(folder) / "crate"
            (crate / "src").mkdir(parents=True)
            f, source = read("f(x: u8, y: u8) -> u8", body)
            f.file = "lib.rt"
            (crate / "src/lib.rt").write_text(source)
            self.built = []

            def fake_copy(crate_dir, tag=""):
                copy = Path(folder) / f"copy{tag}"
                shutil.copytree(crate_dir, copy)
                (copy / "proofs").mkdir()
                return copy

            def fake_build(copy, target, timeout):
                self.built.append(((copy / "src/lib.rt").read_text(), (copy / "proofs/Couplet.antt").read_text()))
                return *build, 0

            def run_all(lemmas, label):
                return {key: [] for _, _, key in lemmas.ranges if refuse(key)}, broken

            job = suggest.Suggest(list(examples))
            entry = {"verdict": verdict, "counterexample": {"inputs": {"x": 0, "y": 0}, "r": 1, "s": 0}, "strategy": "x", "reason": "r", "why": "w"}
            with patch.object(c, "make_copy", fake_copy), patch.object(c, "build", fake_build), patch.object(c, "WORK", Path(folder)), \
                    patch.object(c, "work_name", lambda _: "crate"):
                job.prepare(f)
                found = job.run(crate, "crate", f, entry, "Unit", "Lift {0, 𝓁} (in_x ≤ res_r)", lambda: c.Lemmas("crate", [f]), run_all, lambda text: None)
            self.assertEqual((crate / "src/lib.rt").read_text(), source)
            self.assertFalse((Path(folder) / "copy__suggest").exists())
            return found

    def test_all_proved(self):
        found = self.go()
        self.assertEqual(found["ensures"], "result ≡ x")   # the first idea, if this AnTT and this Rattle believe everything
        source, lemmas = self.built[0]
        self.assertIn("ensures { result ≤ 9 }\n    ensures { result ≡ x }\n{", source)
        self.assertIn("couplet-suggested-f", lemmas)
        self.assertNotIn("couplet-idea", lemmas)   # those lemmas are about the contract in the copy, clause included

    def test_every_proof_counts(self):
        for kind in ("idea", "live"):
            with self.subTest(kind=kind):
                self.assertIsNone(self.go(lambda key: key[0] == kind)["ensures"])
                self.assertEqual(self.built, [])
        self.assertIsNone(self.go(lambda key: key[0] in ("one", "one-omega"))["ensures"])
        self.assertEqual(self.built, [])

    def test_a_body_that_isnt_proved(self):
        found = self.go(build=(False, "error: `f` has goals that its tactic doesn't prove\n --> src/lib.rt:1:1\n"))
        self.assertIsNone(found["ensures"])
        self.assertIn("the function's code isn't proved to give it", found["why"])
        self.assertEqual(len(self.built), 2)
        for output in ("error: expected `{`", "TIMEOUT after 3 s\n", ""):
            with self.subTest(output=output):
                found = self.go(build=(False, output))
                self.assertIsNone(found["ensures"])
                self.assertNotIn("only one answer is left", found["why"])

    def test_builds_that_broke(self):
        for broken in ("timeout", "build"):
            self.assertIsNone(self.go(broken=broken)["ensures"])

    def test_examples_only_rule_out(self):
        example = ["x=3 y=9 result=9"]
        found = self.go(lambda key: key[:3] == ("fits", "f", 0), examples=example)
        self.assertEqual((found["from"], found["proved"]["examples"]), ("body", 1))
        self.assertIn("the example x=3 y=9 result=9 doesn't fit it", found["tried"][0]["found"])
        found = self.go(lambda key: key[0] == "example", examples=example)
        self.assertIsNone(found["ensures"])
        self.assertIn("didn't confirm that the contract as it is allows the example", found["why"])

    def test_only_a_confirmed_loose_contract(self):
        for verdict in ("tight", "unknown", "impossible"):
            self.assertIsNone(self.go(verdict=verdict)["ensures"])
            self.assertEqual(self.built, [])


class Command(unittest.TestCase):
    def test_a_suggestion_never_comes_without_its_note(self):
        report = lambda found: {"crate": "a/b", "functions": [{"function": "f", "verdict": "loose", "counterexample": {"inputs": {"x": 0}, "r": 1, "s": 0}}], "suggestion": found}
        good = {"ensures": "result ≡ x", "from": "body", "written": ["pub fn f()"], "tried": [],
                "proved": {"one_answer": "AnTT", "still_passes": {"inputs": {"x": 0}, "result": 0}, "body": "Rattle", "examples": 0}}
        none = {"ensures": None, "why": "No idea.", "written": [], "tried": [{"ensures": "result ≡ y", "from": "contract", "found": "no"}]}
        args = SimpleNamespace(crate="x", fn="f", example=None, private=False, json=False)
        for found, code in ((good, 0), (none, 2)):
            out = io.StringIO()
            with patch.object(c, "find_crate", lambda _: Path("x")), patch.object(c, "require_builder"), patch.object(c, "checker_of", lambda _: c.CHECKOUT), \
                    patch.object(c, "check_crate", lambda *_, **__: report(dict(found))), contextlib.redirect_stdout(out):
                self.assertEqual(suggest.run_suggest(args), code)
            self.assertEqual(suggest.SAYS in out.getvalue(), code == 0)
            self.assertEqual("ensures { result ≡ x }" in out.getvalue(), code == 0)

    def test_an_installed_copy_points_at_nothing_it_lacks(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "OWN_FOLDER", Path(folder)), self.assertRaises(c.CoupletError) as caught:
            c.find_crate("nosuch")
        self.assertNotIn("examples/", str(caught.exception))
        with patch.object(c, "OWN_FOLDER", c.HERE), self.assertRaises(c.CoupletError) as caught:
            c.find_crate("nosuch")
        self.assertIn("examples/bigger_weak", str(caught.exception))


if __name__ == "__main__":
    unittest.main()
