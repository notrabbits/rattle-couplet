"""Feed build failures to the real verdict logic without crashing Bazel."""
import argparse
import contextlib
import hashlib
import importlib.util
import io
import itertools
import json
import os
import re
import runpy
import shutil
import subprocess
import tarfile
import tempfile
import time
import unittest
from datetime import date
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import couplet as c
import get_rattle

IN_CHECKOUT, CARGO_RATTLE = c.in_checkout, c.cargo_rattle
c.in_checkout = lambda path: True   # most tests are about crates in a Rattle checkout, and a temporary folder isn't in one


def errors(text, prefix, total=None):
    lines = [i for i, line in enumerate(text.splitlines(), 1) if line.startswith(prefix)]
    assert lines
    blocks = "".join(f"error: refused\n --> Couplet.antt:{i}:1\n" for i in lines)
    return blocks + f"found {total or len(lines)} errors"


def build_file(rule, name):
    return f'load("{c.RULES[rule]}", "{rule}")\n{rule}(name = "{name}")\n'


class Rounds(unittest.TestCase):
    no_pair = staticmethod(lambda text: errors(text, "pub couplet-confirm"))   # AnTT refuses every pair

    def check(self, *rounds, requires="Unit"):
        self.builds = []

        def build(copy, target, timeout):
            text = (copy / "proofs/Couplet.antt").read_text()
            if re.search(r"\npub couplet-(?:part|answer-nearby|answer-edge)", text):   # the search beside an answer finds nothing here. Beside tests it
                return False, errors(text, "pub couplet-"), 0
            self.builds.append(text)
            if len(self.builds) == 1:
                output = errors(text, "couplet-probe")
                refusal = f"computed as far as they go, the two types are `⊥` (expected) and `{requires}` (found)"
                return False, output.replace("refused", refusal), 0
            response = rounds[len(self.builds) - 2]
            if callable(response):
                response = response(text)
            return response is None, response or "", 0

        with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder)):
            with patch.object(c, "build", build):
                report = c.check_crate(c.HERE / "cases/bigger_fixed", witness=False, log=lambda _: None)
        return report["functions"][0]

    def test_draft(self):
        refused = lambda text: errors(text, ("couplet-unique", "couplet-impossible"))
        missing_count = lambda text: refused(text).split("found")[0]
        for output, reason in [("crash", "build"), (missing_count, "build"), ("TIMEOUT", "timeout"),
                               (refused, "undecided")]:
            with self.subTest(output=output):
                entry = self.check(output, self.no_pair, None)
                self.assertEqual(entry["verdict"], "unknown")
                self.assertEqual(entry["reason"], reason)
                self.assertIn(reason, c.detail_of(entry))

    def test_truncated_errors_retry_earlier_lemmas(self):
        last = lambda text: errors(text, ("couplet-unique", "couplet-impossible"), total=99)
        first = lambda text: errors(text, "couplet-vacuous")
        entry = self.check(last, first, self.no_pair, None, requires="P")
        self.assertIn("couplet-vacuous", self.builds[2])
        self.assertNotIn("couplet-unique", self.builds[2])
        self.assertEqual(entry["reason"], "undecided")

    def test_a_lemma_that_antt_cannot_read_hides_the_others(self):
        # AnTT stops there, with that one error. That it says nothing about the others proves nothing.
        odd = lambda text: errors(text, "couplet-impossible0").replace("refused", "expected a field name, found `data`")
        twice = lambda text: odd(text) + "\n" + odd(text)   # Bazel can print it twice
        for unread in (odd, twice):
            entry = self.check(unread, lambda text: errors(text, ("couplet-unique", "couplet-impossible")), self.no_pair, None)
            self.assertNotIn("couplet-impossible0", self.builds[2])
            self.assertEqual(entry["reason"], "undecided")
        # An answer about one lemma is something else: AnTT has read them all.
        entry = self.check(lambda text: errors(text, "couplet-impossible0").replace("refused", "`omega`: the goal does not follow"), None)
        self.assertEqual((entry["verdict"], len(self.builds)), ("impossible", 3))

    def test_duplicate_errors_from_library_and_tests_targets(self):
        # rattle_library builds both :name and :name.tests, so each failing lemma
        # and `found N errors` summary can appear twice in one build output.
        refused = lambda text: errors(text, ("couplet-vacuous", "couplet-impossible"))
        doubled = lambda text: refused(text) + "\n" + refused(text)
        allowed = lambda text: errors(text, "couplet-impossible")
        entry = self.check(doubled, allowed, None, None, requires="P")   # check, allowed input, answer, final
        self.assertEqual(entry["verdict"], "tight")
        self.assertEqual(entry["strategy"], "omega")

    def test_elided_type_in_parse_shape(self):
        # AnTT elides long computed types with `…[N bytes]…`, which can leave parens unbalanced.
        elided = "Lift {0, 𝓁} (Path Bool res_r (cond a (is_le (compare (suc x) y…[39 bytes]…(is_le (compare (suc x) z)) true))"
        self.assertEqual(c.parse_shape(elided), ("atom", elided))
        self.assertFalse(c.has_or(c.parse_shape(elided)))

    def test_conditional_result_proves_the_whole_outcome(self):
        f, = c.read_functions("""pub fn pick(buf: &mut Vec<u8>) -> Result<(), u8>
            ensures small { length buf.old < 2 → result ≡ Err 0 } { Err(0) }""")
        lemma = c.unique_qf(f, "Unit")
        self.assertIn("(res_r.0 ≡ res_s.0) × (res_r.1 ≡ res_s.1)", lemma)
        self.assertTrue(lemma.endswith("(grind_qf (hr, hs), grind_qf (hr, hs))"))

    def test_qf_needs_its_own_final_build(self):
        def only_qf(text):
            self.assertIn("couplet-unique-qf", text)
            return errors(text, ("couplet-unique-bigger", "couplet-unique-grind", "couplet-impossible"))

        original = c.read_crate
        def conditional(*args, **kwargs):
            f, = original(*args, **kwargs)
            f.clauses_text = "ensures { x < y → result ≡ y }"
            return [f]

        with patch.object(c, "read_crate", conditional), patch.object(c, "has_cases", return_value=True):
            entry = self.check(only_qf, None, None)
            self.assertEqual((entry["verdict"], entry["strategy"]), ("tight", "grind_qf"))
            self.assertIn("couplet-unique-qf", self.builds[-1])
            self.assertEqual(self.check(only_qf, None, "TIMEOUT")["verdict"], "unknown")

    def test_final_failure(self):
        entry = self.check(lambda text: errors(text, "couplet-impossible"), None, "crash")   # check, answer, final
        self.assertIn("couplet-answer", self.builds[-1])   # it went into the final build as a ONE-LINER
        self.assertEqual(entry["reason"], "build")
        self.assertNotIn("strategy", entry)

    def test_refused_body_blocks_loose_even_with_hidden_witnesses(self):
        def refusal(text):
            return errors(text, ("couplet-unique", "couplet-impossible")).replace("refused", "at `res_r` = 1, `res_s` = 0")

        with patch.object(c, "build_witness", return_value={"1": "accepted", "0": "refused"}) as build:
            entry = self.check(refusal, None, None)
        build.assert_called_once()
        self.assertEqual(entry["verdict"], "unknown")
        self.assertEqual(entry["reason"], "build")
        self.assertNotIn("witness", entry)

    # omega names two results only for a contract it reads, and it doesn't read `⊤`. Then Couplet tries two plain ones.
    unread = staticmethod(lambda text: errors(text, ("couplet-unique", "couplet-impossible")))

    def test_two_plain_results_of_each_type(self):
        for ret, r, s in [("u8", 0, 1), ("usize", 0, 1), ("bool", "true", "false"), (c.SLICE, [], [0]),
                          ("Pair", {"lo": 0, "hi": 0}, {"lo": 0, "hi": 1})]:
            with self.subTest(ret=ret), patch.dict(c.STRUCTS, {"Pair": [("lo", "u8"), ("hi", "u8")]}):
                pairs = c.plain_pairs(c.Function("f", [("x", "u8")], ret, "", True, True, 0), "Unit", [])
                self.assertEqual(pairs, [{"inputs": {"x": x}, "r": r, "s": s} for x in (0, 1, 255)])

    def test_inputs_that_requires_may_allow_come_first(self):
        # The usual samples are 0, 1 and 255. omega's refusal to call requires impossible names one that fits.
        f = c.Function("f", [("x", "u8")], "u8", "", True, True, 0)
        pairs = c.plain_pairs(f, "(5 ≤ in_x) × (in_x ≤ 10)", ["at `in_x` = 5. It read"])
        self.assertEqual([pair["inputs"]["x"] for pair in pairs], [5, 0, 1])
        f.params = []
        self.assertEqual(c.plain_pairs(f, "Unit", []), [{"inputs": {}, "r": 0, "s": 1}])

    def test_a_pair_that_antt_and_rattle_accept_is_loose(self):
        with patch.object(c, "build_witness", return_value={"0": "accepted", "1": "accepted"}):
            entry = self.check(self.unread, None, None)   # check, confirm, final
        self.assertEqual(entry["verdict"], "loose")
        self.assertEqual(entry["counterexample"], {"inputs": {"x": 0, "y": 0}, "r": 0, "s": 1})
        self.assertEqual(entry["strategy"], "sample inputs, confirmed by grind")   # omega named nothing
        self.assertIn("couplet-confirm0-bigger", self.builds[2])
        self.assertIn("couplet-confirm0-bigger", self.builds[3])

    def test_a_refused_pair_or_body_is_a_draft(self):
        entry = self.check(self.unread, self.no_pair, None)
        self.assertEqual((entry["verdict"], entry["reason"]), ("unknown", "undecided"))
        self.assertNotIn("counterexample", entry)
        with patch.object(c, "build_witness", return_value={"0": "accepted", "1": "refused"}):
            entry = self.check(self.unread, None, None)
        self.assertEqual((entry["verdict"], entry["why"]), ("unknown", "Rattle couldn't verify both witness bodies"))

    def test_omegas_own_pair_is_asked_first(self):
        named = lambda text: self.unread(text).replace("refused", "at `res_r` = 9, `res_s` = 4")
        with patch.object(c, "build_witness", return_value={"9": "accepted", "4": "accepted"}):
            entry = self.check(named, None, None)
        self.assertEqual((entry["counterexample"]["r"], entry["counterexample"]["s"]), (9, 4))
        self.assertEqual(entry["strategy"], "omega counterexample, confirmed by grind")
        self.assertIn("couplet-confirm0-bigger", self.builds[3])

    def test_a_pair_that_only_grind_names(self):
        # omega doesn't read `→` or `cond`, so it names nothing there. The usual pairs come first, and grind's after them.
        def named(text):
            grind = errors(text, "couplet-unique-grind").replace("refused", "at `in_x` = 7, `in_y` = 3, `res_r` = 9, `res_s` = 4")
            return grind + "\n" + errors(text, ("couplet-unique-bigger", "couplet-impossible"))
        usual = lambda text: errors(text, ("couplet-confirm0", "couplet-confirm1", "couplet-confirm2"))
        with patch.object(c, "build_witness", return_value={"9": "accepted", "4": "accepted"}):
            entry = self.check(named, usual, None)
        self.assertEqual(entry["counterexample"], {"inputs": {"x": 7, "y": 3}, "r": 9, "s": 4})
        self.assertEqual(entry["strategy"], "grind counterexample, confirmed by grind")
        self.assertIn("couplet-unique-grind-bigger", self.builds[1])
        with patch.object(c, "build_witness", return_value={"0": "accepted", "1": "accepted"}):
            entry = self.check(named, None, None)
        self.assertEqual(entry["counterexample"], {"inputs": {"x": 0, "y": 0}, "r": 0, "s": 1})
        self.assertEqual(entry["strategy"], "sample inputs, confirmed by grind")

    def test_an_input_that_only_grind_names_is_asked_first(self):
        def named(text):
            grind = errors(text, "couplet-vacuous-grind").replace("refused", "at `in_x` = 7, `in_y` = 3")
            return grind + "\n" + errors(text, ("couplet-vacuous-bigger", "couplet-unique", "couplet-impossible"))
        with patch.object(c, "build_witness", return_value={"0": "accepted", "1": "accepted"}):
            entry = self.check(named, None, None, requires="P")
        self.assertEqual(entry["counterexample"]["inputs"], {"x": 7, "y": 3})

    def test_the_usual_pairs_come_before_the_plain_ones(self):
        usual = {"inputs": {"x": 2, "y": 3}, "r": 3, "s": 4}
        with patch.object(c, "searched_counterexamples", return_value=[usual]), \
             patch.object(c, "build_witness", return_value={"3": "accepted", "4": "accepted"}):
            entry = self.check(self.unread, None, None)
        self.assertEqual(entry["counterexample"], usual)
        self.assertEqual(self.builds[2].count("pub couplet-confirm"), 4)   # and three plain ones

    def test_a_tight_function_gets_no_pair(self):
        entry = self.check(lambda text: errors(text, "couplet-impossible"), None, None)   # check, answer, final
        self.assertEqual(entry["verdict"], "tight")
        self.assertNotIn("couplet-confirm", "".join(self.builds))

    def test_failed_proposal_build_cannot_rule_out_a_pair(self):
        fn, = c.read_functions("pub fn pick(x: u8) -> u8 ensures { x ≤ result } { x }")
        entry = {"verdict": "loose", "counterexample": {"inputs": {"x": 0}, "r": 0, "s": 1}}
        trial = lambda *_: ({}, None)
        final = lambda *_: (False, "build failed", [], [])
        answer = c.check_proposal("pick", fn, "result ≡ x", entry, "Unit", "Lift", trial, final)
        self.assertEqual(answer["case"], "unknown")
        self.assertEqual(answer["uniqueness"], "unknown")
        self.assertNotIn("survivor", answer)

    def test_parser(self):
        source = """/* /* nested */ pub fn hidden() {} */
        pub fn first() -> u8 ensures { true } { let s = "//{"; let c = '}'; 0 }
        pub fn last() -> (u8, f32) ensures { true } { (1, 1.0) }"""
        first, last = c.read_functions(source)
        self.assertEqual(source[first.body_open], "{")
        self.assertIn("(u8, f32)", last.skip)

    def test_private_functions_and_methods_are_opt_in(self):
        source = """pub fn outer() { fn nested() {} }
        fn helper() {}
        pub(crate) fn local() {}
        impl T { fn inner(self) {} pub fn visible(self) {} }"""
        self.assertEqual([f.name for f in c.read_functions(source)], ["outer", "T::visible"])
        self.assertEqual([f.name for f in c.read_functions(source, private=True)],
                         ["outer", "helper", "local", "T::inner", "T::visible"])

    def test_batch(self):
        mixed = [{"functions": [{"verdict": "unknown"}, {"verdict": "loose"}]}]
        self.assertEqual(c.exit_code(mixed), 2)
        self.assertEqual(c.exit_code(mixed, no_fail=True), 0)
        self.assertEqual(c.exit_code([{"skipped": "time", "functions": []}], no_fail=True), 2)

    def test_exit_code(self):
        # A gate only sees this number. If a loose contract came back as 0, it would walk right through.
        expected = {"tight": 0, "accepted": 0, "loose": 1, "changed": 1, "unknown": 2, "impossible": 2}
        for verdict, number in expected.items():
            with self.subTest(verdict=verdict):
                report = {"functions": [{"verdict": verdict}]}
                self.assertEqual(c.exit_code([report]), number)
        # Everything it read is tight, but it missed three functions. That isn't a pass.
        unread = {"functions": [{"verdict": "tight"}], "unread_public": 3}
        self.assertEqual(c.exit_code([unread]), 2)
        # --no-fail forgives verdicts. It must not hide a run that broke.
        broken = {"error": "bad path", "functions": []}
        self.assertEqual(c.exit_code([broken], no_fail=True), 2)

    def test_a_fault_in_couplet_itself_is_an_error(self):   # Python would exit with 1, and that would say that something is loose
        with patch("argparse.ArgumentParser.parse_args", side_effect=KeyError("lost")), contextlib.redirect_stderr(io.StringIO()) as said, self.assertRaises(SystemExit) as end:
            runpy.run_path(c.__file__, run_name="__main__")
        self.assertEqual(end.exception.code, 2)
        self.assertIn("Traceback", said.getvalue())

    def test_cut_reason(self):
        # AnTT trims long contracts. Trust the trimmed copy, and a change can hide in the part that's gone.
        cuts = {"more than 65536 bytes are shown": "over 65536 bytes",
                "the first 4096 of 20000 bytes are shown": "over 16384 bytes",
                "[cut: the text would exceed the display's cap]": "display cap",
                "\u2026[not reached]": "not reached",
                "(unfolded": "contains (unfolded"}
        for text, reason in cuts.items():
            self.assertIn(reason, str(c.cut_reason(text)))
        # A whole contract has nothing to answer for.
        self.assertIsNone(c.cut_reason("result < 5"))

    def test_unknown_reason(self):
        # DRAFT means Couplet doesn't know. The least it can do is say why, and get the reason right.
        f = c.Function("f", [], "u8", "", True, True, 0)
        reasons = {"step limit reached": "a tactic hit its step limit",
                   "x < 5 does not follow": "omega and grind found no proof",
                   "`omega` does not read the entry `h`": "omega and grind found no proof",
                   "wrong type": "AnTT refused the lemma: wrong type"}
        for error, reason in reasons.items():
            failed = {("unique", "f"): [error]}
            self.assertIn(reason, c.unknown_reason(failed, f))
        self.assertEqual(c.unknown_reason({}, f), "no strategy applied")

    def test_unread_public(self):
        # Couplet can't vouch for a function it never read. Skip one quietly, and it looks like a pass.
        with tempfile.TemporaryDirectory() as folder:
            crate = Path(folder)
            (crate / "src").mkdir()
            (crate / "src/lib.rt").write_text("pub fn a() {}\npub fn b() {}\n")
            a = c.Function("a", [], "u8", "", True, True, 0)
            a.file = "lib.rt"
            self.assertEqual(c.unread_public(crate, [a]), 1)
            self.assertEqual(c.unread_public(crate, []), 2)


class Strategies(unittest.TestCase):
    def test_level_and_leibniz(self):
        fn, = c.read_functions("pub fn id<level l>(x: u8) -> u8 ensures { true } { x }")
        self.assertEqual(c.ens_name(fn), "id-ensures {𝓁, 𝓁}")
        equality = "Lift {𝓁} ((P : ℕ → Type 0) → P in_x → P res_r)"
        proof = c.unique_leibniz(fn, equality, "Unit")
        for h in ["hr", "hs"]:
            self.assertIn(f"{h}.lower (λ v. in_x ≡ v)", proof)

    def test_attempts(self):
        fn, = c.read_functions("pub fn id(x: u8) -> u8 ensures { true } { x }")
        crate = c.HERE / "cases/bigger_fixed"
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ATTEMPTS", Path(folder)):
            path = Path(folder) / c.work_name(crate) / "id.toml"
            path.parent.mkdir()
            path.write_text('''[[attempt]]
body = "sorry"
[[attempt]]
imports = ["extra declaration"]
body = "bad"
[[attempt]]
body = "omega (hr, hs)"
[[attempt]]
body = "over the limit"
''')
            banned, bad_import, allowed = c.load_attempts(crate, fn)
        self.assertTrue(banned["refused_before_build"])
        self.assertTrue(bad_import["refused_before_build"])
        self.assertIsNone(allowed["refused_before_build"])
        text, example = c.attempt_lemma(fn, allowed, 3, "Unit", "")
        self.assertIn("res_r ≡ res_s", text)
        self.assertTrue(text.endswith("omega (hr, hs)"))
        self.assertIsNone(example)

    def test_script_settings(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "HERE", Path(folder)):
            config = Path(folder) / "couplet.toml"
            with patch.object(Path, "cwd", return_value=Path(folder) / "other"):
                config.write_text("plain = true")
                self.assertTrue(c.load_settings(False)["plain"])
                for text in ["[", "plain = 0", 'colors = "blue"']:
                    config.write_text(text)
                    with self.assertRaisesRegex(c.CoupletError, "couplet.toml"):
                        c.load_settings(False)

    def test_attempt_filter(self):
        for text in ["SoRrY", "ADMIT", "aXiOm", "Trust_me", "proved=FALSE", "?", "{! term !}", "ok\nextra = bad",
                     "a comment {-", "-}"]:
            for key in ["body", "unfolding", "imports"]:
                value = ["from M use " + text] if key == "imports" else text
                self.assertTrue(c.refused_attempt({key: value}), (key, text))
        self.assertIsNone(c.refused_attempt({"body": "grind (hr, hs)", "imports": ["from M use lemma"]}))

    def test_an_attempt_adds_nothing_to_the_report(self):
        # The report prints the inputs, the results and the author. A line break in one of them could fake a verdict.
        line = "\n  crate::id  ONE-LINER  proved by omega"
        fn, = c.read_functions("pub struct P { a: u8 } pub fn id(x: u8) -> P ensures { true } { P { a: x } }")
        pair = {"kind": "counterexample", "inputs": {"x": 5}, "r": {"a": 1}, "s": {"a": 2}, "author": "a model"}
        self.assertIsNone(c.refused_attempt(pair, fn))
        for more in [{"inputs": {"x": 5, "note": line}}, {"r": {"a": 1, "note": line}}, {"author": "me" + line},
                     {"author": "\x1b[2K"}, {"author": 5}]:
            self.assertTrue(c.refused_attempt(dict(pair, **more), fn), more)
        # TOML has dates and JSON doesn't, and a refused attempt goes to the log too.
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ATTEMPT_LOG", Path(folder) / "log"):
            c.log_attempt(c.HERE / "cases/slices", fn, 1, {"author": date(2026, 1, 1)}, "refused")
            self.assertEqual(json.loads(c.ATTEMPT_LOG.read_text())["author"], "2026-01-01")

    def test_unfolding_takes_only_names(self):
        fn, = c.read_functions("pub fn id(x: u8) -> u8 ensures { true } { x }")
        pair = {"kind": "counterexample", "inputs": {"x": 5}, "r": 1, "s": 2}
        for attempt in [pair, {"body": "grind (hr, hs)"}]:
            for good in ["room", "Rattle.heap.specs.Sizes.bin_size", "room bin_size", "Thread-pinned"]:
                self.assertIsNone(c.refused_attempt(dict(attempt, unfolding=good), fn), good)
            for bad in ["room -- more", "room--more", "room -", "room = rooms", "room, rooms", "(room)", "room; rooms",
                        "room  rooms", " room", "room ", "room\trooms", "room.", ".", "1", "_", "◌+◌", ["room"], 1, 0]:
                self.assertTrue(c.refused_attempt(dict(attempt, unfolding=bad), fn), bad)

    def test_a_pair_opens_the_specs_it_names_and_changes_nothing_else(self):
        for source, x, line in [("pub fn id(x: u8) -> u8 { x }", 5, "unfolding room replicate"),
                                ("pub fn size(x: &[u8]) -> usize { 0 }", [0], "unfolding replicate room")]:
            fn, = c.read_functions(source.replace("{", "ensures { true } {"))
            pair = {"kind": "counterexample", "inputs": {"x": x}, "r": 1, "s": 2}
            text, _ = c.attempt_lemma(fn, dict(pair, unfolding="room replicate room"), 1, "Unit", "")
            statement, names, proof = text.split("\n")
            self.assertEqual(names, line)
            plain, _ = c.attempt_lemma(fn, pair, 1, "Unit", "")
            self.assertEqual([statement, proof], [part for part in plain.split("\n") if part != "unfolding replicate"])


class Slices(unittest.TestCase):
    def test_lengths_follow_each_parameter_up_to_the_limit(self):
        fn, = c.read_functions("pub fn pick(x: &[u8], y: &[u8]) -> bool { true }")
        req = "Lift {0, 𝓁} (Path ℕ (length in_x.now) 5 × 96 ≤ length in_y.now)"
        pairs = c.searched_counterexamples(fn, req=req)
        self.assertLessEqual(len(pairs), 27)
        self.assertEqual(pairs[0]["inputs"], {"x": [0] * 5, "y": [0] * 96})
        self.assertTrue(any(len(set(p["inputs"]["y"])) > 1 for p in pairs))
        self.assertTrue(all(len(s) <= 96 for s in c.slice_samples("x", "97 ≤ length in_x.now")))

    def test_witness_retries_only_this_functions_return_goals(self):
        fn, = c.read_functions("fn run(x: &[u8]) -> usize { 0 }", private=True)
        output = """from Rattle.demo.crate.needs use run-returns-clause-equal-goal
        from Rattle.demo.crate.needs use other-returns-goal
        from Rattle.demo.crate.needs use run-loop-preserved-goal"""
        proof = c.witness_proof(output, "demo", fn)
        self.assertIn("unfolding replicate", proof)
        self.assertIn("run-returns-clause-equal known = grind_qf", proof)
        self.assertNotIn("other", proof)
        self.assertNotIn("loop", proof)
        two = c.witness_proof(output.replace("other", "run"), "demo", fn)
        self.assertEqual(re.findall(r"^pub (\S+)", two, re.M), ["run-returns", "run-returns-clause-equal"])
        self.assertLess(two.rindex("\nfrom "), two.index("\npub "))   # AnTT wants every `from` above the first definition

    def test_byte_inputs(self):
        fn, = c.read_functions("pub fn size(x: & [ u8 ]) -> usize ensures { true } { 0 }")
        self.assertIsNone(fn.skip)
        for value in [[256], [-1], [True], ["0"], 1]:
            attempt = {"kind": "counterexample", "inputs": {"x": value}}
            self.assertTrue(c.refused_attempt(attempt, fn))
        self.assertTrue(c.valid_bytes([0, 255]))
        self.assertTrue(c.valid_bytes([]))

    def test_slice_lengths_vary_before_offsets(self):
        source = "pub fn count(s: &[u8], a: usize, b: usize) -> usize ensures { true } { 0 }"
        fn, = c.read_functions(source)
        samples = c.candidate_inputs(fn)
        self.assertIn({"s": [0] * 32, "a": 0, "b": 0}, samples)
        self.assertLessEqual(len(samples), 27)

    def test_stop_before_most(self):
        fn, = c.read_functions("pub fn count(s: &[u8], a: usize, b: usize, most: usize) -> usize {}")
        samples = c.searched_counterexamples(fn)
        self.assertLessEqual(len(samples), 27)
        first = next(c for c in samples if len(c["inputs"]["s"]) >= c["inputs"]["most"] + 32)
        self.assertEqual(first["inputs"], {"s": [0] * 96, "a": 0, "b": 0, "most": 64})
        self.assertLess(max(first["r"], first["s"]), first["inputs"]["most"])


class Keep(unittest.TestCase):
    def test_text_checks(self):
        for ok in ["min result most", "result + 1", "result * 2", "result - 1",
                   "length (take result s.now)", "drop result s.now", "min (result) (most)"]:
            self.assertIsNone(c.keep_text_error(ok), ok)
        bad_cases = [
            ("", "empty"),
            ("   ", "empty"),
            (123, "text"),
            ("result\n+ 1", "one line"),
            ("result\r+ 1", "one line"),
            ("result + sorry", "sorry"),
            ("result + SoRrY", "SoRrY"),
            ("result + axiom", "axiom"),
            ("result + ?", "?"),
            ("result + {! !}", "{!"),
            ("result -- comment", "--"),
            ("result ≡ most", "value"),
            ("result ≢ 0", "value"),
            ("result ≤ most", "value"),
            ("result < most", "value"),
            ("result ≥ 0", "value"),
            ("result > 0", "value"),
            ("result × 0", "value"),
            ("result ⊎ 0", "value"),
            ("result → 0", "value"),
            ("result; extra", "disallowed"),
            ("result { }", "disallowed"),
            ("(min result most", "unbalanced"),
            ("min result most)", "unbalanced"),
            (")result(", "unbalanced"),
            ("0", "result"),
            ("most", "result"),
            ("result_x", "result"),
            ("my_result", "result"),
            ("result-1", "result"),
        ]
        for text, needle in bad_cases:
            err = c.keep_text_error(text)
            self.assertIsNotNone(err, text)
            self.assertIn(needle, err, (text, err))

    def test_param_clashes(self):
        clash_min, = c.read_functions("pub fn f(min: u8, x: u8) -> u8 ensures { true } { x }")
        self.assertIn("min", c.keep_param_error(clash_min, "min result x"))
        self.assertIsNone(c.keep_param_error(clash_min, "result + x"))
        clash_res, = c.read_functions("pub fn f(result: u8) -> u8 ensures { true } { result }")
        self.assertIn("result", c.keep_param_error(clash_res, "result + 1"))
        slice_len, = c.read_functions("pub fn f(s: &[u8], length: usize) -> usize ensures { true } { 0 }")
        self.assertIn("length", c.keep_param_error(slice_len, "length + result"))
        self.assertIsNone(c.keep_param_error(slice_len, "result + 1"))
        num_len, = c.read_functions("pub fn f(length: u8) -> u8 ensures { true } { 0 }")
        self.assertIsNone(c.keep_param_error(num_len, "result + length"))

    def test_take_hints(self):
        ens = "Lift {0, 𝓁} record {equal : Path (List ℕ) (take res_r (drop in_a in_s.now)) (take res_r (drop in_b in_s.now))}"
        self.assertEqual(c.take_hints(ens), [
            "get_or-take res_s (drop in_a in_s.now) res_r 0",
            "get_or-take res_r (drop in_a in_s.now) res_s 0",
            "get_or-take res_s (drop in_b in_s.now) res_r 0",
            "get_or-take res_r (drop in_b in_s.now) res_s 0",
        ])
        self.assertEqual(c.take_hints("Lift {0, 𝓁} (res_r ≤ in_most)"), [])
        fn, = c.read_functions(
            "pub fn m(s: &[u8], a: usize, b: usize) -> usize "
            "ensures { take result (drop a s.now) ≡ take result (drop b s.now) } { 0 }"
        )
        truncated = "Lift {0, 𝓁} record {equal : Path (List ℕ) (take res_r (drop in_a …[40 bytes]…now))}"
        self.assertEqual(c.take_hints(truncated, fn), [
            "get_or-take res_s (drop in_a in_s.now) res_r 0",
            "get_or-take res_r (drop in_a in_s.now) res_s 0",
            "get_or-take res_s (drop in_b in_s.now) res_r 0",
            "get_or-take res_r (drop in_b in_s.now) res_s 0",
        ])
        bad_fn, = c.read_functions(
            "pub fn m(s: &[u8]) -> usize ensures { take result (sorry s.now) ≡ take result (s.now) } { 0 }"
        )
        self.assertEqual(c.take_hints(truncated, bad_fn), [
            "get_or-take res_s (in_s.now) res_r 0",
            "get_or-take res_r (in_s.now) res_s 0",
        ])

    def test_varies_samples_include_most_and_input_values(self):
        fn, = c.read_functions("pub fn match_about(s: &[u8], a: usize, b: usize, most: usize) -> usize ensures { true } { 0 }")
        samples = c.varies_samples(fn, "Lift {0, 𝓁} Unit")
        self.assertLessEqual(len(samples), 27)
        self.assertTrue(any(at["most"] > 0 and r == 0 and s == 1 for at, r, s in samples))
        self.assertTrue(any(at["most"] == 64 and s == 64 for at, r, s in samples))

    def test_check_keep_refuses_bad_text_without_building(self):
        fn, = c.read_functions("pub fn bigger(x: u8, y: u8) -> u8 ensures { true } { x }")
        called = []
        run_all = lambda *_: called.append("run_all") or ({}, None)
        run = lambda *_: called.append("run") or (True, "", [], [])
        res = c.check_keep("bigger_weak", fn, "0", "Unit", "", run_all, run, Path("/nonexistent"))
        self.assertFalse(res["ok"])
        self.assertIn("result", res["why"])
        self.assertEqual(called, [])

    def test_check_keep_requires_final_build(self):
        fn, = c.read_functions("pub fn bigger(x: u8, y: u8) -> u8 ensures { true } { x }")
        seen = []

        def run_all(lemmas, label):
            seen.append((label, lemmas.text))
            return {}, None

        def run(lemmas, label):
            seen.append((label, lemmas.text))
            return False, "build failed", [], []

        res = c.check_keep("bigger_weak", fn, "result", "Unit", "Lift {0, 𝓁} Unit",
                           run_all, run, Path("/nonexistent"))
        self.assertFalse(res["ok"])
        self.assertIn("final build", res["why"])
        self.assertNotIn("get_or-take", seen[1][1])
        self.assertIn("couplet-kept in_x in_y res_r ≡ couplet-kept in_x in_y res_s", seen[1][1])

    def test_apply_ledger_with_keep(self):
        def report(checks=None):
            r = {"crate": "c", "functions": [{"function": "f", "verdict": "loose", "hash": "full2-000000000000abcd",
                                              "counterexample": {"inputs": {"x": 0}, "r": 0, "s": 1}}]}
            if checks is not None:
                r["_keep_checks"] = checks
            return r

        # Same hash with keep and no passing proof stays COUPLET.
        ledger = {"c:f": {"hash": "full2-000000000000abcd", "reason": "ok", "keep": "min result x"}}
        r = report()
        c.apply_ledger(r, ledger)
        self.assertEqual(r["functions"][0]["verdict"], "loose")
        self.assertIn("kept part wasn't proved", c.detail_of(r["functions"][0]))

        # Same hash with keep and passing proof becomes FREE VERSE and shows keep.
        r = report({"c:f": {"ok": True, "keep": "min result x"}})
        c.apply_ledger(r, ledger)
        self.assertEqual(r["functions"][0]["verdict"], "accepted")
        self.assertEqual(r["functions"][0]["keep"], "min result x")
        self.assertIn("keeps min result x", c.detail_of(r["functions"][0]))

        # Different hash with keep becomes REVISED without needing a proof.
        r = report()
        c.apply_ledger(r, {"c:f": {"hash": "full2-0000000000009999", "reason": "ok", "keep": "min result x"}})
        self.assertEqual(r["functions"][0]["verdict"], "changed")

        # Same hash without keep still becomes FREE VERSE.
        r = report()
        c.apply_ledger(r, {"c:f": {"hash": "full2-000000000000abcd", "reason": "ok"}})
        self.assertEqual(r["functions"][0]["verdict"], "accepted")
        self.assertNotIn("keep", r["functions"][0])


class FullContract(unittest.TestCase):
    def test_full_contract_text(self):
        good_single = "error: this hole needs `Unit {𝓁} × Lift {0, 𝓁} (in_x ≤ res_r)`\n --> Couplet.antt:1:1\n"
        self.assertEqual(c.full_contract_text(good_single), ("Unit {𝓁} × Lift {0, 𝓁} (in_x ≤ res_r)", None))

        good_multi = (
            "error: this hole needs `  Lift {0, 𝓁} (in_x ≤ 10)\n"
            " --> Couplet.antt:12:10\n"
            "  |\n"
            "12 | couplet-full-f = simp (e) ?\n"
            "  |                        ^\n"
            "  × Lift {0, 𝓁} (in_x ≤ res_r)`\n"
            "  this_target : ThisTarget\n"
        )
        text, err = c.full_contract_text(good_multi)
        self.assertIsNone(err)
        self.assertIn("in_x ≤ 10", text)
        self.assertIn("in_x ≤ res_r", text)

        # A contract line starting with `|` after the 4-line snippet must be kept, never dropped.
        with_pipe_line = (
            "error: this hole needs `  Lift {0, 𝓁} (in_x ≤ 10)\n"
            " --> Couplet.antt:12:10\n"
            "  |\n"
            "12 | couplet-full-f = simp (e) ?\n"
            "  |                        ^\n"
            "  | alt\n"
            "  × Lift {0, 𝓁} (in_x ≤ res_r)`\n"
        )
        text, err = c.full_contract_text(with_pipe_line)
        self.assertIsNone(err)
        self.assertIn("| alt", text)

        # Missing the snippet's pointer line means a `|` line must be refused, never skipped.
        missing_pointer = (
            "error: this hole needs `  Lift {0, 𝓁} (in_x ≤ 10)\n"
            " --> Couplet.antt:12:10\n"
            "  |\n"
            "12 | couplet-full-f = simp (e) ?\n"
            "  | alt\n"
            "  × Lift {0, 𝓁} (in_x ≤ res_r)`\n"
        )
        got, err = c.full_contract_text(missing_pointer)
        self.assertIsNone(got)
        self.assertTrue(err and "\n" not in err)

        bad_cases = [
            None,
            "",
            "error: type mismatch `Unit`",
            "error: this hole needs `Unit\nUnit`",
            "error: this hole needs `Unit",
            "error: this hole needs `Unit` extra",
            "error: this hole needs `   `",
            "error: this hole needs `Unit\n --> Couplet.antt:1:1\nUnit`",
            "error: this hole needs `Unit\n --> Couplet.antt:1:1\n  |\n1 | x\n  | ^\nUnit",
        ]
        for marker in ("…", "cut:", "(unfolded", "couplet_old_", "-as-written"):
            bad_cases.append(f"error: this hole needs `Lift {marker} x`\n --> Couplet.antt:1:1\n")
        for block in bad_cases:
            with self.subTest(block=block):
                got, err = c.full_contract_text(block)
                self.assertIsNone(got)
                self.assertTrue(err and "\n" not in err)

        cut_marks = [
            ("…[cut: the first 4096 of 20000 bytes are shown; `antt report` has all of it]", "over 16384 bytes"),
            ("…[cut: the first 4096 of more than 65536 bytes are shown; `antt report` has the first 65536]", "over 65536 bytes"),
            ("…[cut: the text would exceed the display's cap]", "display cap"),
            ("[cut: the text would exceed the display's cap]", "display cap"),
            ("…[not reached]", "not reached"),
        ]
        for mark, want in cut_marks:
            single = f"error: this hole needs `Lift {{0, 𝓁}} x {mark}`\n --> Couplet.antt:1:1\n"
            wrapped = (
                "error: this hole needs `  Lift {0, 𝓁} (in_x ≤ 10)\n"
                " --> Couplet.antt:12:10\n"
                "  |\n"
                "12 | couplet-full-f = simp (e) ?\n"
                "  |                        ^\n"
                f"  × Lift {{0, 𝓁}} x {mark}`\n"
            )
            for block in (single, wrapped):
                with self.subTest(mark=mark, wrapped=(block is wrapped)):
                    got, err = c.full_contract_text(block)
                    self.assertIsNone(got)
                    self.assertIn("AnTT cut it", err)
                    self.assertIn(want, err)
                    self.assertNotIn("\n", err)

        # Backticks inside a wrapped mark must not be read as closing the contract.
        wrapped_backtick = (
            "error: this hole needs `  Lift {0, 𝓁} (in_x ≤ 10)\n"
            " --> Couplet.antt:12:10\n"
            "  |\n"
            "12 | couplet-full-f = simp (e) ?\n"
            "  |                        ^\n"
            "  …[cut: the first 4096 of 20000 bytes are shown; `antt report`\n"
            "  has all of it]`\n"
        )
        got, err = c.full_contract_text(wrapped_backtick)
        self.assertIsNone(got)
        self.assertIn("over 16384 bytes", err)

        # Single-line slice hole error with trailing `computes no further` note.
        slice_single = (
            "error: this hole needs `Lift {0, 𝓁} (3 ≤ length couplet_in_0.now) × "
            "Lift {0, 𝓁} (length couplet_res.now ≤ 3)  (`length couplet_in_0.now` "
            "computes no further: `length` matches on `couplet_in_0.now`; "
            "`length couplet_res.now` computes no further: `length` matches on `couplet_res.now`)`\n"
            " --> Couplet.antt:1:1\n"
        )
        self.assertEqual(
            c.full_contract_text(slice_single),
            ("Lift {0, 𝓁} (3 ≤ length couplet_in_0.now) × Lift {0, 𝓁} (length couplet_res.now ≤ 3)", None),
        )

        # Wrapped keep_match form with the note on the last line.
        slice_wrapped = (
            "error: this hole needs `  Lift {0, 𝓁} record {a : couplet_in_1 ≤ length couplet_in_0.now}\n"
            " --> Couplet.antt:15:10\n"
            "  |\n"
            "15 | couplet-full-match_about = simp (e) ?\n"
            "  |                                     ^\n"
            "        × Lift {0, 𝓁} record {few : couplet_res ≤ couplet_in_3 + 32}\n"
            "        (`length couplet_in_0.now` computes no further: `length` matches on `couplet_in_0.now`)`\n"
        )
        text, err = c.full_contract_text(slice_wrapped)
        self.assertIsNone(err)
        self.assertIn("few : couplet_res ≤ couplet_in_3 + 32", text)
        self.assertNotIn("computes no further", text)
        self.assertNotIn("`", text)

        # A stray backtick in the contract must be refused (alone or alongside a note).
        for stray in (
            "error: this hole needs `Lift {0, 𝓁} (`bad`)`\n --> Couplet.antt:1:1\n",
            "error: this hole needs `Lift {0, 𝓁} `bad`  (`length couplet_in_0.now` computes no further: `length`)`\n --> Couplet.antt:1:1\n",
        ):
            with self.subTest(stray=stray):
                got, err = c.full_contract_text(stray)
                self.assertIsNone(got)
                self.assertTrue(err and "\n" not in err)

        # A wrapped line ending in a backtick inside the note must be refused, not cut short.
        note_wrap_backtick = (
            "error: this hole needs `  Lift {0, 𝓁} (3 ≤ length couplet_in_0.now)\n"
            " --> Couplet.antt:15:10\n"
            "  |\n"
            "15 | couplet-full-f = simp (e) ?\n"
            "  |                           ^\n"
            "        (`length couplet_in_0.now` computes no further: `length`\n"
            "        matches on `couplet_in_0.now`)`\n"
        )
        got, err = c.full_contract_text(note_wrap_backtick)
        self.assertIsNone(got)
        self.assertTrue(err and "\n" not in err)

        # A cut mark together with a note must be refused as cut.
        for cut_with_note in (
            "error: this hole needs `Lift {0, 𝓁} x …[cut: the text would exceed the display's cap]  (`length couplet_in_0.now` computes no further: `length`)`\n --> Couplet.antt:1:1\n",
            "error: this hole needs `  Lift {0, 𝓁} (3 ≤ length couplet_in_0.now)\n"
            " --> Couplet.antt:15:10\n"
            "  |\n"
            "15 | couplet-full-f = simp (e) ?\n"
            "  |                           ^\n"
            "        × Lift …[cut: the first 4096 of 20000 bytes are shown; `antt report` has all of it]\n"
            "        (`length couplet_in_0.now` computes no further: `length`)`\n",
        ):
            with self.subTest(cut_with_note=cut_with_note):
                got, err = c.full_contract_text(cut_with_note)
                self.assertIsNone(got)
                self.assertIn("AnTT cut it", err)
                self.assertNotIn("\n", err)

    def test_apply_ledger_old_and_missing_hashes(self):
        full = "full2-0123456789abcdef"
        def make_report(current_hash=full, hash_error=None):
            entry = {"function": "f", "verdict": "loose", "hash": current_hash,
                     "counterexample": {"inputs": {"x": 0}, "r": 0, "s": 1}}
            if hash_error is not None:
                entry["hash_error"] = hash_error
            return {"crate": "c", "functions": [entry]}

        for stored in ({"hash": "0123456789abcdef", "reason": "ok"},
                       {"reason": "ok"},
                       {"hash": 123, "reason": "ok"},
                       {"hash": None, "reason": "ok"},
                       {"hash": "full-0123456789abcdef", "reason": "ok"},
                       {"hash": "0123456789abcdef", "reason": "ok", "keep": "result"}):
            with self.subTest(stored=stored):
                r = make_report()
                c.apply_ledger(r, {"c:f": stored})
                e = r["functions"][0]
                self.assertEqual(e["verdict"], "changed")
                self.assertIn("hashed less", e["why"])
                self.assertIn("couplet accept f --reason", e["why"])
                self.assertNotIn("keep", e)
                self.assertNotIn("keep_error", e)

        r = make_report(current_hash=None, hash_error="full contract text contains …")
        c.apply_ledger(r, {"c:f": {"hash": full, "reason": "ok"}})
        e = r["functions"][0]
        self.assertEqual(e["verdict"], "changed")
        self.assertIn("full contract text contains …", e["why"])

        r = make_report(current_hash=None, hash_error="full contract text contains …")
        c.apply_ledger(r, {})
        self.assertEqual(r["functions"][0]["verdict"], "loose")

    def test_accept_refuses_hash_error_and_old_last_run(self):
        with tempfile.TemporaryDirectory() as folder:
            last = Path(folder) / "last_run.json"
            ledger = Path(folder) / "ledger.json"
            original = '{"c:f": {"hash": "full2-1111111111111111", "reason": "keep"}}\n'
            ledger.write_text(original)
            with patch.object(c, "LAST_RUN", last), patch.object(c, "LEDGER", ledger):
                last.write_text(json.dumps([{"crate": "c", "functions": [
                    {"function": "f", "verdict": "loose", "hash": None,
                     "hash_error": "AnTT cut it: it is over 16384 bytes"}
                ]}]))
                for keep in (None, "result"):
                    with self.assertRaises(c.CoupletError) as ctx:
                        c.accept("f", "because", keep=keep)
                    msg = str(ctx.exception)
                    self.assertEqual(msg, "couldn't read the full contract for c:f (AnTT cut it: it is over 16384 bytes)")
                    self.assertNotIn("couplet:", msg)
                    self.assertNotIn("\n", msg)
                    self.assertEqual(ledger.read_text(), original)

                last.write_text(json.dumps([{"crate": "c", "functions": [
                    {"function": "f", "verdict": "loose", "hash": "0123456789abcdef"}
                ]}]))
                with self.assertRaisesRegex(c.CoupletError, "run `couplet check` first") as ctx:
                    c.accept("f", "because")
                self.assertNotIn("\n", str(ctx.exception))
                self.assertEqual(ledger.read_text(), original)

    def test_check_crate_full_contract_paths(self):
        def run_case(ens_probe, full_reply, ledger=None):
            builds = []

            def build(copy, target, timeout):
                text = (copy / "proofs/Couplet.antt").read_text()
                builds.append(text)
                if len(builds) == 1:
                    blocks = []
                    for i, line in enumerate(text.splitlines(), 1):
                        if line.startswith("couplet-probe-req"):
                            blocks.append("error: computed as far as they go, the two types are `⊥` (expected) and `Unit` (found)\n"
                                          f" --> Couplet.antt:{i}:1\n")
                        elif line.startswith("couplet-probe-ens"):
                            if ens_probe is None:
                                blocks.append(f"error: refused\n --> Couplet.antt:{i}:1\n")
                            else:
                                blocks.append("error: computed as far as they go, the two types are `⊥` (expected) and "
                                              f"`{ens_probe}` (found)\n --> Couplet.antt:{i}:1\n")
                    return False, "".join(blocks) + f"found {len(blocks)} errors", 0
                if "couplet-unique-" in text:
                    refused = errors(text, ("couplet-unique", "couplet-impossible"))
                    return False, refused.replace("refused", "at `res_r` = 1, `res_s` = 0"), 0
                if "couplet-confirm" in text:
                    return True, "", 0
                if "couplet-full-" in text:
                    return full_reply(text)
                return True, "", 0

            with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder)):
                with patch.object(c, "build", build), patch.object(c, "build_witness", return_value={"1": "accepted", "0": "accepted"}):
                    with patch.object(c, "check_keep") as keep_mock:
                        report = c.check_crate(c.HERE / "cases/bigger_weak", witness=False, log=lambda _: None, ledger=ledger)
            return report["functions"][0], builds, keep_mock

        entry, builds, _ = run_case("Lift {0, 𝓁} (in_x ≤ res_r)", lambda _: (True, "", 0))
        self.assertFalse(any("couplet-full-" in b for b in builds))
        self.assertTrue(entry["hash"].startswith("full2-") and len(entry["hash"]) == 38)

        def good_full(text):
            line = next(i for i, l in enumerate(text.splitlines(), 1) if l.startswith("couplet-full-"))
            return False, f"error: this hole needs `Unit × Lift {{0, 𝓁}} (couplet_in_0 ≤ couplet_res)`\n --> Couplet.antt:{line}:1\nfound 1 error", 0

        entry, builds, _ = run_case("Lift {0, 𝓁} …[10 bytes]…", good_full)
        self.assertTrue(any("couplet-full-" in b for b in builds))
        self.assertEqual(entry["contract"], "Unit × Lift {0, 𝓁} (couplet_in_0 ≤ couplet_res)")
        self.assertTrue(entry["hash"].startswith("full2-") and len(entry["hash"]) == 38)
        self.assertNotIn("hash_error", entry)

        def full_text(said):
            return lambda text: tuple(x.replace("couplet_in_0 ≤ couplet_res", said) if isinstance(x, str) else x for x in good_full(text))
        for probe, full in (("Lift {0, 𝓁} (at in_x ≡ %s res_r)", ""), ("Lift {0, 𝓁} …[10 bytes]…", "at couplet_in_0 ≡ %s couplet_res")):
            old, new = (run_case(probe.replace("%s", name), full_text(full.replace("%s", name)))[0] for name in ("some", "Some"))
            self.assertIn("≡ some ", old["contract"])
            self.assertEqual((old["contract"], old["hash"]), (new["contract"], new["hash"]))

        for label, bad_full in (
            ("timeout", lambda _: (False, "TIMEOUT after 1 s\n", 0)),
            ("broken", lambda _: (False, "crash", 0)),
            ("bad_text", lambda text: (False, f"error: this hole needs `cut: x`\n --> Couplet.antt:{next(i for i, l in enumerate(text.splitlines(), 1) if l.startswith('couplet-full-'))}:1\nfound 1 error", 0)),
        ):
            with self.subTest(label=label):
                crate_key = f"{c.module_path(c.HERE / 'cases/bigger_weak')}:bigger"
                entry, _, keep_mock = run_case(None, bad_full, ledger={crate_key: {"hash": "full2-0000000000000000", "keep": "result"}})
                self.assertEqual(entry["verdict"], "loose")
                self.assertIsNone(entry["hash"])
                self.assertEqual(entry["contract"], "requires: Unit\nensures: None")
                self.assertTrue(entry["hash_error"] and "\n" not in entry["hash_error"])
                keep_mock.assert_not_called()


class TypesAndFiles(unittest.TestCase):
    def test_parameters_without_a_name(self):
        source = "pub fn f(_: u8, _: bool, _2: u8, x: u8) -> u8 ensures { result ≤ x } { 0 }"
        f, = c.read_functions(source)
        self.assertEqual((f.params, f.skip), ([("_", "u8"), ("_3", "bool"), ("_2", "u8"), ("x", "u8")], None))
        # No contract and no body can speak of `_`, so the bodies that show two results only look at the others.
        f.file, seen = "lib.rt", []
        pair = {"inputs": {"_": 1, "_3": "true", "_2": 2, "x": 3}, "r": 0, "s": 1}
        with tempfile.TemporaryDirectory() as folder:
            def copy_of(crate_dir, tag=""):
                copy = Path(folder) / f"copy{len(seen)}"
                for part in ("src", "proofs"):
                    (copy / part).mkdir(parents=True)
                (copy / "src/lib.rt").write_text(source)
                return copy
            def build(copy, target, timeout=0):
                seen.append((copy / "src/lib.rt").read_text())
                return True, "", 0
            with patch.object(c, "make_copy", copy_of), patch.object(c, "build", build), patch.object(c, "EVIDENCE", Path(folder)):
                c.build_witness(c.HERE / "cases/bigger_weak", "demo", None, f, pair, lambda _: None)
        self.assertEqual([text.count("{ if _2 == 2 && x == 3 { return " + n + "; } 0 }") for text, n in zip(seen, "01")], [1, 1])

    def test_attributes_on_a_parameter(self):
        f, g = c.read_functions("pub fn f(#[allow(unused_variables)] x: u8, #[expect(unused_mut)] mut y: u8) -> u8 ensures { result ≤ y } { 0 } "
                                "pub fn g(#[cfg(more)] x: u8, y: u8) -> u8 ensures { result ≤ y } { 0 }")
        self.assertEqual((f.params, f.skip), ([("x", "u8"), ("y", "u8")], None))
        self.assertEqual(g.skip, "one of its parameters isn't a plain name")   # x can be gone in a real build

    def test_top_level_counts_all_brackets(self):
        source = """
        mod inner { pub struct P { pub a: u8 } pub fn nested() -> u8 ensures { true } { 0 } }
        hide!(pub struct Q { pub a: u8 });
        hide!(pub fn macro_fn() -> u8 ensures { true } { 0 });
        #[attr(pub struct R { pub a: u8 } pub fn attr_fn() -> u8 ensures { true } { 0 })]
        pub struct Good { pub a: u8, pub(crate) b: bool, c: u16 }
        impl Good {
            fn skip_me() { pub fn inner_m(self) -> u8 ensures { true } { 0 } }
            hide!(pub fn macro_m(self) -> u8 ensures { true } { 0 });
            pub fn ok(self) -> u8 ensures { true } { self.a }
        }
        """
        self.assertEqual([list(found) for found in c.read_structs(source)], [["Good"], []])
        fns = c.read_functions(source)
        self.assertEqual([f.name for f in fns], ["Good::ok"])

    def test_struct_fields_must_be_plain_identifiers(self):
        source = """
        pub struct Good { pub a: u8, pub(crate) b: bool, c: u64 }
        pub struct WithAttr { #[cfg(test)] pub a: u8 }
        pub struct PubAttr { pub #[allow(dead_code)] a: u8 }
        pub struct WithGhost { pub ghost a: u8 }
        pub struct RawName { pub r#type: u8 }
        pub struct u8 { pub v: u64 }
        """
        self.assertEqual([list(found) for found in c.read_structs(source)], [["Good"], []])

    def test_the_next_item_is_no_part_of_a_type(self):
        for after in ("ghost { from Rattle.x.specs use room };", "ghost limit: { ℕ } = { 3 };", "ghost fn helper() {}", "impl P {}"):
            with self.subTest(after=after):
                self.assertEqual(c.read_structs("pub struct P { pub a: u8 } " + after), ({"P": [("a", "u8")]}, {}))
        self.assertEqual(c.read_structs("pub struct P(u8) where u8: Copy;"), ({}, {}))

    OWN = """
        #[derive(Clone, Copy)] pub struct Point { pub x: u8, pub y: u8 }
        pub struct Metres(u16);
        #[derive(Clone, Copy)] pub enum Shape { #[default] Dot, Circle(u8), Rect { w: u8, h: u8 } }
        pub struct Line { from: Point, to: Option<Point> }
        """

    def test_types_that_couplet_reads(self):
        for ty, same in (("Option<u8>", None), ("core::option::Option<u8>", "Option<u8>"), ("Result<u8, ()>", None), ("(u8, bool)", None), ("(u8,)", None),
                         ("[u8; 4]", None), ("&[u32]", None), ("Vec<u16>", None), ("Option<(u8, Option<bool>)>", None), ("Point", None), ("Metres", None),
                         ("Shape", None), ("crate::Shape", "Shape"), ("Line", None), ("[Shape; 2]", None), ("( u8 ,bool )", "(u8, bool)"),
                         ("&[bool]", None), ("&[char]", None), ("&[String]", None), ("&[Vec<u8>]", None), ("&[ crate::Point ]", "&[Point]"),
                         ("&[[u8; 4]]", None), ("[[u8; 4]; 2]", None), ("&[(u8, [Shape; 2])]", None), ("&[&[u8]]", None), ("Option<&[Line]>", None)):
            with self.subTest(ty=ty):
                f, = c.read_functions(self.OWN + f"pub fn f(x: {ty}) -> {ty} ensures {{ true }} {{ x }}")
                self.assertIsNone(f.skip)
                self.assertEqual((f.params, f.ret), ([("x", same or ty)], same or ty))

    def test_types_that_couplet_leaves_alone(self):
        for ty in ("Option<f32>", "f64", "&[f32]", "&mut f32", "&()", "&[()]", "Option<&u8>", "&[&u8]", "&&u8", "Option<T>", "Point<u8>", "[u8; 129]", "[u8; N]", "[[u8; N]; 2]",
                   "&[[u8; N]]", "Box<u8>", "Option<Option>", "Result<u8>", "dyn Shape", "Missing"):
            with self.subTest(ty=ty):
                f, = c.read_functions(self.OWN + f"pub fn f(x: {ty}) -> u8 ensures {{ true }} {{ 0 }}")
                self.assertIn("is unsupported", f.skip)
        for hidden in ("pub struct Node { next: Option<Node> }", "pub struct Node { a: T }", "pub struct Node { ghost a: u8 }", "pub struct Node<T> { a: u8 }",
                       "pub struct Node<T>;", "pub enum Node { #[cfg(test)] A, B }", "pub enum Node { A(f32) }", "pub enum Node {}"):
            with self.subTest(hidden=hidden):
                f, = c.read_functions(hidden + " pub fn f(x: Node) -> u8 ensures { true } { 0 }")
                self.assertIn("is unsupported", f.skip)

    def test_built_in_names_with_another_meaning(self):
        for own in ("enum Option { A(u8) }", "enum Other { X } type Option = Other;", "struct Vec { a: u8 }"):
            with self.subTest(own=own):
                f, = c.read_functions(own + " pub fn f(x: Option<u8>) -> Option<u8> ensures { true } { x } struct Z;")
                if "Vec" not in own:
                    self.assertIn("is renamed in this file", f.skip)
                g, = c.read_functions(own + " pub fn g(x: Vec<u8>) -> u8 ensures { true } { 0 }")
                self.assertEqual("Vec is renamed in this file" == g.skip, "Vec" in own)

    def test_values_in_every_language(self):
        c.read_functions(self.OWN)
        for ty, value, antt, rust, said in (
                ("Option<u8>", ["Some", 3], "Some (3)", "Some(3)", {"Some": [3]}), ("Option<u8>", ["None"], "None", "None", {"None": []}),
                ("Result<u8, ()>", ["Err", {}], "Err (tt)", "Err(())", {"Err": [[]]}), ("(u8, bool)", {"0": 1, "1": "true"}, "(1, true)", "(1, true)", [1, "true"]),
                ("[u8; 2]", [1, 2], "1 ∷ 2 ∷ []", "[1, 2]", [1, 2]), ("&[u16]", [1], "record { now = 1 ∷ [] }", "&[1]", [1]),
                ("Point", {"x": 1, "y": 2}, "record {x = 1; y = 2}", "Point { x: 1, y: 2 }", {"x": 1, "y": 2}),
                ("Metres", {"field-0": 7}, "record {field-0 = 7}", "Metres(7)", [7]),
                ("Shape", ["Rect", 1, 2], "Shape.Rect (1) (2)", "Shape::Rect { w: 1, h: 2 }", {"Rect": [1, 2]})):
            with self.subTest(ty=ty, value=value), patch.dict(c.STRUCT_NAMES, {}, clear=True):
                self.assertEqual(c.Ty(ty).literal(value).replace("{ ", "{").replace(" }", "}"), antt.replace("{ ", "{").replace(" }", "}"))
                self.assertEqual(c.Ty(ty).rust_literal(value), rust)
                self.assertEqual(c.json_value(value), said)
                self.assertTrue(c.fits(ty, value))
                self.assertIn(value, [value, *c.Ty(ty).samples()])
        self.assertFalse(c.is_value("Option<u8>", 3) or c.is_value("[u8; 2]", 3))   # a saved attempt takes neither yet

    def test_values_that_antt_prints(self):
        c.read_functions(self.OWN)
        for ty, text, value in (("Option<u8>", "Some 5", ["Some", 5]), ("Option<Option<u8>>", "Some (Some 5)", ["Some", ["Some", 5]]), ("Option<u8>", "None", ["None"]),
                                ("Shape", "Shape.Rect 1 2", ["Rect", 1, 2]), ("Shape", "types.shapes-Shape.Dot", ["Dot"]), ("(u8, bool)", "(1, true)", {"0": 1, "1": "true"}),
                                ("Vec<u8>", "1 ∷ 2 ∷ []", [1, 2]), ("Point", "record {x = 1; y = 2}", {"x": 1, "y": 2}), ("Result<u8, ()>", "Err tt", ["Err", {}]),
                                # Brackets around the first item of a list, around the whole list, and around a tuple.
                                ("Vec<bool>", "(true) ∷ (false) ∷ []", ["true", "false"]), ("Vec<bool>", "((true) ∷ (false) ∷ [])", ["true", "false"]),
                                ("Vec<Option<u8>>", "(Some 5) ∷ []", [["Some", 5]]), ("Vec<(u8, bool)>", "((1, true) ∷ [])", [{"0": 1, "1": "true"}]),
                                ("Option<Vec<bool>>", "Some ((true) ∷ [])", ["Some", ["true"]]), ("Vec<Vec<bool>>", "((true) ∷ []) ∷ [] ∷ []", [["true"], []]),
                                ("Vec<Vec<u8>>", "[] ∷ (1 ∷ []) ∷ []", [[], [1]]), ("(Vec<u8>, u8)", "([], 2)", {"0": [], "1": 2}),
                                ("(u8,)", "(5)", {"0": 5}), ("(u8,)", "5", {"0": 5}), ("((bool,), u8)", "(true, 5)", {"0": {"0": "true"}, "1": 5}), ("Option<(u8,)>", "Some 5", ["Some", {"0": 5}]),
                                ("(u8, bool)", "((1, true))", {"0": 1, "1": "true"}), ("((u8, bool), u8)", "((1, true), (2))", {"0": {"0": 1, "1": "true"}, "1": 2})):
            with self.subTest(ty=ty, text=text):
                self.assertEqual(c.read_value(text, ty), value)
        for ty, text in (("Option<u8>", "Some"), ("Option<u8>", "5"), ("Option<u8>", "Some x"), ("Shape", "Hexagon"), ("Point", "record {x = 1}"), ("u8", "1 2"),
                         ("Vec<u8>", "1 ∷ "), ("(u8, bool)", "(1"), ("u8", ""), ("Vec<bool>", "((true) ∷ []"), ("Vec<bool>", "(true)"), ("(u8, bool)", "((1), (true)")):
            with self.subTest(ty=ty, text=text):
                self.assertIsNone(c.read_value(text, ty))
        # omega prints a number without quotes, and the sentence ends right after it.
        self.assertEqual(c.printed_values("at `in_x` = 5, `length in_s.now` = 3. It read `in_y` = `Some 5`, `in_z` = `1 ∷ …`"),
                         {"in_x": "5", "length in_s.now": "3", "in_y": "Some 5"})

    def test_one_lemma_line_for_each_case(self):
        c.read_functions(self.OWN)
        f = c.Function("f", [("x", "Option<u8>"), ("s", "Shape")], "(bool, Option<u8>)", "", True, False, 0)
        rows, results = c.split_function(f)
        self.assertEqual([texts for texts, _ in rows][:4], [["None", "Shape.Dot"], ["None", "(Shape.Circle in_s-0)"], ["None", "(Shape.Rect in_s-0 in_s-1)"],
                                                            ["(Some in_x-0)", "Shape.Dot"]])
        self.assertEqual([text for text, _ in results], ["(res_r-0, None)", "(res_r-0, (Some res_r-1-0))"])
        cases = c.contract_cases(f, {})
        lemma = c.every_lemmas(f, cases, "a")["every"]
        self.assertEqual(lemma.count("\ncouplet-everya-f ct cc "), 6)
        # Past the limit nothing is split, and AnTT has to manage by itself.
        self.assertEqual([len(part) for part in c.split_function(f, limit=11)], [1, 1])

    def test_a_type_from_another_file(self):
        root = "mod shapes; mod area; pub struct Square { pub side: u8 } pub fn f(s: shapes::Shape) -> u8 ensures { true } { 0 }"
        shapes = "#[derive(Clone, Copy)] pub enum Shape { Dot, Circle(u8) } pub fn g(q: crate::Square) -> crate::Square ensures { true } { q }"
        area = "use crate::shapes::Shape; pub fn h(s: Shape) -> bool ensures { true } { true }"
        def crate(**files):
            with tempfile.TemporaryDirectory() as folder:
                crate_dir = Path(folder)
                (crate_dir / "src").mkdir()
                (crate_dir / "BUILD.bazel").write_text('load("//bazel:rules.bzl", "rattle_library")\nrattle_library(name = "x")\n')
                for name, text in files.items():
                    (crate_dir / "src" / f"{name}.rt").write_text(text)
                return {f.name.rpartition("::")[2]: f for f in c.read_crate(crate_dir, crate_dir / "src/lib.rt")}
        found = crate(lib=root, shapes=shapes, area=area)
        self.assertEqual({name: f.skip for name, f in found.items()}, dict.fromkeys("fgh"))
        # Rattle checks each type in the file that defines it, since only that file sees private fields.
        self.assertEqual({(str(file), ty) for file, ty in c.type_places(found["h"])}, {("shapes.rt", "Shape"), ("shapes.rt", "u8"), ("area.rt", "bool")})
        self.assertEqual(c.seen_from(found["f"].file, "return Shape::Circle(3);"), "return crate::shapes::Shape::Circle(3);")
        self.assertEqual(c.seen_from(found["g"].file, "return Shape::Dot;"), "return Shape::Dot;")
        # Rattle's own names: a submodule's type has the module in front, and a root type that shares its name with a case says so.
        self.assertEqual((c.Ty("Shape").antt, c.Ty("Square").antt), ("shapes-Shape", "Square"))
        crate(lib=root.replace("Square", "Dot"), shapes=shapes.replace("Square", "Dot"), area=area)
        self.assertEqual(c.Ty("Dot").antt, "Dot-Type")
        # Couplet looks types up by name, so a name that two files define stays out.
        for files in (dict(lib=root + " mod other;", area=area, other="pub enum Shape { Dot }"), dict(lib=root, area=area + " mod inner { pub enum Shape { Dot } }")):
            twice = crate(shapes=shapes, **files)
            self.assertEqual({name for name, f in twice.items() if f.skip}, set("fh"))

    def test_a_body_uses_up_what_cannot_be_dropped(self):
        c.read_functions(self.OWN)
        self.assertEqual([c.can_drop(ty) for ty in ("u8", "Point", "Metres", "Option<Metres>", "Vec<Point>", "Line")], [True, True, False, False, True, False])
        self.assertEqual(c.used_up("x", "Point"), "")
        self.assertEqual(c.used_up("x", "Option<Metres>"), "match x { None => {  }, Some(q0_0) => { match q0_0 { Metres(_) => {  } } } }")

    def test_a_body_looks_into_values_inside_others(self):
        # A pattern has no `&` in it, because it looks through references by itself. It can't look into a Vec or a text, so each of those
        # inside another value gets a name, and then a test of its own. An owned one gets a `&` first: a trait of the crate can have an `as_slice(self)`.
        c.read_functions("pub struct Bag { pub items: Vec<u8>, pub on: bool } #[derive(Clone, Copy)] pub struct Pair { pub a: u8, pub b: u8 } pub struct Kept { pub a: u8 }")
        for ty, value, refs, text in (
                ("&[&[u8]]", [[1], []], {}, "if let [[1], []] = x { return 1; }"), ("&[Pair]", [{"a": 1, "b": 2}], {}, "if let [Pair { a: 1, b: 2 }] = x { return 1; }"),
                ("&[Kept]", [{"a": 1}], {}, "if let [Kept { a: 1 }] = &x { return 1; }"), ("Option<&[u8]>", ["Some", []], {}, "if let Some([]) = x { return 1; }"),
                ("Vec<bool>", ["true"], {"x": "&"}, "if let [true] = x.as_slice() { return 1; }"), ("String", [97], {"x": "&"}, "if let [97] = x.as_bytes() { return 1; }"),
                ("Option<u8>", ["None"], {"x": "&"}, "if let None = *x { return 1; }"),
                ("Option<Vec<u8>>", ["Some", [1, 2]], {}, "if let Some(couplet_0) = &x { if let [1, 2] = couplet_0.as_slice() { return 1; } }"),
                ("Option<Vec<u8>>", ["Some", []], {"x": "&"}, "if let Some(couplet_0) = &*x { if let [] = couplet_0.as_slice() { return 1; } }"),
                ("Bag", {"items": [7], "on": "true"}, {}, "if let Bag { items: couplet_0, on: true } = &x { if let [7] = couplet_0.as_slice() { match x { Bag { items: _, on: _ } => {  } } return 1; } }"),
                ("&[&str]", [[97], []], {}, "if let [couplet_0, couplet_1] = &x { if let [97] = couplet_0.as_bytes() { if let [] = couplet_1.as_bytes() { return 1; } } }"),
                ("String", [97], {}, "if let [97] = (&x).as_bytes() { return 1; }"), ("&str", [97], {}, "if let [97] = x.as_bytes() { return 1; }"),
                ("Vec<Vec<Vec<u8>>>", [[[1], []], [[2]]], {}, "if let [couplet_0, couplet_1] = (&x).as_slice() { if let [couplet_3, couplet_4] = couplet_0.as_slice() { "
                 "if let [1] = couplet_3.as_slice() { if let [] = couplet_4.as_slice() { if let [couplet_2] = couplet_1.as_slice() { if let [2] = couplet_2.as_slice() { return 1; } } } } } }")):
            with self.subTest(ty=ty, value=value, refs=refs):
                f = c.Function("f", [("x", ty)], "u8", "", True, False, 0)
                f.refs = refs
                self.assertEqual(" ".join(c.witness_body(f, {"inputs": {"x": value}, "r": 1, "s": 2}, "r").split()), " ".join(text.split()))

    def test_a_const_fn_is_read_like_any_other(self):
        rest = "() -> u8 ensures { ⊤ } { 0 } "
        functions = c.read_functions(f"pub const fn a{rest} pub const unsafe fn b{rest} pub unsafe fn c{rest} pub async fn d{rest} pub const fn e() -> u8 {{ 0 }}")
        self.assertEqual({f.name: f.skip for f in functions}, {"a": None, "b": "unsupported unsafe fn", "c": "unsupported unsafe fn", "d": "unsupported async fn", "e": "no ensures"})

    def test_a_type_named_in_a_ghost_block(self):
        # The `use` in there is AnTT's. It brings a name into contracts, and defines nothing in Rust.
        own = "ghost { from Rattle.x.types use Point, Shape };" + self.OWN + "pub fn f(x: Point) -> Shape ensures { true } { Shape::Dot }"
        self.assertIsNone(c.read_functions(own)[0].skip)
        self.assertEqual(c.read_functions("use other::Point;" + own)[0].skip, "the name Point is defined more than once in this file")

    def test_a_lead_from_omega_that_leaves_an_input_out(self):
        f, = c.read_functions(self.OWN + "pub fn f(x: Option<bool>, y: u8, s: Shape) -> u8 ensures { true } { y }")
        pair = c.counterexample("the goal fails at `in_y` = 1, `res_r` = 0, `res_s` = 1", f)
        self.assertEqual(pair, {"inputs": {"x": ["None"], "y": 1, "s": ["Dot"]}, "r": 0, "s": 1})
        self.assertIn("f-ensures ct cc (None) (1) (Shape.Dot) (0)", c.confirm_lemma(f, pair, "Unit", "res_r ≤ in_y", 0))

    def test_a_second_impl_block_for_one_type(self):
        # Rattle numbers a type's impl blocks in each file, and says so in the name of the contract.
        source = """pub struct P { pub x: u8 }
            impl P { pub fn one(self) -> u8 ensures { result ≡ self.x } { self.x } }
            impl Default for P { fn default() -> P { P { x: 0 } } }
            impl P { const N: u8 = 1; }
            impl P { pub fn three(self) -> u8 ensures { result ≡ self.x } { self.x } }"""
        with tempfile.TemporaryDirectory() as folder:
            src = Path(folder) / "src"
            src.mkdir()
            (src / "lib.rt").write_text("pub mod other;\n" + source)
            (src / "other.rt").write_text("use crate::P;\nimpl P { pub fn four(self) -> u8 ensures { result ≡ self.x } { self.x } }")
            found = c.read_crate(Path(folder), src / "lib.rt")
        self.assertEqual([f.cname for f in found], ["impl-P-one", "impl-P-3-three", "other-impl-P-four"])

    def test_generic_impl_is_listed_but_not_proved(self):
        source = """impl<T: Kind<u8>> Trait for Boxed<T> { fn other() {} }
            impl<T: Kind<u8>> Boxed<T> {
                pub fn duplicate(&self) -> Boxed<T> ensures { true } { self }
                pub fn new(x: T) -> Self ensures { true } { Self(x) }
                pub fn update(&mut self) ensures { true } {}
                pub fn size() -> u8 ensures { result ≡ 0 } { 0 }
                fn helper() {}
            }
            impl<T> Boxed<T> where T: Kind<u8> { pub fn last() {} }
            pub fn after() -> u8 ensures { result ≡ 0 } { 0 }"""
        functions = c.read_functions(source, bare=True)
        self.assertEqual([f.name for f in functions],
                         ["Boxed::duplicate", "Boxed::new", "Boxed::update", "Boxed::size", "Boxed::last", "after"])
        self.assertTrue(all("generic impl" in f.skip for f in functions[:-1]))
        self.assertEqual(functions[-2].cname, "impl-Boxed-T-2-last")
        self.assertIsNone(functions[-1].skip)
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "build") as build:
            crate = Path(folder)
            (crate / "src").mkdir()
            (crate / "src/lib.rt").write_text(source.split("pub fn after")[0])
            with patch.object(c, "in_checkout", IN_CHECKOUT), patch.object(c, "WORK", crate / "work"):
                report = c.check_crate(crate, log=lambda _: None)
            build.assert_not_called()
        self.assertEqual(report["unread_public"], 1)  # only the trait method other
        self.assertEqual([f["reason"] for f in report["functions"]], ["unsupported"] * 5)

    def test_generic_blocks_that_share_a_name_or_cannot_be_read(self):
        """Two methods called `Door::state` share one entry, so the other counts as not read. A block that Couplet can't read counts too, and costs `ok` nothing."""
        source = """impl<T> Door<T, Open> { pub fn state(&self) {} }
            impl<T> Door<T, Shut> { pub fn state(&self) {} }
            impl<T> Door<T, Shut> { pub fn shift<F: Tr<{ 1 << 3 }>>(&self) {} }
            pub fn ok(x: u8) {}"""
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "build") as build:
            crate = Path(folder)
            (crate / "src").mkdir()
            (crate / "src/lib.rt").write_text(source)
            with patch.object(c, "in_checkout", IN_CHECKOUT), patch.object(c, "WORK", crate / "work"):
                report = c.check_crate(crate, log=lambda _: None)
            build.assert_not_called()
        self.assertEqual([f["function"] for f in report["functions"]], ["Door::state", "ok"])
        self.assertEqual(report["unread_public"], 2)

    def test_what_rattle_calls_an_impl_block(self):
        """The words in its header, each from its first plain letter or digit on. So two types can share a name, and then the second block gets a number."""
        def called(header):
            text = header.replace("->", "  ")
            name, start = c.impl_head(text, c.IMPL_START.match(text).end())
            self.assertEqual(text[start:], "{ }")
            return name
        for header, name in (("impl P { }", "impl-P"), ("impl _P { }", "impl-P"), ("impl __ { }", "impl"), ("impl Größe { }", "impl-Gr-e"), ("impl crate::a::P { }", "impl-crate-a-P"),
                             ("impl<'a> Ord for P<'a> { }", "impl-Ord-for-P-a"), ("impl<level l, T: Into<Vec<T>>> Buf<l, T> { }", "impl-Buf-T"), ("impl<level l> Buf<l> { }", "impl-Buf"),
                             ("impl From<fn(u8) -> u8> for P as ByHand { }", "impl-From-fn-u8-u8-for-P-as-ByHand"), ("impl Buf<{ 4 }> where P: Copy { }", "impl-Buf-4"),
                             ("impl Buf<{ 8 / 2 }, 3> { }", "impl-Buf-8"), ("impl Fits for [u8; { 2 }] { }", "impl-Fits-for-u8-2")):
            with self.subTest(header=header):
                self.assertEqual(called(header), name)
        self.assertIsNone(c.impl_head("impl Trait for P;", 5))
        for clause, later in (("l >= 1", "1 < 2"), ("l <= 4", "2 > 1")):   # neither sign is a bracket, so none further on closes it
            with self.subTest(clause=clause):
                found = c.read_functions(f"impl<level l> Copy for Wrap<l> where {clause} {{}} pub fn same(x: u8) -> u8 ensures {{ result ≡ x }} {{ x }}\n"
                                         f"pub const SMALL: u8 = if {later} {{ 1 }} else {{ 2 }}; pub fn last(x: u8) -> u8 ensures {{ result ≡ x }} {{ x }}")
                self.assertEqual([f.name for f in found], ["same", "last"])
        taken = {}
        self.assertEqual([c.block_name(name, taken) for name in ("impl-P", "impl-P-2", "impl-P", "impl-P", "impl-P-2", "impl", "impl")],
                         ["impl-P", "impl-P-2", "impl-P-3", "impl-P-4", "impl-P-2-2", "impl", ""])

    def test_two_types_with_one_name_for_their_blocks(self):
        rest = "(self) -> u8 ensures { ⊤ } { 0 } }"
        found = c.read_functions(f"pub struct _Buf {{ pub x: u8 }} pub struct Buf {{ pub x: u8 }} impl _Buf {{ pub fn a{rest} impl Buf {{ pub fn b{rest} "
                                 f"impl Clone for Buf {{ fn clone(&self) -> Buf {{ *self }} }} impl<'a> Buf {{ }} impl _Buf {{ pub fn c{rest}")
        self.assertEqual([(f.name, f.cname, f.skip) for f in found], [("_Buf::a", "impl-Buf-a", None), ("Buf::b", "impl-Buf-2-b", None), ("_Buf::c", "impl-Buf-4-c", None)])
        # Without a letter in the header, Rattle takes another kind of name for the second one.
        found = c.read_functions(f"pub struct __ {{ pub x: u8 }} impl __ {{ pub fn a{rest} impl __ {{ pub fn b{rest} pub fn f(x: u8) -> u8 ensures {{ ⊤ }} {{ 0 }}")
        self.assertEqual([(f.name, f.skip) for f in found if f.name != "f"], [("__::a", "Couplet can't tell what Rattle calls this `impl __`"), ("__::b", "Couplet can't tell what Rattle calls this `impl __`")])
        self.assertIsNone(found[-1].skip)

    def without(self, source, *missing):
        """What a check says about each function of this crate if AnTT doesn't have the names `missing`, and what it asked: [(the proof file, src/lib.rt)]."""
        builds = []

        def build(copy, target, timeout):
            text = (copy / "proofs/Couplet.antt").read_text()
            builds.append((text, (copy / "src/lib.rt").read_text()))
            says = []
            for n, line in enumerate(text.split("\n"), 1):
                if line.startswith("from ") and (gone := [name for name in re.split(r"[ ,]+", line) if name in missing]):
                    there = [name for name in re.split(r"[ ,]+", line)[3:] if name not in missing]
                    like = lambda name: next((f" (did you mean `{one}`?)" for one in there if one.rpartition("-")[2] == name.rpartition("-")[2]), "")
                    rest = f". Further on in this line, not found: {', '.join(f'`{name}`{like(name)}' for name in gone[1:])}" if gone[1:] else ""
                    says.append(f"error: module `{line.split()[1]}` has no `{gone[0]}` that can be named from here{like(gone[0]) or ' (names in it that begin alike: `a`, `b`)'}{rest}\n --> Couplet.antt:{n}:1\n")
            if "\ncouplet-probe" in text:
                says.append(errors(text, "couplet-probe").replace("refused", "computed as far as they go, the two types are `⊥` (expected) and `Unit` (found)").rpartition("found")[0])
            elif re.search(r"^pub couplet-(?:impossible|vacuous|confirm)", text, re.M):
                says.append(errors(text, ("pub couplet-impossible", "pub couplet-vacuous", "pub couplet-confirm")).rpartition("found")[0])
            output = "".join(says)
            return not says, output + f"found {output.count(' --> ')} errors" * bool(says), 0

        with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder) / "work"), patch.object(c, "ROOT", Path(folder)), patch.object(c, "build", build):
            (src := Path(folder) / "demo/src").mkdir(parents=True)
            (src.parent / "BUILD.bazel").write_text(build_file("rattle_library", "demo"))
            (src / "lib.rt").write_text(source)
            report = c.check_crate(src.parent, witness=False, log=lambda _: None)
        return {e["function"]: (e["verdict"], e.get("why")) for e in report["functions"]}, builds

    def test_rattle_has_to_confirm_the_name_of_a_block(self):
        """A macro in one block, or a word in its header that Couplet doesn't see, can change which one gets the number. Then Couplet would look at the contract of
        another method. So in the copy each block has a function of Couplet's in it, and AnTT has to know that one by the block's name."""
        rest = "(x: u8) -> u8 ensures { result ≡ x } { x }"
        source = f"pub struct Buf; pub struct _Buf;\nimpl Buf {{ size!(); pub fn a{rest} pub fn b{rest} }}\nimpl _Buf {{\n    pub fn a{rest}\n}}\nimpl Buf {{ }}\npub fn c{rest}\n"
        says, builds = self.without(source)
        self.assertEqual(says, dict.fromkeys(("Buf::a", "Buf::b", "_Buf::a", "c"), ("tight", None)))
        for text, rust in (builds[0], builds[1], builds[-1]):   # first of all, with the questions, and with the winning proofs
            self.assertIn("\nfrom Rattle.demo.crate.contracts use impl-Buf-couplet_block_1-ensures\n", text)
            self.assertIn("\nfrom Rattle.demo.crate.contracts use impl-Buf-2-couplet_block_0-ensures\n", text)
            self.assertIn(f"pub fn b{rest}  fn couplet_block_1() {{}} }}\nimpl _Buf {{\n    pub fn a{rest}\n fn couplet_block_0() {{}} }}\nimpl Buf {{ }}\n", rust)   # and no line moves
        for missing, gone in ((("impl-Buf-couplet_block_1-ensures",), ("Buf::a", "Buf::b")), (("impl-Buf-2-couplet_block_0-ensures",), ("_Buf::a",)),
                              (("impl-Buf-couplet_block_1-ensures", "impl-Buf-2-couplet_block_0-ensures"), ("Buf::a", "Buf::b", "_Buf::a"))):
            with self.subTest(missing=missing):
                says, builds = self.without(source, *missing)
                self.assertEqual({name for name, (verdict, _) in says.items() if verdict != "tight"}, set(gone))
                if "_Buf::a" in gone:
                    self.assertEqual(says["_Buf::a"][1], "not checked: Rattle doesn't call its contract impl-Buf-2-a, and Couplet can't tell which one it is")
                self.assertFalse(any(name in builds[-1][0] for name in missing))

    def test_a_contract_with_another_name(self):
        """If an item above has a function's name too, Rattle calls the function `item-2::size`. That's no reason to give up on the others."""
        source = "pub struct size { pub n: u8 } pub fn size(x: u8) -> u8 ensures { result ≡ x } { x } pub fn alone(x: u8) -> u8 ensures { result ≡ x } { x }"
        for missing in (("size-ensures", "size-requires"), ("alone-ensures", "alone-requires", "size-ensures", "size-requires")):
            with self.subTest(missing=missing):
                says, builds = self.without(source, *missing)
                self.assertEqual(["couplet-probe" in text for text, _ in builds[:3]], [True, len(missing) == 2, False][:len(builds[:3])])   # AnTT names all of them at once
                self.assertEqual(says["size"], ("unknown", "not checked: Rattle doesn't call its contract size, and Couplet can't tell which one it is"))
                self.assertEqual(says["alone"][0], "tight" if len(missing) == 2 else "unknown")

    def test_a_function_with_the_name_of_a_type(self):
        with tempfile.TemporaryDirectory() as folder:
            (src := Path(folder) / "src").mkdir()
            (src / "lib.rt").write_text("pub mod other; pub fn size(x: u8) -> u8 ensures { ⊤ } { x }")
            (src / "other.rt").write_text("pub struct size(u8); pub fn f(x: size) -> u8 ensures { ⊤ } { 0 }")
            found = c.read_crate(Path(folder), src / "lib.rt")
            c.write_type_checks(Path(folder), found, {})
            self.assertRegex((src / "lib.rt").read_text(), r"let _f: fn\(u8\) -> u8 = self::size; }\n$")   # and not `crate::other::size`

    def test_a_name_that_is_one_of_rusts_own_words(self):
        f, g = c.read_functions("#[total] pub fn r#match(x: u8) -> u8 ensures { ⊤ } { x } pub fn r(x: u8) -> u8 ensures { ⊤ } { x }")
        self.assertEqual([(f.name, f.skip, f.total), (g.name, g.skip, g.total)], [("r#match", "its name is one of Rust's own words", True), ("r", None, False)])

    def test_what_a_function_is_generic_over(self):
        for given, why in (("const N: usize", "generic over a number"), ("level l, const N: usize", "generic over a number"), ("T: Copy, const N: usize", "generic over a type (its contract takes the type and its trait members)"),
                           ("level l", None), ("'a", None)):
            with self.subTest(given=given):
                f, = c.read_functions(f"pub fn f<{given}>(x: u8) -> u8 ensures {{ ⊤ }} {{ x }}")
                self.assertEqual(f.skip, why)

    def test_every_way_to_write_total(self):
        for marks, total in (("#[total]\n", True), ("#[total] ", True), ("#[total] #[inline]\n", True), ("#[inline]\n#[total]\n", True), ("#[total]\n// why\n#[inline]\n", True), ("#[total]\n/// Twice.\n#[inline]\n", True),
                             ("#[total]\n#[allow(\n    unused,\n)]\n", True), ("#[ total ]\n", True), ("# [total]\n", True), ("", False), ("// #[total]\n", False), ("#[doc = \"#[total]\"]\n", False),
                             ("#[total] fn g() {} ", False), ("#[total]\nconst N: u8 = 3; ", False), ("#[inline(total)]\n", False), ("#![total]\n", False)):   # the last one is for the whole crate, see `total_on_top`
            with self.subTest(marks=marks):
                f, = [f for f in c.read_functions(f"{marks}pub fn f(x: u8) -> u8 ensures {{ ⊤ }} {{ x }}") if f.name == "f"]
                self.assertEqual(f.total, total)

    def test_a_type_with_no_end_in_sight(self):
        deep = lambda n: "Option<" * n + "u8" + ">" * n
        f, = c.read_functions(f"pub fn f(x: {deep(3000)}) -> u8 ensures {{ ⊤ }} {{ 0 }}")
        self.assertRegex(f.skip, r"^parameter x: (Option<)+\w* …$")
        self.assertLess(len(f.skip), 310)
        self.assertEqual(c.read_type(deep(60), set()), deep(60))
        for ty in ("(" * 200 + "u8" + ",)" * 200, "&" * 200 + "u8", "[" * 200 + "u8" + "; 2]" * 200):
            self.assertIsNone(c.read_type(ty, set()))

    def test_words_that_antt_keeps_for_itself(self):
        c.read_functions("pub struct Packet { data: u8, open: u8, size: u8 } pub enum Token { Type, Data(u8) } pub struct Type { a: u8 }")
        self.assertEqual((list(c.STRUCTS), list(c.ENUMS)), (["Packet"], ["Token"]))
        packet, token, value = c.Ty("Packet"), c.Ty("Token"), {"data": 1, "open": 2, "size": 3}
        lemmas = c.Lemmas("crate", [])
        lemmas.add("k", f"a : b.data ≡ {packet.literal(value)} × c ≡ {token.literal(['Type'])} → database ≡ x.data-y")
        self.assertEqual(lemmas.texts["k"], "a : b.«data» ≡ record { «data» = 1; «open» = 2; size = 3 } × c ≡ Token.«Type» → database ≡ x.data-y")
        self.assertEqual(c.read_value("record {«data» = 1; «open» = 2; size = 3}", "Packet"), value)
        printed = c.printed_values("at `res_r.data` = `1`, `res_r.open` = `2`, `res_r.size` = `3`, `res_t` = `«Type»`")
        self.assertEqual((c.value_of(printed, "res_r", "Packet"), c.value_of(printed, "res_t", "Token")), (value, ["Type"]))

    def test_a_field_that_starts_with_an_underscore(self):
        f, = c.read_functions("pub struct Head { pub _pad: u8, pub size: u8 } pub fn f(h: Head) -> u8 ensures { result ≡ h.size } { h.size }")
        self.assertIsNone(f.skip)
        self.assertEqual(c.read_structs("pub struct Head { pub _pad: u8, pub size: u8 }")[0], {"Head": [("_pad", "u8"), ("size", "u8")]})

    def test_blanks_of_other_types(self):
        f, = c.read_functions("pub fn f(_: Option<u8>, _: (u8, bool), #[allow(unused_mut)] mut x: Option<u8>) -> u8 ensures { result ≡ 3 } { 3 }")
        self.assertEqual((f.params, f.skip), ([("_", "Option<u8>"), ("_2", "(u8, bool)"), ("x", "Option<u8>")], None))

    def test_a_type_can_be_too_big(self):
        own = "".join(f"#[derive(Clone, Copy)] pub struct L{n} {{ pub a: L{n - 1}, pub b: L{n - 1} }} " for n in range(1, 60))
        types = ("L8", "L9", "L59", "[[u8; 32]; 16]", "[[u8; 32]; 17]", "Vec<[u8; 96]>", "(L8, bool)")
        source = "#[derive(Clone, Copy)] pub struct L0 { pub a: u8, pub b: u8 } " + own + \
            "".join(f"pub fn f{i}(x: {ty}) -> u8 ensures {{ result ≡ 0 }} {{ 0 }} " for i, ty in enumerate(types))
        self.assertEqual([c.how_many_numbers(ty, 512) for ty in ("i32", "[i8; 4]", "[[i32; 32]; 9]", "(Option<i64>, u8)")], [1, 4, 288, 2])
        big = "a {} holds more than 512 numbers".format
        self.assertEqual([f.skip for f in c.read_functions(source)], [None, big("L9"), big("L59"), None, big("[[u8; 32]; 17]"), None, big("(L8, bool)")])

    def test_own_types_with_a_name_that_lemmas_use(self):
        source = "pub struct List { pub a: u8 } pub enum Bool { On, Off } #[repr(C, align(8192))] pub struct Wide { pub a: u8 } " \
                 "#[repr(align(64))] pub struct Line { pub a: u8 }" + \
            "".join(f" pub fn f{i}(x: {ty}) -> u8 ensures {{ result ≡ 0 }} {{ 0 }}" for i, ty in enumerate(("List", "Bool", "Wide", "Line", "u8")))
        self.assertEqual([bool(f.skip) for f in c.read_functions(source)], [True, True, True, False, False])   # the rest of the crate goes on

    def test_every_case_of_an_enum_is_tried(self):
        months = ", ".join(f"M{n}" for n in range(1, 13))
        f, g = c.read_functions(f"pub enum Month {{ {months} }} pub fn f(m: Month) -> u8 ensures {{ true }} {{ 0 }} "
                                "pub fn g(x: u8, m: Month) -> u8 ensures { true } { 0 }")
        for fn in (f, g):
            self.assertEqual({at["m"][0] for at in c.sample_inputs(fn)}, {f"M{n}" for n in range(1, 13)})
        # In a proof with a line for each case, the refused line says which one it is, also when AnTT names no value.
        cases = c.contract_cases(f, {})
        block = "error: `grind` found no proof\n 12 | couplet-everya-f ct cc Month.M12 hq hno = grind (hno 3)"
        self.assertEqual(c.named_input(f, block, cases), {"m": ["M12"]})
        self.assertIsNone(c.named_input(f, "error: `grind` found no proof", cases))

    def test_few_inputs_are_all_tried(self):
        own = "pub struct Flags { pub a: bool, pub b: bool, pub c: bool, pub d: bool } pub enum Mode { Off, On(bool, bool) } "
        types = {"x: [bool; 2]": 4, "x: Flags": 16, "x: Mode, y: Flags": 80, "x: Mode, y: [bool; 3]": 40, "x: Option<Option<bool>>, y: ()": 4,
                 "x: [bool; 7]": 128, "": 1, "x: Result<bool, u8>": 258}
        functions = c.read_functions(own + "".join(f"pub fn f{i}({args}) -> u8 ensures {{ true }} {{ 0 }} " for i, args in enumerate(types)))
        for f, all_of_them in zip(functions, types.values()):
            tried = c.sample_inputs(f)
            self.assertEqual(len({str(sorted(at.items())) for at in tried}), len(tried))
            self.assertEqual((f.name, len(tried) == all_of_them), (f.name, all_of_them <= 64))

    def test_a_guess_has_items_of_the_right_type(self):
        f, = c.read_functions("pub fn f(x: u8) -> [bool; 2] ensures { length result ≡ 2 } { loop {} }")
        case, = c.contract_cases(f, {("probe-req", "f"): "Unit", ("probe-ens", "f"): "length res_r ≡ 2"})
        self.assertEqual(c.answers_to_suggest(f, case), ["((false) ∷ (false) ∷ [])"])

    def test_how_long_a_real_list_can_be(self):
        source = "pub struct Pair { pub lo: u8, pub hi: u32 } "
        def asked(args, ret, short=False, bits=64):
            f, = c.read_functions(source + f"pub fn f({args}) -> {ret} ensures {{ true }} {{ loop {{}} }}")
            f.usize_bits = bits
            return c.every_lemmas(f, c.contract_cases(f, {}), "a", "", short)["every"].split("\n")[0]
        # The items take up less than 2^63 bytes together. So the longest list of u8 has no copy as a list of u64.
        self.assertIn(" → 2 * length in_x.now < 18446744073709551616 → ", asked("x: &[u8]", "Vec<u64>"))
        self.assertIn("(res_r : List (ℕ)) → 16 * length res_r < 18446744073709551616 → ", asked("x: &[u8]", "Vec<u64>"))
        self.assertIn(" → 4 * length res_r < 2 ^ usize_bits → ", asked("x: u8", "Vec<u16>", bits=32))
        # Rust doesn't say how big a struct is. So the most that fit is one more variable, the same one for both lists.
        text = asked("x: Vec<Pair>", "Vec<Pair>")
        self.assertIn("(most-0 : ℕ) → 10 * most-0 < 18446744073709551616 → 18446744073709551616 ≤ ", text)
        self.assertEqual((text.count("length in_x ≤ most-0 → "), text.count("length res_r ≤ most-0 → ")), (1, 1))
        self.assertIn(" → 8 * most-0 < 2 ^ usize_bits → ", asked("x: Vec<usize>", "u8", bits=32))
        self.assertIn(" → 16 * length in_x < 18446744073709551616 → ", asked("x: Vec<usize>", "u8"))
        self.assertNotIn("1000000", text)
        self.assertEqual(asked("x: Vec<u8>", "Vec<u8>", short=True).count(" ≤ 1000000 → "), 1)   # only the input has to be short
        self.assertEqual([c.bytes_of(ty)[0] for ty in ("bool", "u64", "[u16; 5]", "(u8, u32)", "Option<u64>", "Result<u8, [u8; 9]>", "usize", "()")],
                         [1, 8, 10, 5, 8, 9, 4, 0])

    def test_two_equal_values_are_no_pair(self):
        # An array of no items has one value. Trying it twice as two results stopped the whole crate.
        for own, ret in [("", "(u8, [u8; 0])"), ("", "[u8; 0]"), ("pub struct Mark { a: u8, b: [u8; 0] }", "Mark"),
                         ("pub enum Kind { One(u8, [u8; 0]) }", "Kind"), ("", "([bool; 1], [u8; 0])")]:
            f, = c.read_functions(own + " pub fn f(x: u8) -> " + ret + " ensures { true } { loop {} }")
            pairs = c.plain_pairs(f, "", [])
            with self.subTest(ret=ret):
                self.assertEqual((f.skip, bool(pairs)), (None, ret != "[u8; 0]"))
                self.assertTrue(all(pair["r"] != pair["s"] for pair in pairs))

    def test_too_many_cases_to_list(self):
        # 2 ^ 60 cases: listing them would never end. Couplet asks once for all of them.
        fields = ", ".join(f"f{n}: Option<u8>" for n in range(60))
        f, = c.read_functions(f"pub struct Setup {{ {fields} }} pub fn f(x: Option<u8>, setup: Setup) -> Setup ensures {{ true }} {{ loop {{}} }}")
        (row,), result = c.split_function(f)
        self.assertEqual((f.skip, row[0], len(result)), (None, ["in_x", "in_setup"], 1))

    def test_the_longest_real_list_breaks_no_rule(self):
        # One wrong rule about lists is enough to prove anything. An item can also take up no bytes at all.
        for bits in (64, 32):
            sizes = {"[u8; 0]": 0, "[[bool; 0]; 5]": 0, "()": 0, "u8": 1, "[u16; 3]": 6, "(u8, u32)": 8, "Option<u8>": 2,
                     "usize": bits // 8, "Vec<u8>": 3 * bits // 8}
            for item, size in sizes.items():
                f, = c.read_functions(f"pub fn f(v: Vec<{item}>) -> bool ensures {{ true }} {{ loop {{}} }}")
                f.usize_bits = bits
                lemma = c.every_lemmas(f, c.contract_cases(f, {}), "a")["every"].split("\n")[0]
                longest = str((2 ** (bits - 1) - 1) // size if size else 2 ** bits - 1)
                rules = [rule for rule in lemma.split(" → ") if re.search("[<≤]", rule) and "item" not in rule]
                self.assertTrue(rules)
                for rule in rules:
                    as_python = re.sub("most-0|length in_v", longest, rule).replace("2 ^ usize_bits", str(2 ** bits)).replace("≤", "<=")
                    self.assertTrue(eval(as_python), f"{item}, {bits} bits: {rule}")

    def test_a_list_that_gets_longer(self):
        # Pushing to the longest list there can be has no result. That says nothing about the lists people have.
        both = ("-short", "-roomy")
        def ask(told, fine, ret="Vec<u32>", total=False, counts=True):
            f, asked = c.Function("push", [("v", "Vec<u32>"), ("x", "u32")], ret, "#[total]" * total, True, False, 0), set()
            f.gives_result = total and counts
            def run_all(lemmas, label):
                asked.update(key[3] for key in lemmas.texts if key[0] == "every")
                return {key: [told] for key in lemmas.texts if not (key[0] == "answer" or key[0] == "every" and key[3] in fine)}, None
            place = ("push", 0)
            every = c.settle_inputs({place: (f, {"v": [], "x": 0}, True)}, {"push": ""}, {place: []},
                                    {"push": ("Unit", "Path (List ℕ) res_r (in_x ∷ in_v)", None)}, lambda: c.Lemmas("demo", [f]), run_all)[2]
            return [(key[3], a["short"]) for a in every.values() for key in a["proofs"]], asked
        far = "it fails at `length in_v` = `2305843009213693951`"
        self.assertEqual(ask(far, both), ([("-short", True), ("-roomy", True)], {"", *both}))
        # Nothing may pass at some longer list for another reason. So AnTT also has to say yes about every list, and there the
        # result may be as long as it likes.
        self.assertEqual([ask(far, fine)[0] for fine in (["-short"], ["-roomy"], [])], [[], [], []])
        self.assertEqual(ask("it fails at `length in_v` = `97`", both), ([], {""}))   # a list that a computer can hold
        self.assertEqual(ask(far, both, ret="u64"), ([], {""}))   # a number doesn't get longer
        # For a total function there is Rattle's proof, if that counts.
        self.assertEqual(ask(far, both, ret="u64", total=True), ([("-short", True)], {"", "-short"}))
        self.assertEqual(ask(far, both, ret="u64", total=True, counts=False), ([], {""}))
        self.assertEqual(ask(far, ["-short"], total=True, counts=False), ([], {"", *both}))
        f, = c.read_functions("pub fn f(v: Vec<u8>) -> (Vec<u8>, [u8; 2]) ensures { true } { loop {} }")
        f.usize_bits = 64
        roomy, usual = [c.every_lemmas(f, c.contract_cases(f, {}), "a", roomy=roomy)["every"].split("\n")[0] for roomy in (True, False)]
        self.assertEqual(usual.replace("2 * length res_r.0 < 18446744073709551616 → ", ""), roomy)
        self.assertIn("length res_r.1 ≡ 2 → ", roomy)
        self.assertIn("2 * length in_v < 18446744073709551616 → ", roomy)
        entry = {"verdict": "tight", "strategy": "grind", "existence": "a result exists for every allowed input" + c.SHORT_LISTS}
        self.assertEqual(c.detail_of(entry), "exact equality proved by grind; a result exists with lists of up to a million items, longer ones weren't checked")

    def test_types_that_need_a_proof_for_every_input(self):
        # Couplet tries a few inputs. That says enough about numbers to go on, with a note. About a list of anything it doesn't.
        source = "pub struct Pair { pub lo: u8, pub on: bool } pub struct Deep { pub p: Pair } pub enum Dir { Up, Down } "
        for signature, first in (("x: u8, y: usize) -> bool", True), ("s: &[u8], at: usize) -> &[u8]", True), ("p: Pair) -> Pair", True),
                                 ("d: Deep) -> u8", False), ("x: u8) -> Option<u8>", False), ("v: Vec<u8>) -> u8", False), ("s: &[u16]) -> u8", False),
                                 ("p: (u8, u8)) -> u8", False), ("a: [u8; 2]) -> u8", False), ("d: Dir) -> u8", False)):
            with self.subTest(signature=signature):
                f, = c.read_functions(source + f"pub fn f({signature} ensures {{ true }} {{ loop {{}} }}")
                self.assertEqual(c.has_first_types(f), first)

    def test_repeated_and_renamed_types_in_one_file(self):
        source = """
        pub struct P { pub a: u8, pub b: u8 }
        enum P { X }
        pub fn uses_p(x: u8) -> P ensures { result.a ≡ x } { P { a: x, b: 0 } }
        pub fn plain(x: u8) -> u8 ensures { result ≡ x } { x }
        """
        uses_p, plain = c.read_functions(source)
        self.assertEqual(uses_p.skip, "the name P is defined more than once in this file")
        self.assertIsNone(plain.skip)

        for extra in (
            "union P { a: u8 }",
            "type P = u8;",
            "trait P {}",
            "mod m { use super::P; }",
            "use other::Item as P;",
            "hide!(pub struct P { pub a: u8 });",
        ):
            with self.subTest(extra=extra):
                s = "pub struct P { pub a: u8, pub b: u8 }\n" + extra + "\npub fn f(x: P) -> u8 ensures { true } { x.a }"
                fn, = c.read_functions(s)
                self.assertEqual(fn.skip, "the name P is defined more than once in this file")

        renamed = """
        type u8 = u64;
        use inner::Wide as u16;
        use inner::{self, Other as bool};
        use inner::u32 as MyWord;
        use inner::*;
        pub struct P { pub a: u8, pub b: u64 }
        pub fn via_slice(s: &[u8]) -> usize ensures { true } { 0 }
        pub fn via_struct(p: P) -> u64 ensures { true } { p.b }
        pub fn via_use(x: u16) -> u16 ensures { true } { x }
        pub fn via_bool(x: bool) -> bool ensures { true } { x }
        pub fn ok_u32(x: u32) -> u32 ensures { true } { x }
        pub fn ok_u64(x: u64) -> u64 ensures { true } { x }
        """
        fns = {f.name: f for f in c.read_functions(renamed)}
        self.assertEqual(fns["via_slice"].skip, "u8 is renamed in this file")
        self.assertEqual(fns["via_struct"].skip, "u8 is renamed in this file")
        self.assertEqual(fns["via_use"].skip, "u16 is renamed in this file")
        self.assertEqual(fns["via_bool"].skip, "bool is renamed in this file")
        self.assertIsNone(fns["ok_u32"].skip)
        self.assertIsNone(fns["ok_u64"].skip)

        nested_ok = """
        mod a { pub type u8 = u16; }
        mod b { pub type u8 = u32; }
        use a::*;
        pub fn ok(x: u8) -> u8 ensures { result ≡ x } { x }
        """
        ok_fn, = c.read_functions(nested_ok)
        self.assertIsNone(ok_fn.skip)

    def test_duplicate_functions_and_couplet_is_prefix(self):
        dup = """
        pub fn same(x: u8) -> u8 ensures { true } { x }
        fn same(x: u8) -> u8 ensures { true } { x }
        """
        f1, f2 = c.read_functions(dup, private=True)
        self.assertEqual(f1.skip, "the name same is defined more than once in this file")
        self.assertEqual(f2.skip, "the name same is defined more than once in this file")

        with_comment = "// couplet_is_u8\npub fn ok(x: u8) -> u8 ensures { true } { x }"
        self.assertIsNone(c.read_functions(with_comment)[0].skip)

        for own in ("fn couplet_is_x() {}", "fn couplet_has_model() {}", "fn couplet_block_0() {}", "struct CoupletHolds0;", "struct CoupletT;"):   # it writes such names itself
            with self.subTest(own=own):
                self.assertIn("begins like one of Couplet's own", c.read_functions(f"{own}\npub fn blocked(x: u8) -> u8 ensures {{ true }} {{ x }}")[0].skip)
        self.assertIsNone(c.read_functions("struct Couplet; fn my_couplet_is() {}\npub fn ok(x: u8) -> u8 ensures { true } { x }")[0].skip)

    def test_read_crate_cross_file_clash_and_no_u8_leak(self):
        with tempfile.TemporaryDirectory() as folder:
            crate = Path(folder)
            src = crate / "src"
            src.mkdir()
            (src / "lib.rt").write_text("mod a;\nmod b;\nmod c;\nmod plain;\n")
            (src / "a.rt").write_text(
                "pub struct P { pub a: u8, pub b: u8 }\n"
                "pub struct Q { pub a: u8 }\n"
                "pub fn uses_p(x: P) -> u8 ensures { true } { x.a }\n"
                "pub fn uses_q(x: Q) -> u8 ensures { true } { x.a }\n"
            )
            (src / "b.rt").write_text("pub enum P { One }\nuse crate::a::Q;\n")
            (src / "c.rt").write_text("pub struct u8 { pub v: u64 }\npub fn wrap(x: u64) -> u8 ensures { true } { u8 { v: x } }\n")
            (src / "plain.rt").write_text("pub fn same(x: u8) -> u8 ensures { true } { x }\n")
            fns = {f.name: f for f in c.read_crate(crate, src / "lib.rt")}
            self.assertEqual(fns["a::uses_p"].skip, "uses a struct whose name two of the crate's files define")
            self.assertIsNone(fns["a::uses_q"].skip)
            self.assertEqual(fns["c::wrap"].skip, "u8 is renamed in this file")
            self.assertIsNone(fns["plain::same"].skip)
            self.assertNotIn("u8", c.STRUCTS)
            self.assertNotIn("P", c.STRUCTS)
            self.assertIn("Q", c.STRUCTS)

    def test_a_model_in_another_file(self):
        # A contract sees the model, here a number, and not the enum. So Couplet takes a Mode for something that hides its insides.
        with tempfile.TemporaryDirectory() as folder:
            src = Path(folder) / "src"
            src.mkdir()
            (src / "lib.rt").write_text("""pub mod model; pub enum Mode { Slow, Fast } pub struct Setup { pub mode: Mode, pub size: u8 }
                impl Mode { pub fn number(self) -> u8 ensures { result ≡ 1 } { 1 } }
                pub fn list(x: u8) -> [Mode; 1] ensures { result ≡ 5 ∷ [] } { loop {} }
                pub fn set_up(x: u8) -> Setup ensures { result.size ≡ x } { loop {} }
                pub fn size(setup: Setup) -> u8 ensures { result ≡ setup.size } { setup.size }
                pub fn plain(x: u8) -> u8 ensures { result ≡ x } { x }""")
            (src / "model.rt").write_text("use crate::Mode;\nimpl core::marker::Model for Mode { ghost Value = { ℕ }; ghost Slow = { 3 }; ghost Fast = { 4 }; }")
            found = {f.name: f.skip for f in c.read_crate(Path(folder), src / "lib.rt")}
            self.assertEqual((c.HIDDEN, c.STRUCTS["Mode"], "Mode" in c.ENUMS), ({"Mode": []}, None, False))
            self.assertEqual([c.hides(ty) for ty in ("Mode", "Setup", "Option<Setup>", "u8")], [True, True, True, False])
        self.assertEqual(found.pop("list"), "a [Mode; 1] is a list of something that hides its insides")
        self.assertEqual(found, dict.fromkeys(("Mode::number", "set_up", "size", "plain")))

    def test_root_file_and_module_walk(self):
        with tempfile.TemporaryDirectory() as folder:
            crate = Path(folder)
            src = crate / "src"
            (src / "a").mkdir(parents=True)
            (src / "lib.rt").write_text("mod a;\nmod z { mod decoy; }\n")
            (src / "main.rt").write_text("fn main() {}\n")
            (src / "decoy.rt").write_text("pub fn wrong() {}\n")
            (src / "a.rt").write_text("mod b;\n")
            (src / "a" / "b.rt").write_text("pub fn ok() {}\n")
            (src / "orphan").mkdir()
            (src / "orphan.rt").write_text("mod child;\n")
            (src / "orphan" / "child.rt").write_text("pub fn hidden() {}\n")

            (crate / "BUILD.bazel").write_text(build_file("rattle_library", "demo"))
            self.assertEqual(c.root_file(crate), src / "lib.rt")
            self.assertEqual(
                [m for _, m in c.module_files(crate, src / "lib.rt")],
                ["", "a", "a::b"],
            )

            for rule in ("rattle_binary", "program_test"):
                (crate / "BUILD.bazel").write_text(build_file(rule, "demo"))
                self.assertEqual(c.root_file(crate), src / "main.rt")

            (src / "main.rs").write_text("fn main() {}\n")
            with self.assertRaisesRegex(c.CoupletError, "both src/main.rs and src/main.rt"):
                c.root_file(crate)
            (src / "main.rt").unlink()
            with self.assertRaisesRegex(c.CoupletError, "is a .rs file"):
                c.root_file(crate)

    def test_type_check_helpers_and_probe_retry(self):
        with tempfile.TemporaryDirectory() as folder:
            copy = Path(folder)
            src = copy / "src"
            src.mkdir()
            (src / "lib.rt").write_text("pub fn ok(x: u64) -> u64 { x }\npub fn bad(x: u64) -> u8 { 0 }")
            f_ok, f_bad = c.read_functions((src / "lib.rt").read_text())
            f_ok.file, f_bad.file = Path("lib.rt"), Path("lib.rt")
            orig = {}
            info = c.write_type_checks(copy, [f_ok, f_bad], orig)
            text = (src / "lib.rt").read_text().splitlines()
            for line_no, ty in info[Path("lib.rt")]["lines"].items():
                self.assertIn(f"= self::{ty.name};" if isinstance(ty, c.Function) else f"fn couplet_is_{ty}(", text[line_no - 1])
            bad_line = next(n for n, t in info[Path("lib.rt")]["lines"].items() if t == "u8")
            lemmas = c.Lemmas("demo", [f_ok, f_bad], type_imports=[info[Path("lib.rt")]["import"]])
            output = f"error: mismatched types\n --> playground/demo/src/lib.rt:{bad_line}:1\n"
            bad_types, bad_files = c.type_check_failures(output, info, lemmas)
            self.assertEqual(bad_types, {(Path("lib.rt"), "u8")})
            self.assertEqual(bad_files, set())

            # Import matching must not confuse `couplet_is_u8-ensures` with `a-couplet_is_u8-ensures`.
            multi = {
                Path("lib.rt"): {"import": "couplet_is_u8-ensures", "lines": {}, "asks": {}, "types": []},
                Path("a.rt"): {"import": "a-couplet_is_u8-ensures", "lines": {}, "asks": {}, "types": []},
            }
            imp_err = "error: missing `a-couplet_is_u8-ensures`\n --> Couplet.antt:2:1\n"
            self.assertEqual(c.type_check_failures(imp_err, multi, lemmas), (set(), {Path("a.rt")}))
            # And a name that AnTT only suggests is there.
            for hint in ("did you mean `couplet_is_u8-ensures`?", "names in it that begin alike: `a-couplet_is_u8-ensures`, `couplet_is_u8-ensures`"):
                imp_err = f"error: module `Rattle.demo.contracts` has no `couplet_is-ensures` that can be named from here ({hint})\n --> Couplet.antt:2:1\n"
                self.assertEqual(c.type_check_failures(imp_err, multi, lemmas), (set(), set()))

            # Dropping all functions restores the file.
            c.write_type_checks(copy, [], orig)
            self.assertEqual((src / "lib.rt").read_text(), orig[Path("lib.rt")])

    def test_failed_fields_lemma_forces_draft(self):
        builds = []

        def build(copy, target, timeout):
            text = (copy / "proofs/Couplet.antt").read_text()
            builds.append(text)
            if len(builds) == 1:
                output = errors(text, "couplet-probe")
                refusal = "computed as far as they go, the two types are `⊥` (expected) and `Unit` (found)"
                return False, output.replace("refused", refusal), 0
            if len(builds) == 2:
                refused = errors(text, ("couplet-fields-once_tight-P5", "couplet-impossible"))
                return False, refused.replace("refused", "missing field(s) of `once_tight-P5`: b"), 0
            return True, "", 0

        with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder)):
            with patch.object(c, "build", build):
                report = c.check_crate(c.HERE / "cases/struct_names", witness=False, log=lambda _: None)
        by_name = {e["function"]: e for e in report["functions"]}
        self.assertEqual(by_name["once_tight::pinned"]["verdict"], "unknown")
        self.assertIn("missing field(s)", by_name["once_tight::pinned"]["why"])
        self.assertEqual(by_name["once_loose::half_pinned"]["verdict"], "tight")
        self.assertIn("couplet-fields-once_loose-P4", builds[-1])
        self.assertNotIn("couplet-fields-once_tight-P5", builds[-1])

    def test_probe_retry_drops_only_bad_type_without_blaming_crate(self):
        crate_src = "pub fn ok(x: u64) -> u64 ensures { result ≡ x } { x }\npub fn bad(x: u64) -> u8 ensures { true } { 0 }\n"
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder) / "work"):
            crate = Path(folder) / "demo_retry"
            (crate / "src").mkdir(parents=True)
            (crate / "BUILD.bazel").write_text(build_file("rattle_library", "demo_retry"))
            (crate / "src" / "lib.rt").write_text(crate_src)
            calls = []

            def build(copy, target, timeout):
                calls.append((copy / "src" / "lib.rt").read_text())
                text = (copy / "proofs/Couplet.antt").read_text()
                if len(calls) == 1:
                    lines = calls[0].splitlines()
                    bad_line = next(i for i, l in enumerate(lines, 1) if "couplet_is_u8(" in l)
                    return False, f"error: mismatched types\n --> {copy}/src/lib.rt:{bad_line}:1\n", 0
                if len(calls) == 2:
                    output = errors(text, "couplet-probe")
                    refusal = "computed as far as they go, the two types are `⊥` (expected) and `Unit` (found)"
                    return False, output.replace("refused", refusal), 0
                if len(calls) == 3:
                    return False, errors(text, "couplet-impossible"), 0
                return True, "", 0

            with patch.object(c, "ROOT", Path(folder)), patch.object(c, "build", build):
                report = c.check_crate(crate, witness=False, log=lambda _: None)
        by_name = {e["function"]: e for e in report["functions"]}
        self.assertEqual(by_name["bad"]["verdict"], "unknown")
        self.assertEqual(by_name["bad"]["reason"], "unsupported")
        self.assertIn("Rattle says u8 isn't the plain u8 here", by_name["bad"]["why"])
        self.assertNotIn("see why with", by_name["bad"]["why"])
        self.assertEqual(by_name["ok"]["verdict"], "tight")


class HashFiles(unittest.TestCase):
    def test_files_that_count(self):
        with tempfile.TemporaryDirectory() as folder:
            crate = Path(folder)
            names = ["BUILD.bazel", "defs.bzl", "src/lib.rt", "src/table.bin", "src/.table.bin", "specs/.gitkeep", "specs/Lib.antt", "lemmas/A.antt",
                     "proofs/Impls.antt", "proofs/Impls/P.antt", "mylib/src/Lib.antt", "mylib/antt-project.json",
                     "proofs/more/BUILD.bazel", "proofs/more/src/Lib.antt"]
            for name in names + ["proofs/Lib.antt", "README.md", "src/.lib.rt.swp", "src/lib.rt~", "src/#lib.rt#", "specs/.Lib.antt.swp"]:
                (crate / name).parent.mkdir(parents=True, exist_ok=True)
                (crate / name).write_text("fn f() {}")
            base = c.contract_files(crate)
            self.assertEqual(sorted(name for name, _ in base), sorted(names))
            (crate / "proofs/Lib.antt").write_text("other")
            self.assertEqual(c.contract_files(crate), base)
            for name, text in (("specs/Lib.antt", "other"), ("src/lib.rt", "fn f() { 1 }")):
                (crate / name).write_text(text)
                self.assertNotEqual(c.contract_files(crate), base)
                base = c.contract_files(crate)

    def test_a_bazel_folder_is_copied_like_any_other(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ROOT", Path(folder).resolve()), \
                patch.object(c, "WORK", Path(folder).resolve() / "work"):
            crate = Path(folder).resolve() / "x"
            (crate / "bazel-lib").mkdir(parents=True)
            (crate / "bazel-lib/Lib.antt").write_text("")
            (crate / "BUILD.bazel").write_text("")
            self.assertIn("bazel-lib/Lib.antt", [name for name, _ in c.contract_files(c.make_copy(crate))])
            (crate / "bazel-out").symlink_to("/tmp")
            self.assertIn("points outside the crate", c.bad_link(crate))

    def test_types_are_in_the_hash(self):
        def f(ty):
            return c.Function("f", [("x", ty)], ty, "", True, False, 0)
        with patch.dict(c.STRUCTS, {"P": [("a", "u8")]}, clear=True):
            hashes = [c.contract_hash("same", f(ty), []) for ty in ("u8", "u64", "P")]
        with patch.dict(c.STRUCTS, {"P": [("a", "u16")]}, clear=True):
            hashes.append(c.contract_hash("same", f("P"), []))
        self.assertEqual(len(set(hashes)), 4)

    def test_an_accepted_contract_stays_accepted(self):
        def f(ty):
            return c.Function("find", [("s", c.SLICE), ("b", "u8")], ty, "", True, False, 0)
        # Two names AnTT prints in another way now that Couplet's file imports `Some` and `None`: Rust's own and the crate's own.
        now = "requires: Unit\nensures: at in_s.now res_r ≡ Some in_b ⊎ mine in_b ≡ Rattle.x.specs.None"
        before = "requires: Unit\nensures: at in_s.now res_r ≡ some in_b ⊎ mine in_b ≡ None"
        self.assertEqual(c.saved_text(f("usize"), now, []), before)
        self.assertEqual(c.contract_hash(before, f("usize"), []), "full2-9139b1582ec2a0579a98837cf8af854f")
        self.assertEqual(c.saved_text(f("Option<u8>"), now, []), now)
        other = "is-None in_b × in_p.length ≤ 3 × Some-more 3 ≡ Rattle.x.specs.kind in_b"
        self.assertEqual(c.saved_text(f("usize"), other, []), other)
        said = r'in_s.now ≡ bytes "Some \" Rattle.x.specs.None" × Some in_b ≡ res_r'   # a string says what it says
        self.assertEqual(c.saved_text(f("usize"), said, []), said.replace("× Some", "× some"))
        # Another function of the crate can bring in a type with a name that AnTT or a spec has too. A struct of numbers did that before.
        with patch.dict(c.ENUMS, {t: [("A", []), ("B", [])] for t in ("Unit", "Lift", "Token")}, clear=True), \
                patch.dict(c.STRUCTS, {"Range": [("low", "u8")]}, clear=True):
            now = "requires: Prim.Unit\nensures: std.Logic.Lift (Rattle.x.specs.Token res_r × Rattle.x.specs.Range res_r × My-Unit × Prim.Unit.a)"
            before = "requires: Unit\nensures: Lift (Token res_r × Rattle.x.specs.Range res_r × My-Unit × Prim.Unit.a)"
            crate = [f("usize"), f("Unit"), f("Option<Lift>"), f("(Token, Range)"), f("Range")]
            self.assertEqual(c.saved_text(crate[0], now, crate), before)
            self.assertEqual(c.saved_text(crate[1], now, crate), now)
            self.assertEqual(c.saved_text(crate[0], now, crate[:1]), now)
            both = "ensures: Token → Rattle.x.specs.Token res_r"   # the type and the spec, so one of them had its whole path before, too
            self.assertEqual(c.saved_text(crate[0], both, crate), both)

    def test_a_contract_checked_alone_is_the_one_that_was_accepted(self):
        # The crate has a type called Path. A check of the whole crate imports it, and `read` of another function doesn't.
        whole = "requires: Unit {𝓁}\nensures: Lift {0, 𝓁} (Prim.Path ℕ res_r in_x.now ⊎ Rattle.x.specs.is-small res_r)"
        alone = "requires: Unit {𝓁}\nensures: Lift {0, 𝓁} (Path ℕ res_r in_x.now ⊎ is-small res_r)"
        self.assertEqual([c.as_accepted(alone, {"contract": whole}), c.as_accepted(whole, {"contract": alone})], [whole, alone])
        for other in (alone.replace("in_x.now", "now"), alone.replace("is-small", "Rattle.x.lemmas.is-small"), alone.replace("is-small", "small"), alone + " × ⊤"):
            self.assertEqual(c.as_accepted(other, {"contract": whole}), other)
        # The contract itself names both, AnTT's Path and the crate's. The short name goes from one to the other.
        whole, alone = "Prim.Path ℕ res_r in_x × All {A = Path} small in_x", "Path ℕ res_r in_x × All {A = Rattle.x.types.Path} small in_x"
        self.assertEqual([c.as_accepted(alone, {"contract": whole}), c.as_accepted(whole, {"contract": alone})], [whole, alone])
        # Two specs with the same last name, the two of them swapped, a variable that turns into a spec, and a space in a string.
        for was, now in (("Rattle.x.specs.low res_r × Rattle.x.lemmas.low res_r", "low res_r × low res_r"), ("low res_r × low res_r", "Rattle.x.specs.low res_r × Rattle.x.lemmas.low res_r"),
                         ("low res_r × Rattle.x.lemmas.low res_s", "Rattle.x.lemmas.low res_r × low res_s"),
                         ("All (λ low. low ≤ res_r) in_x", "All (λ low. Rattle.y.specs.low ≤ res_r) in_x"), ('bytes "a  \\" b" ≡ res_r', 'bytes "a \\" b" ≡ res_r')):
            self.assertEqual(c.as_accepted(now, {"contract": was}), now)
        self.assertEqual(c.as_accepted('Path (bytes "a  b") res_r', {"contract": 'Prim.Path  (bytes "a  b") res_r'}), 'Prim.Path  (bytes "a  b") res_r')
        for item in (None, {}, {"contract": None}, {"contract": [whole]}):
            self.assertEqual(c.as_accepted(alone, item), alone)


class Strangers(unittest.TestCase):
    def rule(self, text):
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "BUILD.bazel").write_text(text)
            try:
                return c.crate_rule(Path(folder))
            except c.CoupletError as error:
                self.assertNotIn("\n", str(error))
                return str(error)

    def test_one_plain_target(self):
        load = 'load("//bazel:rules.bzl", "rattle_library", "rattle_binary")\n'
        plain = 'rattle_library(name = "x", deps = ["//library/std"])\n'
        self.assertEqual(self.rule(load + plain), ("rattle_library", "x"))
        self.assertEqual(self.rule(load + '# rattle_library(name = "y")\nsh_test(name = "t", srcs = ["t.sh"])\n' + plain),
                         ("rattle_library", "x"))
        self.assertEqual(self.rule('"""About."""\nload("//arch:defs.bzl", "CPU")\n' + load
                                   + 'rattle_library(name = "x", processor = CPU)\n'), ("rattle_library", "x"))
        for text, words in (
            (load, "has no rattle_library"),
            (load + plain + 'rattle_binary(name = "y")\n', "more than one"),
            (load + plain + "alias = rattle_library\n", "more than one"),
            (load + "alias = rattle_library\n", "isn't a plain"),
            (load + 'rattle_library(name = "x" + "y")\n', "isn't a plain"),
            (load + 'def f():\n    rattle_library(name = "x")\n', "isn't a plain"),
            (load + 'rattle_library(name = "x", **more)\n', "by hand"),
            (load + 'rattle_library(name = "x", root = "src/y.rt")\n', "sets root by hand"),
            (load + 'rattle_library(name = "x", unproved = ["m"])\n', "sets unproved by hand"),
            (load + 'rattle_library(name = "x", axioms = ["m.a"])\n', "sets axioms by hand"),
            (load + 'rattle_library(name = "x", deps = [":a" if package_name() else ":b"])\n', "isn't a plain value"),
            (load + 'alias(name = "a", actual = native.package_name())\n' + plain, "isn't a plain value"),
            # Such a build file can turn proofs off once Couplet's log is there.
            (load + 'rattle_library(name = "x", proved = len(glob(["couplet-probe.log"])) == 0)\n', "isn't a plain value"),
            (load + 'alias(name = "a", actual = ":b" if glob(["*.log"]) else ":c")\n' + plain, "isn't a plain value"),
            (load + '[alias(name = n, actual = ":b") for n in glob(["*.log"])]\n' + plain, "isn't a plain value"),
            (load + 'load(":mine.bzl", "dep")\n' + plain, "loads a file of its own"),
            (load + "DEPS = []\nrattle_library(name = 'x', deps = DEPS)\n", "isn't a plain value"),
            (plain, "doesn't load"),
            ('load(":rules.bzl", "rattle_library")\n' + plain, "doesn't load"),
            ('load("//bazel:rules.bzl", rattle_library = "rattle_binary")\n' + plain, "doesn't load"),
            ("rattle_library(name = ", "can't read"),
        ):
            with self.subTest(text=text):
                self.assertIn(words, self.rule(text))

    def test_only_rattles_third_party_links_may_leave_the_crate(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ROOT", Path(folder).resolve()):
            root = Path(folder).resolve()
            crate = root / "examples/x"
            (crate / "src").mkdir(parents=True)
            for name in ("third_party/lib/examples/x/src/a.rt", "third_party/lib/examples/x/src/b.rt",
                         "third_party/a.rt", "other/lib/examples/x/src/a.rt"):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text("")
            for target, fine in (("third_party/lib/examples/x/src/a.rt", True), ("third_party/lib/examples/x/src/b.rt", False),
                                 ("third_party/a.rt", False), ("other/lib/examples/x/src/a.rt", False)):
                with self.subTest(target=target):
                    (crate / "src/a.rt").symlink_to(root / target)
                    self.assertEqual(c.bad_link(crate) is None, fine)
                    (crate / "src/a.rt").unlink()
            # Rattle's library keeps its own third_party folder.
            arena, real = root / "library/arena/src/lib.rt", root / "library/third_party/rust/arena/src/lib.rt"
            for file in (arena, real):
                file.parent.mkdir(parents=True)
            real.write_text("")
            arena.symlink_to(real)
            self.assertIsNone(c.bad_link(root / "library/arena"))

    def asks(self, files, *words):
        """What asks_where says about the crate `x` in a checkout with these files."""
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ROOT", Path(folder)):
            for name, text in files.items():
                (Path(folder) / name).parent.mkdir(parents=True, exist_ok=True)
                (Path(folder) / name).write_text(text)
            return c.asks_where(Path(folder) / "x", *words)

    def test_a_crate_that_asks_where_it_is(self):
        # Couplet's copy has another path and a longer source. A contract that can see either isn't the same contract.
        own = {"x/BUILD.bazel": build_file("rattle_library", "x")}
        for text in ('const N: usize = file!().len();', 'const N: usize = include_str!("lib.rt").len();',
                     'const N: usize = include_bytes!("lib.rt").len();', 'use core::include_bytes as text;',
                     'macro_rules! one { () => { 1 }; }\nconst N: usize = include_bytes!("lib.rt").len();',
                     'const N: usize = file /* a */ !().len();', 'use core::file as place;', 'call!(file !);',
                     '// a " */ file!()', '/*\n// */ const N: usize = file!().len();', 'const X: &str = "\n// "; at(file!());',
                     # `//` is no comment in a contract, so this one ends in the middle of the line.
                     'fn f() ensures {\n  P {-\n  // -} } {} const N: usize = file!().len();'):
            with self.subTest(text=text):
                self.assertIn("may use `file!`, `include_str!` or `include_bytes!` (in src/lib.rt)", self.asks({**own, "x/src/lib.rt": text}))
        for text in ("// this file is fine", "fn profile() {}", "const N: u32 = line!();"):
            with self.subTest(text=text):
                self.assertIsNone(self.asks({**own, "x/src/lib.rt": text}))

    def test_a_variable_called_file_asks_nothing(self):
        # Rattle takes the word for its macro only before a `!`. A macro can put the two together from pieces, though.
        own = {"x/BUILD.bazel": build_file("rattle_library", "x")}
        plain = ("mod file;\nuse crate::file::Reader;", 'fn f(file: u8) -> u8 { println!("{file} {}", file); file }',
                 "fn f(file: u8) -> u8 ensures { file ≤ result } { file }", "if file != 2 { file } else { files[file] }")
        for text in plain:
            with self.subTest(text=text):
                self.assertIsNone(self.asks({**own, "x/src/lib.rt": text}))
        for text in ("file\n// why\n!()", "file/**/!()", "use core::{file as here};", "r#file!()", "file\x0c!()"):
            with self.subTest(text=text):
                self.assertIn("may use `file!`", self.asks({**own, "x/src/lib.rt": text}))
        # `glue!(file, !)` is `file!()`. The macro can be in this crate, or in one below it.
        glue = "macro_rules! glue { ($a:ident, $b:tt) => { $a $b () }; }"
        below = {"x/BUILD.bazel": 'load("//bazel:rules.bzl", "rattle_library")\nrattle_library(name = "x", deps = ["//d"])\n',
                 "d/BUILD.bazel": build_file("rattle_library", "d"), "d/src/lib.rt": ""}
        for text in (*plain, "const N: usize = glue!(file, !).len();"):
            with self.subTest(text=text):
                self.assertIn("the crate may use `file!`", self.asks({**own, "x/src/lib.rt": glue + "\n" + text}))
                self.assertIn("the crate may use `file!`", self.asks({**below, "x/src/lib.rt": text, "d/src/lib.rt": glue}))

    def test_a_crate_below_can_ask_too(self):
        # `below::here!()` writes `file!()` into the crate that calls it.
        def build(name, deps):
            return f'load("//bazel:rules.bzl", "rattle_library")\nrattle_library(name = "{name}", deps = {deps})\n'
        here = "macro_rules! here { () => { file!() }; }"
        files = {"x/BUILD.bazel": build("x", '["//library/std", "//a/b"]'), "x/src/lib.rt": "",
                 "a/b/BUILD.bazel": build("b", '["//c:pick"]'), "a/b/src/lib.rt": "",
                 "c/BUILD.bazel": 'alias(name = "pick", actual = select({":wide": "//d", "//conditions:default": "//e"}))\n',
                 "d/BUILD.bazel": build("d", "[]"), "d/src/lib.rt": "", "e/BUILD.bazel": build("e", "[]"), "e/src/lib.rt": ""}
        self.assertIsNone(self.asks(files))
        for place in ("a/b", "d", "e"):
            with self.subTest(place=place):
                self.assertIn(f"//{place} may use `file!`", self.asks({**files, f"{place}/src/m.rs": here}))
        # What Couplet can't follow might ask, so it counts as if it does.
        for name, text in (("x/BUILD.bazel", build("x", '["@other//:lib"]')), ("a/b/BUILD.bazel", build("b", "DEPS")),
                           ("a/b/BUILD.bazel", ""), ("d/BUILD.bazel", build("d", '[], srcs = ["y.rt"]')),
                           # A rule or an alias of the build file's own can pick files outside src/.
                           ("d/BUILD.bazel", '# "//bazel:rules.bzl"\nload(":w.bzl", "rattle_library")\nrattle_library(name = "d")\n'),
                           ("d/BUILD.bazel", '# "//bazel:rules.bzl"\nload(":w.bzl", rattle_library = "x")\nrattle_library(name = "d")\n'),
                           ("d/BUILD.bazel", build("d", "[]") + "rattle_library = other\n"),
                           ("c/BUILD.bazel", 'load(":w.bzl", "alias")\nalias(name = "pick", actual = "//d")\n'),
                           ("e/src/m.rs", '#[path = "y.txt"]\nmod y;')):
            with self.subTest(name=name, text=text):
                self.assertIn("Couplet can't", self.asks({**files, name: text}))
        for name in ("std", "core", "alloc"):   # `::std::string::String` would be another String then
            self.assertIn(f"//{name} has the name of a crate of Rattle's own", self.asks({**files, "x/BUILD.bazel": build("x", f'["//{name}"]'), f"{name}/BUILD.bazel": build(name, "[]"), f"{name}/src/lib.rt": ""}))

    @staticmethod
    def build_of(name, deps="[]", more=""):
        return f'load("//bazel:rules.bzl", "rattle_library")\nrattle_library(name = "{name}", deps = {deps}{more})\n'

    def gives_up(self, files):
        """Whether anything in the build of the crate `x` may end without a result, in a checkout with these files. It needs the crate `a`."""
        files = {"x/BUILD.bazel": self.build_of("x", '["//library/std", "//a"]'), "x/src/lib.rt": "fn f() -> u8 { 1 }",
                 "a/BUILD.bazel": self.build_of("a"), "a/src/lib.rt": "pub fn not_out_of_memory_yet() {}", **files}
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ROOT", Path(folder)):
            for name, text in files.items():
                (Path(folder) / name).parent.mkdir(parents=True, exist_ok=True)
                (Path(folder) / name).write_text(text)
            crates = c.crates_in_build(Path(folder) / "x")
            self.assertEqual([shown for shown, _, _ in crates], ["the crate", "//a"])
            return c.may_give_up(crates, c.code_of(crates))

    def test_a_crate_that_runs_out_of_memory_on_purpose(self):
        # Rattle accepts that in a `#[total]` function too, so there its proof doesn't say that a result exists.
        for text in ("fn f() -> u8 { std::alloc::out_of_memory() }", "use std::alloc::handle_alloc_error as stop;", "pub fn stop() -> ! { std::alloc::out_of_memory() }",
                     "macro_rules! stop { () => { unsafe { core::operations::heap_overflow() } } }", 'const A: &str = "//"; use std::alloc::{self, out_of_memory as stop};'):
            for place in ("x", "a"):
                with self.subTest(text=text, place=place):
                    self.assertTrue(self.gives_up({f"{place}/src/lib.rt": text}))
                    self.assertTrue(self.gives_up({f"{place}/src/deep/more.rt": text}))
        for text in ("// Not out_of_memory, that's only a comment.", "/* handle_alloc_error */ fn f() {}", 'const WHY: &str = "out_of_memory";', "fn out_of_memory_yet() {}"):
            with self.subTest(text=text):
                self.assertFalse(self.gives_up({"x/src/lib.rt": text}))

    def test_foreign_functions(self):
        """They have no body that Rattle could check, so it takes each one at its word, and C's `abort` keeps any promise. There are too many ways to make one
        of them total, so any block of them counts."""
        for text in ('unsafe extern "C" { #[total] safe fn abort() -> !; }', "unsafe extern { #[total] safe fn abort() -> !; }",
                     'unsafe extern "C" { safe fn abort() -> ! total_if { ⊤ } panics_only_if { ⊥ }; }', 'extern "C" { #[cfg_attr(all(), total)] fn abort() -> !; }',
                     'unsafe extern "C" /* the { C } library */ { #[total] safe fn abort() -> !; }', 'unsafe extern "C" // the C library\n{ #[total] safe fn abort() -> !; }',
                     'unsafe extern r#"C"# { more! { x } }', 'macro_rules! m { ($abi:literal, $n:ident) => { unsafe extern $abi { #[total] safe fn $n() -> !; } } }',
                     'macro_rules! m { ($e:tt) => { unsafe $e "C" { #[total] safe fn abort() -> !; } } } m!(extern);', 'macro_rules! m { ($b:tt) => { unsafe extern "C" $b } }'):
            for place in ("x", "a"):
                with self.subTest(text=text, place=place):
                    self.assertTrue(self.gives_up({f"{place}/src/lib.rt": text}))
        for text in ('#[total] extern "C" fn f() -> u8 { 1 }', "pub unsafe extern fn f() {}", "extern crate alloc;", "extern  crate alloc as heap;", '// extern "C" { }', "type F = extern \"C\" fn(u8);"):
            with self.subTest(text=text):
                self.assertFalse(self.gives_up({"x/src/lib.rt": text}))

    def test_sums_that_give_up(self):
        """`std::alloc::sum` and `checked_size` give up if the number doesn't fit. Most crates that say `alloc` mean the library with `Vec` in it, and most that
        say `sum` mean one of their own. So it takes both, maybe in two crates."""
        for text in ("fn f(a: usize) -> usize { std::alloc::sum(a, 1) }", "use std::alloc::{checked_size, Layout};", "use std::{alloc as a}; fn f() { a::sum(1, 2) }",
                     "use alloc::alloc::sum;", "use std::alloc::*; fn f(a: usize) -> usize { sum(a, 1) }", "extern crate alloc; use alloc::alloc as a; fn f() { a::sum(1, 2) }"):
            with self.subTest(text=text):
                self.assertTrue(self.gives_up({"x/src/lib.rt": text}))
        self.assertTrue(self.gives_up({"x/src/lib.rt": "fn f() { a::a::sum(1, 2) }", "a/src/lib.rt": "pub use std::alloc as a;"}))
        self.assertTrue(self.gives_up({"x/src/lib.rt": "mod b; use std::alloc::*;", "x/src/b.rt": "fn f() { super::sum(1, 2) }"}))
        for text in ("fn sum(a: u8, b: u8) -> u8 { a }", "use alloc::vec::Vec; fn f() -> u8 { sum(1, 2) }", "use alloc :: string::String; fn checked_size() {}", "use std::alloc::Layout;"):
            with self.subTest(text=text):
                self.assertFalse(self.gives_up({"x/src/lib.rt": text}))

    def test_a_crate_that_rattle_does_not_prove(self):
        """Then its marks are only a claim. `check` turns down a crate that says so itself, but one that it needs can."""
        for more in (', unproved = ["m"]', ", proves_on_build = False", ", proved = False"):
            with self.subTest(more=more):
                self.assertTrue(self.gives_up({"a/BUILD.bazel": self.build_of("a", more=more)}))
        self.assertFalse(self.gives_up({"a/BUILD.bazel": self.build_of("a", more=', edition = "2024"')}))

    def test_a_path_attribute_stops_the_crate(self):
        # It loads any file in src/. Couplet would never open `real.txt`, and its functions would go missing in silence.
        for text in ('#[path = "real.txt"]\npub mod b;', '#[cfg_attr(unix, path = "real.txt")]\npub mod b;',
                     'macro_rules! m { ($a:ident, $f:literal) => { #[$a = $f] pub mod b; }; }'):
            with self.subTest(text=text):
                self.assertTrue(c.loads_by_path(text))
        for text in ('// #[path = "real.txt"]', "fn f() { let path = [1]; }", '#[doc = "path = x"]\nfn f() {}'):
            with self.subTest(text=text):
                self.assertFalse(c.loads_by_path(text))
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ROOT", Path(folder).resolve()), \
                patch.object(c, "WORK", Path(folder) / "work"):
            crate = Path(folder).resolve() / "x"
            (crate / "src").mkdir(parents=True)
            (crate / "BUILD.bazel").write_text(build_file("rattle_library", "x"))
            (crate / "src/lib.rt").write_text("pub mod a;\n")
            (crate / "src/a.rs").write_text('#[path = "real.txt"]\npub mod b;\n')
            (crate / "src/real.txt").write_text("pub fn anything(x: u8) -> u8 { x }\n")
            report = c.check_crate(crate, log=lambda _: None)
        self.assertIn("src/a.rs uses #[path]", report["error"])
        self.assertEqual(c.exit_code([report], no_fail=True), 2)

    def test_a_file_that_only_a_path_attribute_can_load(self):
        # Rattle drops a line like `#! "`, so its quote opens no string. And a macro can put `#[path]` together from
        # pieces. So another file in src/ and the word `path` are enough to stop.
        self.assertTrue(c.loads_by_path('#! "\n#[path = "hidden.txt"] pub mod hidden; // "'))
        with self.assertRaises(ValueError):
            c.strip_comments('#! "\npub fn f() {} // "')
        with self.assertRaises(ValueError):
            c.strip_comments('\ufeff#! "\npub fn f() {} // "')
        c.strip_comments('#![no_std]\n#! [allow(x)]')
        macro = 'macro_rules! load { ($m:meta $($rest:tt)*) => { #[$m] $($rest)* }; }'
        call = 'below::load!(path = "hidden.txt" pub mod hidden;);'
        own = {"x/BUILD.bazel": build_file("rattle_library", "x")}
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ROOT", Path(folder).resolve()), \
                patch.object(c, "WORK", Path(folder) / "work"):
            crate = Path(folder).resolve() / "x"
            (crate / "src").mkdir(parents=True)
            (crate / "BUILD.bazel").write_text(own["x/BUILD.bazel"])
            (crate / "src/lib.rt").write_text(call)
            self.assertIsNone(c.unfollowed(crate))
            (crate / "src/LICENSE").write_text("a file")
            self.assertIn("src/LICENSE", c.unfollowed(crate))
            self.assertEqual(c.exit_code([c.check_crate(crate, log=lambda _: None)], no_fail=True), 2)
            (crate / "src/lib.rt").write_text("pub mod a;\n")
            self.assertIsNone(c.unfollowed(crate))
        # The word can be in a crate below, and the file in this one.
        below = {"x/BUILD.bazel": 'load("//bazel:rules.bzl", "rattle_library")\nrattle_library(name = "x", deps = ["//d"])\n',
                 "x/src/lib.rt": "d::load!();", "d/BUILD.bazel": build_file("rattle_library", "d"), "d/src/lib.rt": macro}
        self.assertIsNone(self.asks({**below, "x/src/hidden.txt": ""}))
        self.assertIsNone(self.asks({**below, "d/src/lib.rt": macro + " // path"}))
        self.assertIn("Couplet can't", self.asks({**below, "x/src/hidden.txt": "", "d/src/lib.rt": macro + " // path"}))
        # A crate above can't make this one load a file.
        self.assertIsNone(self.asks({**below, "x/src/lib.rt": "let path = 1;", "d/src/LICENSE": ""}))

    def test_a_linked_module_is_read_too(self):
        # `b` is a link to `a`, but `b::f` is a function of its own. It has to be listed, or counted.
        with tempfile.TemporaryDirectory() as folder:
            crate = Path(folder)
            (crate / "src").mkdir()
            (crate / "src/lib.rt").write_text("pub mod a;\npub mod b;\n")
            (crate / "src/a.rt").write_text("pub fn f(x: u8) -> u8 ensures { result ≡ x } { x }\n")
            (crate / "src/b.rt").symlink_to("a.rt")
            functions = c.read_crate(crate, crate / "src/lib.rt")
            self.assertEqual([f.name for f in functions], ["a::f", "b::f"])
            self.assertEqual(c.unread_public(crate, functions), 0)
            self.assertEqual(c.unread_public(crate, functions[:1]), 1)

    def test_a_broken_ledger_or_attempts_file_is_one_line(self):
        fn, = c.read_functions("pub fn id(x: u8) -> u8 ensures { true } { x }")
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ATTEMPTS", Path(folder)), \
                patch.object(c, "LEDGER", Path(folder) / "ledger.json"):
            for text in ('{"x:f": {"hash": "full2-0"}}', '{"x:f": 1}', "[]"):
                c.LEDGER.write_text(text)
                with self.subTest(text=text), self.assertRaisesRegex(c.CoupletError, "^couplet: .*ledger.json.*$"):
                    c.load_ledger(c.HERE)
            path = Path(folder) / c.re.sub(r"\W", "_", str(c.module_path(c.HERE / "cases/bigger_fixed"))) / "id.toml"
            path.parent.mkdir()
            for text in ("[[attempt]\n", "attempt = 1", "attempt = [1]", '[[attempt]]\nkind = "counterexample"\n',
                         "[[attempt]]\nkind = 'counterexample'\ninputs = {x = 1}\nr = 'a word'\ns = 2\n", "[[attempt]]\nnote = 1\n"):
                path.write_text(text)
                with self.subTest(text=text):
                    try:
                        refused, = c.load_attempts(c.HERE / "cases/bigger_fixed", fn)
                        self.assertTrue(refused["refused_before_build"])
                    except c.CoupletError as error:
                        self.assertRegex(str(error), "^couplet: .*id.toml.*$")

    def test_public_functions_are_counted_anywhere(self):
        source = """pub fn a() {} fn b() {} pub(crate) fn c() {}
// pub fn no() {}
pub mod m { pub const fn d() {} }
impl Tr for X { fn e() { fn inner() {} } fn f(self) {} }
impl X { pub fn g() {} fn h() {} }
pub trait Tr { fn i(); }
trait Hidden { fn j(); }
"""
        self.assertEqual(c.public_functions(source), 6)   # a, d, e, f, g, i
        for hidden in ("pub asm fn a() {}", "pub /* \" */ fn a() {}", "mk!(pub);", "mk! { pub }", "mod m { mk!(pub); }",
                       "impl X { mk!{pub} }", "::other::mk!(pub);", "r#type!(pub);",
                       "const K: i32 = 5 --1; mk!(pub);", "#[derive(Clone, Mk)] struct S;", "#[derive(a::Clone)] struct S;",
                       "use a::Clone; #[derive(Clone)] struct S;", "pub trait T where [u8; 1]: Copy { fn a(); }",
                       "pub trait T<const N: usize = {1}> { fn a(); }", "impl T<[u8; 1]> for S { fn a() {} }",
                       "impl<level l> T for S where l >= 1, logic l { fn a() {} } impl T for R {}",
                       'const X: &str = "\npub fn a() {}\n";'):
            with self.subTest(hidden=hidden):
                self.assertEqual(c.public_functions(hidden), 1)
        self.assertEqual(c.public_functions("#[derive(Clone)] struct S;", {"Clone"}), 1)
        for nothing in ("// pub fn a() {}", "/// ```\n/// pub fn a() {}", "fn a() { assert!(x); mk!(pub); }",
                        "const X: u8 = size!();", "macro_rules! mk { () => {}; }",
                        "#[derive(Clone, Copy, rust::LooseEq)] struct S;", "use core::clone::Clone; #[derive(Clone)] struct S;"):
            with self.subTest(nothing=nothing):
                self.assertEqual(c.public_functions(nothing), 0)

    def test_text_that_reads_two_ways_stops_the_file(self):
        # A contract holds AnTT, where `//` and `/*` are plain words, and a quote or a brace in a comment opens nothing.
        for text in ('{ x -- "\n}', "{ x -- }\n}", "{ x {- { -} }", '{ x {- {- " -} -} }', "{ x -- /*\n}", "{ let // = x in x }",
                     "{ let /* = x in x }", "{ let */ = x in x }", '{ r"a" }', "{ x '{' }", '{ "a\n" }', "{ «\"» }", "{ {- }"):
            for head in ("fn f() ensures ", "fn f() ensures* ok ", "ghost n: ", "ghost n = ", "ghost n: { x } = ", "ghost ",
                         "fn f() { prove! ", 'fn f() for "x" '):
                with self.subTest(text=text, head=head), self.assertRaisesRegex(ValueError, "contract.* on line [12]"):
                    c.strip_comments(head + text)

    def test_comments_follow_the_language_they_are_in(self):
        for text, hidden in (("fn f() ensures { x -- it's fine\n}", "-- it's fine"), ("fn f() ensures { x {- plain -} }", "{- plain -}"),
                             ("fn f() ensures { x } /* { */ { 1 }", "/* { */"), ('struct S { a: u8 } // -- "', '// -- "'),
                             ("fn f() ensures { x--y }", ""), ("const K: i32 = 5 --1; mk!(pub);", ""),
                             ("fn f() { if --y == y { x } else { {-1} } }", "")):
            with self.subTest(text=text):
                self.assertEqual(c.strip_comments(text), text.replace(hidden, " " * len(hidden)) if hidden else text)

    def test_a_type_named_like_a_clause(self):
        source = ("struct spec { a: u8 }\nfn mk() -> spec {\n    spec { a: 1 }   // it's one\n}\nfn lent<'a>(s: &'a spec) -> &'a spec\n"
                  "    requires { ⊤ }\n    ensures named { ⊤ }\n{ s }\nfn far() -> shapes::io { shapes::io { a: 1 } }\n"
                  "pub fn next(x: u8) -> u8 ensures { result ≡ x } { x }\n")
        code = c.strip_comments(source)
        self.assertNotIn("it's", code)
        self.assertEqual([(f.name, f.has_requires, f.has_ensures, f.half_read, source[f.body_open:f.end][:9]) for f in c.read_functions(source, private=True)],
                         [("mk", False, False, False, "{\n    spe"), ("lent", True, True, False, "{ s }"), ("far", False, False, False, "{ shapes:"),
                          ("next", False, True, False, "{ x }")])

    def test_two_clauses_in_a_row_that_couplet_does_not_read(self):
        for clauses in ("ghost a: { ℕ } ghost b: { ℕ } requires { x < 9 } ensures { result ≡ x }", "ensures { result ≡ x } ghost a: { ℕ } ghost b′ : { ℕ }",
                        "requires { x < 9 } ghost a: { ℕ } ghost b: { ℕ } ensures { result ≡ x }", 'ensures { result ≡ x } for "C" { ⊤ } for "C" { ⊤ }'):
            with self.subTest(clauses=clauses):
                f, = c.read_functions(c.strip_comments(f"pub fn f(x: u8) -> u8 {clauses} {{ x }}"), bare=True)
                self.assertTrue(f.half_read)
        for item in ("ghost limit: { ℕ } = { 3 };", "ghost { from Rattle.x.specs use room };", "ghost fn helper() {}"):   # the next item is no clause
            with self.subTest(item=item):
                f = c.read_functions(f"pub fn f(x: u8) -> u8 ensures {{ result ≡ x }} {{ x }}\n{item}")[0]
                self.assertEqual((f.half_read, f.skip), (False, None))

    def test_code_that_depends_on_the_test_build(self):
        same = "pub fn f(x: u8) -> u8 ensures { result ≡ x } { x }\n"
        for extra, plain in (("#[cfg(test)]\nmod tests;\n", True), ("#[cfg(test)]\nmod tests { fn g() {} }\n", True),
                             ("#[cfg(test)]\nmacro_rules! m { () => {} }\n", False), ("#[cfg(test)]\nm!();\n", False),
                             ("#[ cfg(test)] fn g() {}\n", False), ("#[cfg_attr(test, total)] fn g() {}\n", False),
                             ('// #[cfg(test)] fn g()\n', True)):
            with self.subTest(extra=extra):
                self.assertEqual(c.differs_in_tests(extra + same), not plain)

    def test_clauses_couplet_does_not_read(self):
        for clause, why in (("requires io { ⊥ }", "memory or IO"), ("requires* { x }", "memory or IO"),
                            ("ensures* { x }", "memory or IO"), ("requires* io { x }", "memory or IO"),
                            ("always io { x }", "memory or IO"), ("ensures io grows { x }", "memory or IO"),
                            ("spec { x }", "spec clause"), ("ghost n: { ℕ }", "can't read one of its clauses"),
                            ("panics_only_if { ⊥ }", None), ("requires small { x < 9 }", None)):
            with self.subTest(clause=clause):
                f, = c.read_functions(f"pub fn f(x: u8) -> u8 ensures {{ result ≡ x }} {clause} {{ x }}\npub struct S {{}}")
                self.assertEqual(f.skip is None, why is None, f.skip)
                if why:
                    self.assertIn(why, f.skip)

    def test_cut_brackets(self):
        self.assertEqual(c.read_shape("(a ⊎ …[90 bytes]… b")[0], "atom")
        self.assertEqual(c.read_shape(None), ("atom", "?"))
        self.assertEqual(c.read_shape("a ⊎ b")[0], "or")


class AllowedInputs(unittest.TestCase):
    def function(self, *params):
        return c.Function("f", list(params), "u8", "", True, True, 0)

    def test_only_unit_itself_is_unit(self):
        for text in ("Unit", "Unit {𝓁}", " Unit {𝓁 ⊔ 𝓁₁} "):
            self.assertTrue(c.is_unit(text), text)
        for text in ("UnitLike 0 0", "Unit.x", "Unit × (x < x)", "Unit {𝓁} × (x < x)", "?", ""):
            self.assertFalse(c.is_unit(text), text)
        self.assertEqual(c.proof_of("UnitLike in_x in_x"), "grind")

    def test_printed_values_come_first_and_must_fit(self):
        f = self.function(("x", "u8"), ("s", "&[u8]"))
        blocks = ["at `in_x` = 5, `length in_s.now` = 3. It read", "at `in_x` = `6`", "at `in_x` = 256"]
        found = c.allowed_inputs(f, "Path ℕ in_x 5", blocks)
        self.assertEqual(found[:2], [{"x": 5, "s": [0, 0, 0]}, {"x": 6, "s": []}])
        self.assertTrue(all(at["x"] < 256 and len(at["s"]) <= c.SLICE_LIMIT for at in found))

    def test_numbers_in_requires_are_tried_with_their_neighbours(self):
        f = self.function(("x", "u16"), ("y", "usize"))
        found = c.allowed_inputs(f, "(1000 ≤ in_x) × (in_y ≤ 70)", [])
        for at in ({"x": 1000, "y": 1000}, {"x": 1001, "y": 0}, {"x": 0, "y": 71}, {"x": 3, "y": 3}):
            self.assertIn(at, found)
        self.assertLessEqual(len(found), 80)

    def test_each_number_in_the_contract_is_tried_after_a_refusal(self):
        # The list has an end, and here the neighbours of 9 and 100 would fill it.
        f, at = self.function(("x", "u32"), ("y", "u32"), ("z", "u32")), {"x": 500, "y": 0, "z": 0}
        self.assertIn(at, c.allowed_inputs(f, "(in_y < 9) × (in_z < 100) × (in_x ≤ 500)", [], small=()))
        # AnTT leaves out the middle of a long contract, but the source has it. A number can have any length there.
        f.clauses_text = f"ensures {{ (y < 9) × (x ≤ 500) × (x < {'9' * 5000}) × (z < 100) }}"
        self.assertIn(at, c.allowed_inputs(f, "(in_y < 9) × …[5027 bytes]… (in_z < 100)", [], small=()))

    def test_a_number_is_also_the_first_item_of_a_list(self):
        """Then a contract about the sum of a list, or about its largest item, meets the number it names."""
        f = self.function(("s", "&[u8]"), ("a", "[u16; 3]"))
        found = c.allowed_inputs(f, "specs.sum in_s.now ≢ 77", [])
        for at in ({"s": [77], "a": [0, 0, 0]}, {"s": [], "a": [78, 0, 0]}):
            self.assertIn(at, found)
        found = c.allowed_inputs(f, "specs.sum in_s.now ≢ 300", [])
        self.assertIn({"s": [], "a": [300, 0, 0]}, found)
        self.assertNotIn([300], [at["s"] for at in found])   # no byte is 300

    def test_a_list_takes_no_place_from_a_number(self):
        # `cases/holes` has a contract like this one. The list of inputs has an end, and each number goes into `s` twice.
        f, numbers = self.function(("x", "u64"), ("s", "&[u8]")), [*range(20, 40, 2), 91]
        f.clauses_text = " ".join(f"(x ≢ {n})" for n in numbers)
        found = c.allowed_inputs(f, "Unit", [], small=())
        for n in numbers:
            self.assertIn({"x": n, "s": []}, found)

    def test_no_parameters(self):
        self.assertEqual(c.allowed_inputs(self.function(), "0 < 1", []), [{}])


class Answers(unittest.TestCase):
    """"At most one result" is true of a contract no result can meet. So a ONE-LINER needs a result that passes at every
    input Couplet tries, unless requires rules that input out."""

    tried = [(0,), (1,), (255,)]   # the inputs for one u8

    def check(self, crate="cases/no_answer", only="fine", passes=lambda x: x, finds=(), refutes=(), allows=None, attempt=None,
              hint=None, stop=None, everywhere=False, doubt=None, shut=None):
        """A small AnTT for functions of numbers and bools. At an input, only the result passes(x) meets ensures, and None means that
        nothing does. grind finds that result by itself at the inputs in `finds`. It sees that nothing passes at those in
        `refutes`. `allows` says what requires allows, and AnTT sees that only once it unfolds `shut`. No other proof works before it
        unfolds `hint`. Build number n says stop[n].
        Asked about every input at once, it says yes if `everywhere`, and else `doubt`."""
        self.builds = []

        def refusal(lemma):
            kind = re.match(r"pub couplet-(some|answer|impossible|allowed|every|direct|[a-z]+)", lemma)[1]
            proof = lemma.split(" = ")[-1]
            values = re.search(r"-requires ct cc((?: \(\w+\))+)", lemma)
            at = tuple(v == "true" if v in ("true", "false") else int(v) for v in re.findall(r"\w+", values[1])) if values else ()
            allowed = allows is None or not at or allows(*at)
            right = passes(*at) if at else None
            if kind == "some" and "absurd" in proof:
                return "no" if allowed else None
            if hint and (kind in ("some", "answer", "every", "direct") or "grind (rgr0" in proof) and f"unfolding {hint}\n" not in lemma:
                return f"write the line `unfolding {hint}` under the signature, as its one such line"
            if shut and kind == "allowed" and f"unfolding {shut}\n" not in lemma:
                return f"these don't unfold here, and an `unfolding` line may name them: `RattleSpecs.ThisTarget.usize_bits`, `{shut}`"
            if kind == "impossible" and "grind (rgr0" in proof:
                return None if allowed and at in refutes else f"it fails at `res_r` = {right or 0}. It read"
            if kind in ("every", "direct") and doubt and not everywhere:
                return doubt
            result = re.search(r"-ensures ct cc(?: \(\w+\))+ \((\d+)\)", lemma)
            refused = {"vacuous": True, "impossible": True, "confirm": "confirm-attempt" not in lemma, "unique": attempt, "allowed": not allowed,
                       "every": not everywhere, "direct": not everywhere,
                       "some": right is None or at not in finds,
                       "answer": not allowed or not result or int(result[1]) != right}
            return "it fails at `res_r` = 77. It read" if refused.get(kind) else None

        def build(copy, target, timeout):
            text = (copy / "proofs/Couplet.antt").read_text()
            self.builds.append(text)
            if len(self.builds) == 1:
                refusal_of = "computed as far as they go, the two types are `⊥` (expected) and `{}` (found)".format
                said = errors(text, "couplet-probe").split("error: refused")
                requires = "Unit" if allows is None else "in_x ≤ in_x"
                return False, said[0] + "".join("error: " + refusal_of(["Unit", requires][n % 2]) + part for n, part in enumerate(said[1:])), 0
            if stop and len(self.builds) in stop:
                return False, stop[len(self.builds)], 0
            lines, said = text.splitlines(), []
            for n, line in enumerate(lines, 1):
                if line.startswith("pub couplet-") and (why := refusal("\n".join(lines[n - 1:n + 2]).rstrip())):
                    said.append(f"error: {why}\n --> Couplet.antt:{n}:1\n")
            return not said, "".join(said) + f"found {len(said)} errors", 0

        attempts = [dict(attempt, refused_before_build=None)] if attempt else []
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder)), \
                patch.object(c, "ATTEMPT_LOG", Path(folder) / "log"), patch.object(c, "build", build), \
                patch.object(c, "load_attempts", return_value=attempts):
            report = c.check_crate(c.HERE / crate, witness=False, only=only, log=lambda _: None)
        self.assertEqual(report["final_build"], "passed")
        return report["functions"][0]

    def asked(self, kind, builds=None):
        """The inputs that lemmas of this kind are about."""
        found = re.findall(rf"^pub couplet-{kind}\S+ .*?-requires ct cc \((\d+)\)", "\n".join(builds or self.builds), re.M)
        return sorted(map(int, found))

    def test_a_result_at_one_input_is_not_enough(self):
        nearly = lambda x: None if x == 255 else x
        entry = self.check(passes=nearly, finds=self.tried)
        self.assertEqual((entry["verdict"], entry.get("reason"), entry.get("example")), ("unknown", "no_answer", {"x": 255}))
        self.assertIn("at most one result passes, but Couplet found no result that does at x=255", c.detail_of(entry))
        self.assertNotIn("answer", entry)
        self.assertEqual(self.asked("", self.builds[-1:]), [])
        # When grind sees that nothing passes there, it's impossible.
        entry = self.check(passes=nearly, finds=self.tried, refutes=[(255,)])
        self.assertEqual((entry["verdict"], entry["strategy"], entry["example"]), ("impossible", "grind", {"x": 255}))
        self.assertEqual(self.asked("", self.builds[-1:]), [255])

    def test_every_input_is_proved_again_at_the_end(self):
        for finds in (self.tried, self.tried[:1], ()):   # what grind doesn't find by itself gets tried
            entry = self.check(finds=finds)
            self.assertEqual((entry["verdict"], entry["answer"]), ("tight", {"inputs": {"x": 0}, "result": 0}))
            self.assertIn("a result confirmed at every allowed input tried, other inputs weren't checked", entry["existence"])
            self.assertEqual(self.asked("(?:some|answer)", self.builds[-1:]), [0, 1, 255])
            self.assertEqual(["use usize_bits_cases\n" in build for build in self.builds], [False] * 2 + [True] * len(self.builds[2:]))
        self.assertIn("→ (1 < 256) × (1 < 256) × (fine-requires ct cc (1)) × (fine-ensures ct cc (1) (1))\n", self.builds[-1])
        self.assertEqual(self.asked("impossible", self.builds[1:2]), [0, 1, 255])

    def test_the_inputs_after_the_first_27_count_too(self):
        # `off` is the first of four parameters, so the first 27 inputs never change it.
        finds = list(itertools.product((False, True), *[(0, 1, 255)] * 3))
        entry = self.check("cases/sometimes", "first_of_four", finds=finds, passes=lambda off, a, b, c: None if off else a)
        self.assertEqual((entry["verdict"], entry.get("example")), ("unknown", {"off": "true", "a": 0, "b": 0, "c": 0}))

    def test_the_usual_case_takes_one_build(self):
        # omega named 77 when it refused to call the contract impossible, so that goes first.
        entry = self.check(passes=lambda x: 77, finds=self.tried)
        self.assertEqual((entry["verdict"], entry["answer"]["result"]), ("tight", 77))
        self.assertEqual(len(self.builds), 4)   # probe, check, answer, final
        # omega's 77 is wrong here. grind names 99, and that goes next.
        self.assertEqual(self.check(passes=lambda x: 99)["answer"]["result"], 99)
        self.assertEqual(len(self.builds), 6)

    def test_every_input_at_once(self):
        entry = self.check(everywhere=True)
        self.assertEqual((entry["verdict"], entry["answer"]), ("tight", {"inputs": {"x": 0}, "result": 0}))
        self.assertEqual(entry["existence"], "a result exists for every allowed input")
        self.assertEqual(c.detail_of(entry), "exact equality proved by omega")
        self.assertEqual(self.asked("(?:some|answer)", self.builds[-1:]), [0])   # one result to show is still needed
        self.assertIn(" → in_x < 256 → fine-requires ct cc in_x → ((res_r : ℕ) → res_r < 256 → fine-ensures ct cc in_x res_r → ⊥) → ⊥\n",
                      self.builds[-1])
        # A spec that has to be unfolded first costs one more build.
        entry = self.check(everywhere=True, hint="Rattle.demo.specs.low")
        self.assertEqual(entry["existence"], "a result exists for every allowed input")
        self.assertIn("\nunfolding Rattle.demo.specs.low\ncouplet-every", self.builds[-1])

    def test_the_input_that_a_refusal_names_is_tried(self):
        # Nothing passes at 71, and 71 isn't one of the usual inputs.
        hole, doubt = lambda x: None if x == 71 else x, "it fails at `in_x` = `71`"
        entry = self.check(passes=hole, finds=self.tried, refutes=[(71,)], doubt=doubt)
        self.assertEqual((entry["verdict"], entry["example"]), ("impossible", {"x": 71}))
        entry = self.check(passes=hole, finds=self.tried, doubt=doubt)
        self.assertEqual((entry["verdict"], entry["reason"], entry["example"]), ("unknown", "no_answer", {"x": 71}))
        # A refusal is not a verdict. With a result at 71 the function stays a ONE-LINER, and says what was checked.
        entry = self.check(finds=[*self.tried, (71,)], doubt=doubt)
        self.assertEqual(entry["verdict"], "tight")
        self.assertIn("a result confirmed at every allowed input tried, other inputs weren't checked", entry["existence"])
        self.assertEqual(c.detail_of(entry), "exact equality proved by omega; a result exists at the inputs tried, others weren't checked")   # in the table too
        self.assertEqual(self.asked("(?:some|answer)", self.builds[-1:]), [0, 1, 71, 255])

    def test_an_input_that_couplet_cannot_try(self):
        # This crate doesn't name its target, so Couplet only tries numbers that fit 32 bits.
        entry = self.check("cases/both_widths", "two_more", passes=lambda n: n + 2, allows=lambda n: True, doubt="it fails at `in_len` = `5000000000`")
        self.assertEqual((entry["verdict"], entry["reason"]), ("unknown", "no_answer"))
        self.assertIn("maybe none does at len = 5000000000", entry["why"])
        # It's the same when AnTT stops at its own limit and says that the goal may hold: Couplet can't tell.
        entry = self.check("cases/both_widths", "two_more", passes=lambda n: 7, allows=lambda n: True,
                           doubt="`grind` stopped at its own limit of splits in one case, so the\n goal may hold. It fails at `in_len` = `5000000000`")
        self.assertEqual((entry["verdict"], entry.get("reason")), ("unknown", "no_answer"))
        f = c.Function("f", [("s", c.SLICE), ("x", "u8")], "u8", "", True, False, 0)
        self.assertEqual(c.out_of_reach(f, ["`length in_s.now` = `97`"]), "length s.now = 97")
        self.assertIsNone(c.out_of_reach(f, ["`length in_s.now` = `96`, `in_x` = `255`"]))
        # Only a usize may be too big to try. Any u64 can be tried.
        for ty, far in (("usize", "n = 5000000000"), ("u64", None)):
            self.assertEqual(c.out_of_reach(c.Function("f", [("n", ty)], "u8", "", True, False, 0), ["`in_n` = `5000000000`"]), far)
        # A signed number is shown as a person writes it, not by the number inside.
        f = c.Function("f", [("x", "isize"), ("b", "bool")], "u8", "", True, False, 0)
        cases = c.contract_cases(f, {})
        for case, far in (("(negsuc in_x-0)", "x = -3000000001"), ("(pos in_x-0)", "x = 3000000000")):
            self.assertEqual(c.out_of_reach(f, [f"9 | couplet-everya-f ct cc {case} in_b rg0 hq = grind (rg0)\n it fails at `in_x-0` = `3000000000`"], cases), far)

    def test_a_few_inputs_are_not_enough_for_the_newer_types(self):
        with patch.object(c, "has_first_types", return_value=False):   # as if the function took an Option, say
            entry = self.check(finds=self.tried)
            self.assertEqual((entry["verdict"], entry["reason"], entry.get("example")), ("unknown", "no_answer", None))
            self.assertIn("AnTT couldn't prove that one does at every allowed input. Mark the function #[total] if you can: then Rattle's own proof counts", c.detail_of(entry))
            self.assertNotIn("answer", entry)
            self.assertEqual(self.asked("", self.builds[-1:]), [])
            self.assertEqual(self.check(everywhere=True)["verdict"], "tight")

    def test_a_struct_without_field_names_is_a_newer_type(self):
        # Couplet couldn't read `struct P(u64)` at first. So there a few inputs aren't enough either, not even with only numbers in it.
        for source, first in (("pub struct P { pub a: u64 }", True), ("pub struct P { a: u8, b: bool }", True), ("pub struct P(pub u64);", False),
                              ("pub struct P(u8, bool);", False), ("pub struct W(u8); pub struct P { w: W }", False)):
            for signature in ("f(x: P) -> u8", "f(x: u8) -> P", "f(s: &[u8], x: P) -> bool"):
                with self.subTest(source=source, signature=signature):
                    f, = c.read_functions(f"{source} pub fn {signature} ensures {{ true }} {{ loop {{}} }}")
                    self.assertEqual((f.skip, c.has_first_types(f)), (None, first))
        # Its hash stays what it was, or an accepted contract would come out REVISED.
        f, = c.read_functions("pub struct Wrap(pub u64); pub fn f(x: Wrap) -> u64 ensures { true } { loop {} }")
        self.assertEqual(c.contract_hash("same", f, []), "full2-6e2818d94d7c27fa91e6392399c9ec6e")
        self.assertEqual(c.saved_text(f, "res_r ≡ Some in_x ⊎ None", []), "res_r ≡ some in_x ⊎ none")
        # And so do its guesses, see test_clauses_with_names_add_no_guess_for_the_first_types.
        guesses = []
        for source in ("pub struct P { pub a: u64 }", "pub struct P(pub u64);"):
            f, = c.read_functions(f"{source} pub fn f(x: P, at: usize) -> usize ensures {{ true }} {{ loop {{}} }}")
            guesses.append(self.guesses(f, "Lift {0, 𝓁} record {few : res_r ≤ 8; next : (res_r < 8) → (res_r ≤ in_at)}"))
        self.assertEqual(guesses, [["in_x.a", "in_at", "0", "8"], ["in_x.field-0", "in_at", "0", "8"]])

    def guesses(self, f, said):
        """What Couplet hands grind as likely results when AnTT prints `said` for the contract."""
        return c.answers_to_suggest(f, c.contract_cases(f, {("probe-req", "f"): "Unit", ("probe-ens", "f"): said})[0])

    def test_guesses_solve_for_the_result(self):
        f = c.Function("f", [("x", "u8"), ("y", "u8")], "u8", "", True, False, 0)
        for said, term in (("Path ℕ res_r (in_x + 1)", "(in_x + 1)"), ("(res_r * 3) ≤ in_x", "(in_x / 3)"), ("Path ℕ (res_r + in_y) in_x", "(in_x - in_y)"),
                           ("(in_x < 5) → (Path ℕ res_r 9)", "9"), ("(Path ℕ res_r in_x) ⊎ (Path ℕ res_r (min in_x in_y))", "(min in_x in_y)")):
            with self.subTest(said=said):
                self.assertIn(term, self.guesses(f, said)[:4])

    def test_clauses_with_names_add_no_guess_for_the_first_types(self):
        # In another order AnTT refuses the same lemma, but names another input, or none. That moved five published verdicts.
        for said in ("Lift {0, 𝓁} record {few : res_r ≤ 8; next : (res_r < 8) → (res_r ≤ in_at)}",
                     "Lift {0, 𝓁} (record {few : res_r ≤ 8} × (res_r ≤ in_at))"):
            for ty, terms in ((c.SLICE, ["in_at", "0", "8"]), ("Vec<u8>", ["8", "in_at", "0"])):
                with self.subTest(said=said, ty=ty):
                    self.assertEqual(self.guesses(c.Function("f", [("s", ty), ("at", "usize")], "usize", "", True, False, 0), said), terms)

    def test_guesses_use_only_known_names(self):
        # The guesses come from the text of someone else's contract.
        f = c.Function("f", [("x", "u8")], "u8", "", True, False, 0)
        for said in ("Path ℕ res_r (evil in_x)", "Path ℕ res_r Rattle.demo.specs.secret", "Path ℕ res_r in_y", "Path ℕ res_r (in_x)\n(in_x = 3)",
                     "Path ℕ res_r (λ y. y)", "Path ℕ res_r «in_x»"):
            with self.subTest(said=said):
                for guess in self.guesses(f, said):
                    self.assertRegex(guess, r"\A(?:in_x|\d+)\Z")
        # AnTT reads a digit of another script as a name, and Python as a number.
        self.assertEqual(self.guesses(f, "Path ℕ res_r ३"), self.guesses(f, "Path ℕ res_r secret"))

    def test_a_contract_with_its_middle_left_out(self):
        # AnTT cuts long text, and then a bracket may never close, or close something that isn't there.
        for ret in ("u8", "bool", c.SLICE):
            f = c.Function("f", [("x", "u8")], ret, "", True, False, 0)
            for said in ("(Path Bool res_r (is_le (compare in_x …[140 bytes]… × (", "(((", "Lift {ℕ …", "Path ℕ (res_r + …[9 bytes]… 3", "x) ≤ res_r", ""):
                with self.subTest(ret=ret, said=said):
                    self.assertIsInstance(self.guesses(f, said), list)
        # The last bracket here closes one that opened in the missing part. In a lemma, AnTT would stop at it.
        f = c.Function("f", [("x", "u8")], "u8", "", True, False, 0)
        for said in ("Lift {0, 𝓁} (in_x ≤ 300 × …[88 bytes]… 9 → res_r ≤ 255) × res_r ≤ in_x)", "Lift {0, 𝓁} (in_x ≤ 3…[88 bytes]… 9) × in_x ≤ res_r + 2)"):
            for guess in self.guesses(f, said):
                self.assertTrue(c.balanced_parens(guess), guess)

    def test_the_other_guesses_have_a_limit(self):
        with patch.object(c, "printed_values", return_value={}):   # no refusal names a result
            self.assertEqual(self.check(passes=lambda x: 255)["verdict"], "tight")
        f, guesses = c.Function("f", [(p, "u8") for p in "abcdef"], "u8", "", True, False, 0), []
        def run_all(lemmas, label):
            guesses.append(sum(key[0] == "answer" for key in lemmas.texts))
            return {key: ["no"] for key in lemmas.texts}, None
        places = {("f", k): (f, at, k == 0) for k, at in enumerate(c.sample_inputs(f))}
        c.settle_inputs(places, {"f": ""}, {place: [] for place in places}, {"f": ("Unit", "?", None)}, lambda: c.Lemmas("demo", [f]), run_all)
        self.assertEqual((len(places), guesses), (33, [1, 0, 32, 60]))   # 33 inputs, 3 guesses each

    def test_a_result_nobody_can_name_still_counts(self):
        # AnTT confirms that a result passes, and 99 is never tried.
        entry = self.check(passes=lambda x: 99 if x else 200, finds=self.tried, refutes=())
        self.assertEqual(entry["verdict"], "tight")
        with patch.object(c, "printed_values", return_value={}):
            entry = self.check(passes=lambda x: 99, finds=self.tried)
        self.assertEqual((entry["verdict"], entry["answer"]), ("tight", {"inputs": {"x": 0}, "result": None}))

    def test_requires_can_rule_an_input_out(self):
        entry = self.check(crate="cases/no_input", only="five", allows=lambda x: x in (3, 5), passes=lambda x: 7 if x in (3, 5) else None)
        self.assertEqual((entry["verdict"], entry["allowed_input"], entry["answer"]), ("tight", {"x": 3}, {"inputs": {"x": 3}, "result": 7}))
        self.assertEqual(set(self.asked("answer")), {3, 5})   # no other input needs a result
        self.assertEqual(self.asked("(?:some|answer)", self.builds[-1:]), [*range(17), 255])   # but each one needs its proof
        entry = self.check(crate="cases/no_input", only="five", allows=lambda x: x in (3, 5), passes=lambda x: 7 if x == 3 else None)
        self.assertEqual((entry["verdict"], entry.get("reason"), entry.get("example")), ("unknown", "no_answer", {"x": 5}))

    def test_a_broken_or_slow_build_is_not_no_answer(self):
        for output, reason in (("crash", "build"), ("TIMEOUT", "timeout")):
            for n in (3, 4, 5):
                entry = self.check(stop={n: output})
                self.assertEqual((entry["verdict"], entry["reason"]), ("unknown", reason), n)
                self.assertNotIn("example", entry)

    def test_a_total_function_needs_an_answer_too(self):
        # A body that always runs out of memory meets any contract, even as `#[total]`.
        entry = self.check(crate="cases/no_memory", only="square", passes=lambda x: None)
        self.assertEqual((entry["verdict"], entry["reason"]), ("unknown", "no_answer"))
        entry = self.check(crate="cases/no_memory", only="square")
        self.assertEqual(entry["verdict"], "tight")
        self.assertTrue(entry["existence"].startswith("total and verified; a result confirmed"))
        # Rattle's own proof counts, but not in a crate that can run out of memory on purpose.
        by_rattle = "total and verified; a result exists for every allowed input unless the code runs out of room, by Rattle's proof of #[total]"
        entry = self.check(crate="cases/min_fixed", only="min", passes=min)
        self.assertEqual((entry["verdict"], entry["existence"], c.detail_of(entry)),
                         ("tight", by_rattle, "exact equality proved by omega; a result exists unless the code runs out of room, by Rattle's proof of #[total]"))
        with patch.object(c, "has_first_types", return_value=False):
            entry = self.check(crate="cases/min_fixed", only="min", passes=min)
            self.assertEqual((entry["verdict"], entry["existence"]), ("tight", by_rattle))
            entry = self.check(crate="cases/no_memory", only="square")
            self.assertEqual((entry["verdict"], entry["reason"], entry.get("example")), ("unknown", "no_answer", None))
            self.assertIn("Rattle's proof of #[total] doesn't count here", entry["why"])
            self.assertEqual(self.check(crate="cases/no_memory", only="square", everywhere=True)["verdict"], "tight")
            # A crate can say it for all of its functions, at the top.
            for says, verdict in ((False, "unknown"), (True, "tight")):
                with patch.object(c, "total_on_top", return_value=says):
                    entry = self.check()
                    self.assertEqual((entry["verdict"], entry.get("existence")), (verdict, by_rattle if says else None))

    def test_nearby_saved_pair(self):
        # The new pair passes AnTT, but only the saved pair has two bodies that build.
        nearby = {"inputs": {"x": 0}, "r": 1, "s": 2}
        saved = {"inputs": {"x": 0}, "r": 3, "s": 4}

        def bodies(crate, target, root, f, pair, *args):
            return {str(pair[k]): "accepted" if pair == saved else "refused" for k in ("r", "s")}

        with patch.object(c, "nearby_pairs", return_value=({"sealed": (nearby, "pub couplet-nearby")}, [])), \
                patch.object(c, "build_witness", bodies):
            entry = self.check("cases/always_true", "sealed", attempt=dict(saved, kind="counterexample"))
        self.assertEqual((entry["verdict"], entry["counterexample"]), ("loose", saved))

    def test_a_saved_attempt_needs_an_answer_too(self):
        attempt = {"body": "omega (hr, hs)", "unfolding": "Rattle.demo.specs.room", "imports": ["from Rattle.demo.specs use room"]}
        entry = self.check(attempt=attempt, passes=lambda x: None)
        self.assertEqual((entry["verdict"], entry["reason"]), ("unknown", "no_answer"))
        entry = self.check(attempt=attempt, hint=attempt["unfolding"])   # the answer may look where the attempt looks
        self.assertEqual((entry["verdict"], entry["answer"]["result"]), ("tight", 0))
        self.assertEqual(self.asked("answer", self.builds[-1:]), [0, 1, 255])
        first = next(build for build in self.builds if "pub couplet-some" in build)   # from the start, with its imports
        self.assertEqual(first.count("\nunfolding Rattle.demo.specs.room\ncouplet-"), 6)
        self.assertIn("\nfrom Rattle.demo.specs use room\n", first)

    def test_a_refusal_can_say_what_to_unfold(self):
        hint = "Rattle.demo.specs.low A.b-c"
        entry = self.check(hint=hint, finds=self.tried)
        self.assertEqual((entry["verdict"], entry["answer"]["result"]), ("tight", 0))
        self.assertEqual(self.builds[-1].count(f"\nunfolding {hint}\ncouplet-"), 3)
        with patch.object(c, "printed_values", return_value={}):   # the first guess was right, so it goes again
            self.assertEqual(self.check(hint=hint, finds=self.tried)["answer"], {"inputs": {"x": 0}, "result": 0})
            self.assertEqual(self.check(hint=hint, finds=self.tried, passes=lambda x: 200)["verdict"], "tight")
        self.assertEqual(self.check(hint=hint, refutes=self.tried, passes=lambda x: None)["verdict"], "impossible")
        for names in ("low = refl", "low -- x", "low {-", "low; high"):   # only plain names go into a proof
            self.assertEqual(self.check(hint=names, finds=self.tried)["reason"], "no_answer")
            self.assertNotIn("unfolding", "".join(self.builds))

    def test_an_allowed_input_that_only_shows_inside_a_spec(self):
        five = dict(crate="cases/no_input", only="five", passes=lambda x: 7 if x in (3, 5) else None)
        entry = self.check(allows=lambda x: x in (3, 5), shut="Rattle.no_input.specs.go", **five)
        self.assertEqual((entry["verdict"], entry["allowed_input"]), ("tight", {"x": 3}))
        self.assertIn("\nunfolding Rattle.no_input.specs.go\ncouplet-allowed", self.builds[-1])   # the last build looks there too
        self.assertTrue(any("\nunfolding Rattle.no_input.specs.go\ncouplet-everya" in text for text in self.builds))   # and so does the next question
        entry = self.check(allows=lambda x: False, shut="Rattle.no_input.specs.go", **five)
        self.assertEqual((entry["verdict"], entry["reason"]), ("unknown", "no_input"))

    def test_names_to_unfold(self):
        write = "write the line `unfolding {}` under the signature, as its one such line".format
        lists = "these don't unfold here, and an `unfolding` line may name them: {}".format
        for refusal, before, after in ((write("A.b C-d"), "", "A.b C-d"), (write("A.b"), "E.f", "E.f A.b"), (write("A.b"), "A.b", "A.b"),
                                       (write("A.b = refl"), "", ""), (lists("`RattleSpecs.ThisTarget.usize_bits`, `X.specs.go`"), "A.b", "A.b X.specs.go"),
                                       (lists("`RattleSpecs.ThisTarget.usize_bits`"), "A.b", "A.b"), (lists("`x -- y`"), "", ""), ("no proof", "A.b", "A.b")):
            with self.subTest(refusal=refusal):
                self.assertEqual(c.names_to_unfold([refusal], before), after)

    def test_a_result_that_antt_works_out(self):
        refusal = "computed as far as they go, the two types are `⊥` (expected) and `Lift {{0, 𝓁}} ({})` (found)".format
        for ret, said, result in (("u64", "Path ℕ res_r 2202906307356721367", 2202906307356721367), ("bool", "Path Bool res_r true", "true"),
                                  ("Option<u8>", "Path (Option ℕ) res_r (Some 5)", ["Some", 5]), ("u8", "Path ℕ res_r 256", None),
                                  ("(u8, u8)", "Path (ℕ × ℕ) res_r (5, 7)", {"0": 5, "1": 7}), ("(u8, u8)", "Path ℕ res_r.0 5 × Path ℕ res_r.1 7", {"0": 5, "1": 7}),
                                  ("u64", "Path ℕ res_r (go 0 1)", None), ("Option<u8>", "Path (Option ℕ) res_r (Some (go 1))", None),
                                  ("(u8, u8)", "Path ℕ res_r.0 5 × Path ℕ res_r.1 (go 1)", None)):   # half an answer isn't one
            with self.subTest(said=said):
                f = c.Function("f", [("x", "u8")], ret, "", True, False, 0)
                self.assertEqual(c.worked_out(f, [refusal(said)]), [] if result is None else [result])
        # It's asked about as soon as it's known, with a tactic that computes with numbers that big. Every other question is refused.
        f, asked = c.Function("f", [("x", "u8")], "u64", "", True, False, 0), []
        def run_all(lemmas, label):
            asked.append(label)
            return {key: [refusal("Path ℕ res_r 987654321987654321")] for key, text in lemmas.texts.items()
                    if not ("(987654321987654321)" in text and text.endswith("record { lower = search (arith) })"))}, None
        found, _, every, *_ = c.settle_inputs({("f", 0): (f, {"x": 9}, True)}, {"f": ""}, {("f", 0): []},
                                             {"f": ("Unit", "Lift {0, 𝓁} (Path ℕ res_r (go in_x))", None)}, lambda: c.Lemmas("demo", [f]), run_all)
        self.assertEqual((found[("f", 0)]["result"], every, asked[-1]), (987654321987654321, {}, "answer-d"))
        text = c.value_lemma(f, {"x": 9}, 0, "A.b")   # wrong on purpose, so that AnTT prints the result
        self.assertTrue(text.endswith("f-ensures ct cc (9) res_r → ⊥\nunfolding A.b\ncouplet-value0-f ct cc res_r = λ h. h"), text)

    def test_a_result_that_nobody_has_to_print(self):
        f = c.Function("f", [("s", "&[u8]")], "Vec<u8>", "", True, False, 0)
        text = c.spelled_lemma(f, {"s": [7]}, "record { lower = refl }", "c0", "A.b")
        self.assertIn("(res_r : List (ℕ)) × (f-ensures ct cc (record { now = 7 ∷ [] }) res_r) × (2 * length res_r < 2 ^ usize_bits) × "
                      "(ItemsEnded {0} (ℕ) (λ item. (item < 256)) res_r)\nunfolding replicate A.b\n", text)
        self.assertTrue(text.endswith("ct cc hq = (_, record { lower = refl }, search (arith, usize_bits_cases), search (arith, usize_bits_cases))"), text)
        self.assertIn(" → ItemsEnded {0} (ℕ) (λ item. (item < 256)) res_r → f-ensures", c.impossible_lemma(f, {"s": [7]}, "Unit", "0", True))
        def ask(ret, says, fine=()):
            # The kinds that each build asks about the first input, which has to be shown, and about the second. Then the answers.
            f, builds = c.Function("f", [("x", "u8")], ret, "", True, False, 0), []
            def run_all(lemmas, label):
                builds.append([[key[0] for key, text in lemmas.texts.items() if key[0][:5] != "every" and f" ct cc ({x})" in text] for x in (3, 4)])
                return {key: ["no"] for key in lemmas.texts if key[0] not in fine}, None
            places = {("f", k): (f, {"x": 3 + k}, k == 0) for k in (0, 1)}
            found = c.settle_inputs(places, {"f": ""}, {place: [] for place in places}, {"f": ("Unit", f"Lift {{0, 𝓁}} ({says})", None)}, lambda: c.Lemmas("demo", [f]), run_all)[0]
            return builds, found
        # For a list it's the first question. A yes is enough where the result doesn't have to be shown.
        builds, found = ask("Vec<u8>", "Path (List ℕ) res_r (go in_x)", fine=("spelled",))
        self.assertEqual((builds[0][0][0], builds[0][1], [second for _, second in builds[1:] if second]), ("spelled", ["spelled"], []))
        self.assertIsNone(found[("f", 1)]["result"])
        builds, found = ask("Vec<u8>", "Path (List ℕ) res_r (go in_x)", fine=("spelled", "answer"))
        self.assertEqual((builds[1][0], found[("f", 0)]["key"][0], found[("f", 1)]["key"][0]), ([], "answer", "spelled"))
        # grind finds most numbers by itself, so there it comes later. And some contracts spell nothing out.
        builds, _ = ask("u64", "Path ℕ res_r (go in_x)")
        self.assertEqual([second[:2] for _, second in builds if second][:2], [["some"], ["spelled", "impossible-grind"]])
        self.assertNotIn("spelled", str(ask("Vec<u8>", "length res_r ≡ 5")[0]))

    def test_two_leads_about_one_result(self):
        # One clause says 0 for some other input. That's what AnTT spells out here, and grind names the result that passes.
        f, asked = c.Function("f", [("x", "u8")], "u32", "", True, False, 0), []
        def run_all(lemmas, label):
            asked.extend(key[0] for key, text in lemmas.texts.items() if label == "answer-d" and " ct cc (9) (" in text)
            said = {"value": "computed as far as they go, the two types are `⊥` (expected) and `Lift {0, 𝓁} (in_x ≡ 0 → Path ℕ res_r 0)` (found)",
                    "impossible-grind": "the goal fails, at `res_r` = `1000000`"}
            return {key: [said.get(key[0], "no")] for key, text in lemmas.texts.items() if not (key[0] == "answer" and "(1000000)" in text)}, None
        found = c.settle_inputs({("f", 0): (f, {"x": 9}, True)}, {"f": ""}, {("f", 0): []}, {"f": ("Unit", "Lift {0, 𝓁} (in_x ≡ 0 → Path ℕ res_r 0)", None)},
                                lambda: c.Lemmas("demo", [f]), run_all)[0]
        self.assertEqual((found[("f", 0)]["result"], asked), (1000000, ["worked-out", "answer"]))

    TWO_SIDED = "pub fn f(x: u32, s: &[u8]) -> u32 ensures { result ≡ x } ensures few { length s.now < 9 } " \
                "ensures { (x < 5) × (result < 7) × (x ≢ 3) } ensures { x < 5 → result ≡ 3 × x ≡ 9 } { x }"

    def test_the_parts_of_a_contract(self):
        f, one = c.read_functions(self.TWO_SIDED + " pub fn g(x: u8) -> u8 ensures { result ≡ x } { x }")
        parts = [(".lower.value", "result ≡ x"), (".lower.few", "length s.now < 9"), (".lower.unnamed-3.0", "x < 5"), (".lower.unnamed-3.1", "result < 7"),
                 (".lower.unnamed-3.2", "x ≢ 3"), (".lower.unnamed-4", "x < 5 → result ≡ 3 × x ≡ 9")]
        self.assertEqual(c.said_by(f"Lift {{0, 𝓁}} ({c.ensures_in_source(f)})"), parts)
        self.assertEqual(c.said_by(f"Lift {{0, 𝓁}} ({c.ensures_in_source(one)})"), [(".lower", "result ≡ x")])
        self.assertEqual(c.said_by("Lift {0, 𝓁} (Path ℕ res_r in_x × suc in_x ≤ 5)"), [(".lower.0", "Path ℕ res_r in_x"), (".lower.1", "suc in_x ≤ 5")])

    def test_a_proof_that_reads_the_result_off(self):
        for said, proof in (("Lift {0, 𝓁} (Path ℕ res_r (go in_x))", "record { lower = refl }"), ("Lift {0, 𝓁} (res_r ≤ 5)", None),
                            ("Lift {0, 𝓁} record {value : Path ℕ (go in_x) res_r; few : res_r ≤ 5}", "record { lower = record { value = refl; few = omega } }"),
                            ("Lift {0, 𝓁} (in_x ≤ 5 × Path (Option ℕ) (Some res_r-0) (go in_x))", "record { lower = (omega, refl) }"),
                            ("Lift {0, 𝓁} (result ≡ go x × (result < 9))", "record { lower = (refl, omega) }"),
                            # AnTT takes `a × b × c` as one flat triple, and only brackets make a pair inside it.
                            ("Lift {0, 𝓁} (Path ℕ res_r.0 in_x × res_r.1 ≤ 5 × Path ℕ (go in_x) res_r.1 × in_x ≤ 9)", "record { lower = (refl, omega, refl, omega) }"),
                            ("Lift {0, 𝓁} (Path ℕ res_r.0 in_x × (res_r.1 ≤ 5 × Path ℕ (go in_x) res_r.1))", "record { lower = (refl, (omega, refl)) }"),
                            ("Lift {0, 𝓁} (Path ℕ (go res_r) in_x)", None), ("Lift {0, 𝓁} (in_x ≤ 5 → Path ℕ res_r in_x)", None),
                            ("Lift {0, 𝓁} (Path ℕ res_r in_x × in_x ≤ 5 → in_x ≤ 9)", None)):
            with self.subTest(said=said):
                self.assertEqual(c.read_off(said, "omega"), proof)
        # AnTT cut these two in the middle: one has a bracket too many, and one a name in two pieces. The source has it all.
        whole = "Lift {0, 𝓁} (record {value : (result ≡ go x); few : (result < 9)})"
        for cut in ("Lift {0, 𝓁} record {value : Path ℕ res_r (go …[88 bytes]… 5) × res_r ≤ 9)}",
                    "Lift {0, 𝓁} record {value : Path ℕ res_r (go in_x); f…[88 bytes]…w : res_r ≤ 9}"):
            self.assertEqual(c.by_formula([cut], whole, "omega"), "record { lower = record { value = refl; few = omega } }")

    def test_a_part_that_speaks_only_of_the_input(self):
        f, = c.read_functions(self.TWO_SIDED)
        cases, long = c.contract_cases(f, {}), "Lift {0, 𝓁} record {value : Path …[99 bytes]… 9}"
        kinds = c.every_lemmas(f, cases, "a", ens=long)
        head = "(res_r : ℕ) → couplet-says (λ (h : f-ensures ct cc in_x in_s res_r). h.lower.{})\n".format
        self.assertEqual([kind for kind in kinds if "alone" in kind], ["every-alone0", "every-alone1", "every-alone2"])
        for i, way in enumerate(("few", "unnamed-3.0", "unnamed-3.2")):
            self.assertIn(head(way), kinds[f"every-alone{i}"])
            self.assertTrue(kinds[f"every-alone{i}"].endswith(" res_r = first_of (omega (usize_bits_cases), grind (rg0, rg1, rg2, hq, usize_bits_cases))"))
        self.assertNotIn("alone", " ".join(c.every_lemmas(f, cases, "a", short=True, ens=long)))
        odd = c.read_functions(self.TWO_SIDED.replace("ensures few", "ensures f--ew"))[0]   # two dashes start a comment in AnTT
        self.assertNotIn("--ew", c.every_lemmas(odd, cases, "a", ens=long)["every-alone0"])
        self.assertIn("record { lower = record { value = refl; few = grind", kinds["every-formula"])
        # What stops the formula is no reason to doubt that some other result passes.
        far = "the goal fails, at `length in_s.now` = 200. It"
        doubts = c.settle_inputs({("f", 0): (f, {"x": 0, "s": []}, True)}, {"f": ""}, {("f", 0): []}, {"f": ("Unit", long, None)}, lambda: c.Lemmas("demo", [f]),
                                 lambda lemmas, label: ({key: [far if key[0] == "every-formula" else "no"] for key in lemmas.texts if key[0] != "answer"}, None))[3]
        self.assertIsNone(c.out_of_reach(f, doubts["f"]))
        for told, why in (("the goal fails, at `length in_s.now` = 200, `2 ^ usize_bits` = 401. It", "length s.now = 200"), ("no", None),
                          ("the goal fails, at `res_r` = 7, `length in_s.now` = 200. It", None), (None, None)):
            def run_all(lemmas, label):
                return {key: [told if "alone" in key[0] else "no"] for key in lemmas.texts if key[0] != "answer" and ("alone" not in key[0] or told)}, None
            found, _, every, doubts, _ = c.settle_inputs({("f", 0): (f, {"x": 0, "s": []}, True)}, {"f": ""}, {("f", 0): []}, {"f": ("Unit", long, None)},
                                                      lambda: c.Lemmas("demo", [f]), run_all)
            # AnTT's yes to such a part says nothing about a result, so it never counts as an answer for every input.
            self.assertEqual((every, c.out_of_reach(f, doubts["f"])), ({}, why))

    def test_a_mark_counts_only_for_the_function_below_it(self):
        head, tail = "#[total]\n", "pub fn f(x: u8) -> u8 ensures { result ≡ x } { x }\n"
        for between, total in (("", True), ("#[inline]\n", True), ("#[inline] #[cold]\n", True),
                               ("#[inline] fn helper() -> u8 { 0 }\n", False), ("#[derive(Drop)] struct One;\n", False)):
            with self.subTest(between=between):
                f, = c.read_functions(head + between + tail)
                self.assertEqual(f.total, total)

    def test_a_crate_can_mark_all_its_functions(self):
        for top, total in (("#![total]\n", True), ("//! Words.\n#![targets(\"x86_64-linux\")]\n#![ total ] mod a;\n", True), ("#![doc = \"]\"]\n#![total]\n", True),
                           ("", False), ("#![total(derives)]\n", False), ("#![total(derives)]\n#![total]\n", False), ("#![never_panics]\n", False),
                           ("#![cfg_attr(test, total)]\n", False), ("// #![total]\n", False), ("#![doc = \"\n#![total]\"]\n", False),
                           ("macro_rules! m { () => { #![total] } }\n", False), ("#[total]\n", False)):
            with self.subTest(top=top):
                self.assertEqual(c.total_on_top(c.strip_comments(top)), total)
        # A function can take that back, or say when it ends in a clause of its own.
        for mark, clause, goes_by_it in (("", "", True), ("#[inline]\n", "requires { x ≡ 1 } ", True), ("#[partial]\n", "", False), ("#[\n    partial\n] /* it may stop */ #[inline]\n", "", False),
                                         ("", "panics_only_if { x ≡ 1 } ", False), ("", "total_if { x ≡ 1 } ", False), ("#[partial] fn g() {}\n", "", True)):
            with self.subTest(mark=mark, clause=clause):
                f = c.read_functions(f"{mark}pub fn f(x: u8) -> u8 {clause}ensures {{ result ≡ x }} {{ x }}\n")[-1]
                self.assertEqual((f.name, f.by_crate, f.total), ("f", goes_by_it, False))

    def test_results_to_try(self):
        f = c.Function("f", [("x", "u8"), ("s", "&[u8]"), ("y", "u8")], "u8", "", True, True, 0)
        at = {"x": 5, "s": [9], "y": 6}
        self.assertEqual(c.results_to_try(f, at, ["at `res_r` = 42, `length in_s.now` = 1", "no values"]), [42, 5, 6, 0, 1, 255])
        self.assertEqual(c.results_to_try(f, at, ["at `res_r` = 256"]), [5, 6, 0, 1, 255])   # 256 is no u8
        same = c.Function("f", [("s", "&[u8]")], "&[u8]", "", True, True, 0)
        self.assertEqual(c.results_to_try(same, {"s": [7, 8]}, ["at `length res_r.now` = 2"])[:3], [[0, 0], [7, 8], []])
        # grind names every byte. AnTT cuts a long list off, and a byte is below 256, so those two don't count.
        for named, first in (("0 ∷ 9 ∷ []", [0, 9]), ("[]", []), ("1 ∷ 2 ∷ …", [7, 8]), ("256 ∷ []", [7, 8])):
            self.assertEqual(c.results_to_try(same, {"s": [7, 8]}, [f"at `res_r.now` = `{named}`"])[0], first)

    def test_every_number_and_bool_changes(self):
        with patch.dict(c.STRUCTS, {"Door": [("a", "u8"), ("shut", "bool"), ("b", "u8")]}):
            f = c.Function("f", [("door", "Door"), ("off", "bool"), ("x", "u8"), ("y", "usize")], "u8", "", True, True, 0)
            found = c.sample_inputs(f)
            self.assertEqual(found[:27], c.candidate_inputs(f))   # so the inputs shown don't change
            self.assertTrue(all(at not in found[:k] for k, at in enumerate(found)))
            self.assertEqual({at["off"] for at in found}, {"false", "true"})
            self.assertEqual({at["x"] for at in found}, {0, 1, 255})
            self.assertEqual({at["door"]["shut"] for at in found}, {"false", "true"})
            self.assertEqual({at["y"] for at in found}, {0, 1, 2 ** 32 - 1})

    def test_a_crate_may_be_for_64_bits_only(self):
        line = '#![targets("x86_64-linux")]\n'
        for source, only in ((line, True), ("// about\n#![total]\n\n" + line + "fn f() {}", True), ("fn f() {}", False),
                             ("// " + line, False), ("/* " + line + "*/", False), ("fn f() {}\n" + line, False),
                             (f"#![doc = r#\"{line}\"#]", False), ('#![cfg_attr(test, targets("x86_64-linux"))]', False),
                             ('#![targets("x86_64-linux", "other")]', False)):
            self.assertEqual(c.only_64_bits(source), only, source)
        f = c.Function("f", [("a", "u8"), ("b", "u8"), ("c", "u8"), ("n", "usize")], "usize", "", True, False, 0)
        first, top = c.sample_inputs(f), 2 ** 64 - 1
        self.assertEqual(max(at["n"] for at in first), 2 ** 32 - 1)
        self.assertNotIn(2 ** 32, c.results_to_try(f, dict(first[0], n=2 ** 32), []))
        self.assertIn(f"{2 ** 32} < {2 ** 32}", c.answer_lemma(f, first[0], 2 ** 32, "Unit", "?", 0))
        f.usize_bits = 64   # now the result may be 2 ^ 32 too
        self.assertEqual(c.sample_inputs(f), first + [dict(first[0], n=top)])
        self.assertIn(top, c.results_to_try(f, dict(first[0], n=top), []))
        self.assertIn(f"{2 ** 32} < {2 ** 64}", c.answer_lemma(f, first[0], 2 ** 32, "Unit", "?", 0))
        self.assertIn(f"({2 ** 32} < {2 ** 64}) × ", c.answer_lemma(f, dict(first[0], n=2 ** 32), 0, "Unit", "?", 0))
        self.assertIn(f"(res_r : ℕ) × (res_r < {2 ** 64}) × (f-ensures", c.some_lemma(f, first[0], 0))
        with patch.dict(c.STRUCTS, {"Pair": [("a", "u8"), ("n", "usize")]}):
            for rust, value in (("usize", 2 ** 32), ("Pair", {"a": 1, "n": 2 ** 32})):   # 2 ^ 32 needs 33 bits
                self.assertEqual((c.fits(rust, value), c.fits(rust, value, 64)), (False, True))
                self.assertEqual(c.Ty(rust).real_ranges(value)[-1], f"{2 ** 32} < {2 ** 32}")
                self.assertEqual(c.Ty(rust).real_ranges(value, 64)[-1], f"{2 ** 32} < {2 ** 64}")
            g = c.Function("g", [("pair", "Pair")], "usize", "", True, False, 0)
            for g.usize_bits, most in ((32, 2 ** 32 - 1), (64, top)):
                self.assertEqual(max(at["pair"]["n"] for at in c.sample_inputs(g)), most)
        for crate, bits in (("sometimes", 64), ("both_widths", 32)):
            folder = c.HERE / "cases" / crate
            self.assertEqual({f.usize_bits for f in c.read_crate(folder, folder / "src/lib.rt")}, {bits})

    def test_what_grind_may_find(self):
        def asked(*params, ret, requires="Unit"):
            f, kinds = c.Function("f", list(params), ret, "", True, False, 0), {}
            def run_all(lemmas, label):
                kinds.update({key[0]: text for key, text in lemmas.texts.items()})
                return {key: ["no"] for key in lemmas.texts}, None
            place = {("f", 0): (f, c.sample_inputs(f)[0], True)}
            c.settle_inputs(place, {"f": ""}, {("f", 0): []}, {"f": (requires, "?", None)}, lambda: c.Lemmas("demo", [f]), run_all)
            return kinds
        # A usize has 32 or 64 bits, also in a struct.
        with patch.dict(c.STRUCTS, {"Pair": [("a", "u8"), ("n", "usize")]}):
            self.assertIn("(res_r : ℕ) × (res_r < 2 ^ usize_bits) × (f-ensures", asked(ret="usize")["some"])
            self.assertIn(" × (res_r.a < 256) × (res_r.n < 2 ^ usize_bits) × (f-ensures", asked(ret="Pair")["some"])
            self.assertTrue(asked(ret="Pair")["some"].endswith(" = grind (usize_bits_cases)"))
            self.assertIn("res_r < 18446744073709551616", asked(ret="usize")["impossible-grind"])   # impossible at 64 bits too
        # Nothing would keep the bytes of a slice below 256, so Couplet writes a slice itself, and grind never looks for one.
        # Both questions about every input say so in their statement, so there it's allowed.
        self.assertEqual(set(asked(("s", "&[u8]"), ret="&[u8]")), {"spelled", "impossible-grind", "value", "answer", "every", "every-direct", "every-formula"})
        kinds = asked(("s", "&[u8]"), ret="&[u8]", requires="Path Bool in_on true")
        self.assertEqual(set(kinds), {"spelled", "ruled-out", "impossible-grind", "value", "answer", "every", "every-direct", "every-formula"})
        for kind in ("every", "every-direct"):
            self.assertIn("EachItem {0, 0} (ℕ) (λ item. (item < 256)) res_r.now", kinds[kind])
        self.assertTrue(kinds["ruled-out"].endswith(" = absurd (grind (hq))"))   # omega can't read a bool

    def test_an_impossible_function_does_not_stop_the_others(self):
        pair = [c.Function(name, [("x", "u8")], "u8", "", True, False, 0) for name in "fg"]
        def run_all(lemmas, label):
            yes = {("impossible-grind", "f"), ("answer", "g")}
            return {key: ["it fails at `res_r` = 9"] for key in lemmas.texts if key[:2] not in yes}, None
        places = {(f.name, 0): (f, {"x": 0}, False) for f in pair}
        settled, *_ = c.settle_inputs(places, {"f": "", "g": ""}, {place: [] for place in places},
                                     {"f": ("Unit", "?", None), "g": ("Unit", "?", None)}, lambda: c.Lemmas("demo", pair), run_all)
        self.assertEqual({a["key"][:2] for a in settled.values()}, {("impossible-grind", "f"), ("answer", "g")})


class References(unittest.TestCase):
    """A `&` parameter is a record with its value in `now`. A `&mut` one has `old` and `new`, the values before and after the call,
    and the new one is a part of the answer."""

    def read(self, signature, owner=""):
        source = "#[derive(Clone, Copy)] pub struct P { a: u8 } "
        text = f"pub fn {signature} ensures {{ true }} {{ loop {{}} }}"
        f, = c.read_functions(source + (f"impl {owner} {{ {text} }}" if owner else text))
        return f

    def test_signatures(self):
        for signature, params, refs, answer, ret in (
                ("f(x: &u8) -> u8", [("x", "u8")], {"x": "&"}, ["result"], "u8"),
                ("f(x: &mut u8)", [("x", "u8")], {"x": "&mut"}, ["x"], "u8"),
                ("f(x: &mut u8, y: &P) -> bool", [("x", "u8"), ("y", "P")], {"x": "&mut", "y": "&"}, ["x", "result"], "(u8, bool)"),
                ("f<'a>(s: &'a mut [u8], t: &'a [u8])", [("s", "[u8]"), ("t", "&[u8]")], {"s": "&mut"}, ["s"], "[u8]"),
                ("f(v: &mut Vec<u8>, x: &mut Option<u8>) -> ()", [("v", "Vec<u8>"), ("x", "Option<u8>")], {"v": "&mut", "x": "&mut"}, ["v", "x"],
                 "(Vec<u8>, Option<u8>)"),
                ("f(c: &mut &[u8]) -> u8", [("c", "&[u8]")], {"c": "&mut"}, ["c", "result"], "(&[u8], u8)"),
                ("f(x: &[u8; 4]) -> &u8", [("x", "[u8; 4]")], {"x": "&"}, ["result"], "u8")):
            with self.subTest(signature=signature):
                f = self.read(signature)
                self.assertIsNone(f.skip)
                self.assertEqual((f.params, f.refs, f.answer, f.ret), (params, refs, answer, ret))
        for signature, ref in (("m(&self) -> u8", {"self": "&"}), ("m(&mut self)", {"self": "&mut"}), ("m(&'a mut self)", {"self": "&mut"}), ("m(mut self) -> Self", {})):
            with self.subTest(signature=signature):
                f = self.read(signature, "P")
                self.assertEqual((f.skip, f.params, f.refs), (None, [("self", "P")], ref))

    def test_signatures_that_stay_a_draft(self):
        for signature, why in (("f(x: &mut u8) -> &mut u8", "result type &mut u8 is unsupported"), ("f(result: &mut u8) -> u8", "a parameter is called result"),
                               ("f(result: &mut u8)", "a parameter is called result"), ("f(_: &mut u8) -> u8", "a `&mut` parameter without a name"),
                               ("f(x: &mut T)", "unsupported"), ("f(x: &mut f32)", "unsupported"), ("f(x: &u8)", "it returns nothing and changes none of its inputs"), ("f(x: *mut u8) -> u8", "unsupported"),
                               ("f(x: Option<&u8>) -> u8", "unsupported"), ("f<T>(x: &mut u8)", "generic")):
            with self.subTest(signature=signature):
                self.assertIn(why, self.read(signature).skip)

    def test_a_model_behind_a_reference(self):
        # What a reference points at can have a model too, in another file than the type. A contract sees that, not the fields. Couplet
        # can't write such a value down, so it takes the one that it's given.
        lib = ("mod seen; pub struct Small { n: u16 } pub struct Far { a: Small } pub struct Plain { n: u16 } "
               "pub fn small(x: &Small) -> u8 ensures { true } { 0 } pub fn change(x: &mut Small) ensures { true } { } "
               "pub fn far(x: &Far) -> u8 ensures { true } { 0 } pub fn plain(x: &Plain) -> u8 ensures { true } { 0 } "
               "impl Small { pub fn get(&self) -> u8 ensures { true } { 0 } pub fn set(&mut self) ensures { true } { } }")
        with tempfile.TemporaryDirectory() as folder:
            (src := Path(folder) / "src").mkdir()
            (src / "lib.rt").write_text(lib)
            (src / "seen.rt").write_text("use crate::Small; impl core::marker::Model for Small { ghost Value = { Bool }; }")
            read = {f.name: f for f in c.read_crate(Path(folder), src / "lib.rt")}
            self.assertEqual({name: f.skip for name, f in read.items()}, dict.fromkeys(("small", "change", "far", "plain", "Small::get", "Small::set")))
            self.assertEqual({name: c.not_plain(f) for name, f in read.items()},
                             {"small": "Small", "change": "Small", "far": "Small", "plain": None, "Small::get": "Small", "Small::set": "Small"})
            self.assertEqual([at["x"] for at in c.candidate_inputs(read["change"], 3)], ["in_x"])
            self.assertEqual(c.candidate_inputs(read["far"], 3), [])   # one that holds it, not yet
            self.assertEqual([at["x"] for at in c.candidate_inputs(read["plain"], 3)], [{"n": 0}, {"n": 1}, {"n": 65535}])

    def test_the_line_that_checks_a_signature(self):
        for signature, line in (("f(x: &mut u8) -> bool", "let _f: fn(&mut u8) -> bool = self::f;"), ("f(x: u8) -> &'static [u8]", "let _f: fn(u8) -> &'static [u8] = self::f;"),
                                ("f<'a>(x: &'a [u8]) -> &'a [u8]", "let _f: fn(&'a [u8]) -> &'a [u8] = self::f;"), ("f(x: &[u8]) -> &[u8]", "let _f: fn(&[u8]) -> &[u8] = self::f;"),
                                ("f<'a>(x: u8) -> &'a [u8]", "let _f: fn(u8) -> &'a [u8] = self::f;")):
            with self.subTest(signature=signature):
                self.assertIn(line, c.signature_line(self.read(signature), 0))
        self.assertIn("<'a>() -> u8 { return 0u8; let _f: fn(&'a P, &'a u8) -> &'a u8 = self::P::m; }", c.signature_line(self.read("m(&self, x: &u8) -> &u8", "P"), 0))

    def test_the_contract_gets_both_values(self):
        f = self.read("f(x: &mut u8, y: &u8, z: u8) -> bool")
        self.assertEqual(c.requires_at(f, ["in_x", "in_y", "in_z"]), "f-requires ct cc (record {old = in_x; new = in_x}) (record {now = in_y}) in_z")
        self.assertEqual(c.ensures_at(f, ["in_x", "in_y", "in_z"], "res_r"),
                         "f-ensures ct cc (record {old = in_x; new = res_r.0}) (record {now = in_y}) in_z res_r.1")
        self.assertEqual(c.ensures_at(f, ["(1)", "(2)", "(3)"], "(4, true)"), "f-ensures ct cc (record {old = (1); new = (4)}) (record {now = (2)}) (3) (true)")
        nothing = self.read("g(x: &mut u8)")
        self.assertEqual(c.ensures_at(nothing, ["in_x"], "res_r"), "g-ensures ct cc (record {old = in_x; new = res_r}) tt")

    def test_a_slice_keeps_its_length(self):
        f = self.read("f(s: &mut [u8])")
        self.assertEqual(c.kept_lengths(f, ["in_s"], "res_r"), ["length {A = ℕ} res_r ≡ length {A = ℕ} in_s"])
        self.assertIn("length {A = ℕ} res_r ≡ length {A = ℕ} in_s", c.unique_grind(f, "Unit"))
        self.assertIn("length {A = ℕ} res_r ≡ length {A = ℕ} in_s", c.every_lemmas(f, c.contract_cases(f, {}), "a")["every"])
        spelled = c.spelled_lemma(f, {"s": [1, 2]}, "record { lower = refl }", "a")   # one proof for each of the three facts
        self.assertIn(" × (length {A = ℕ} res_r ≡ length {A = ℕ} (1 ∷ 2 ∷ []))\n", spelled)
        self.assertEqual(spelled.count(c.COMPUTE), 3)
        self.assertEqual((c.fits_input(f, {"s": [1]}, [2]), c.fits_input(f, {"s": [1]}, [2, 3])), (True, False))
        self.assertTrue(all(len(answer) == 2 for answer in c.answers_near(f, {"s": [1, 2]})))
        vec = self.read("f(s: &mut Vec<u8>)")   # but a Vec can grow
        self.assertEqual((c.kept_lengths(vec, ["in_s"], "res_r"), c.fits_input(vec, {"s": [1]}, [2, 3])), ([], True))

    def test_requires_cannot_depend_on_the_new_value(self):
        f = self.read("f(x: &mut u8, y: u8)")
        self.assertIn(" (one_x : ℕ) (two_x : ℕ) → f-requires ct cc (record {old = in_x; new = one_x}) in_y → "
                      "f-requires ct cc (record {old = in_x; new = two_x}) in_y\n", c.steady_lemma(f))

    def test_what_a_body_leaves_behind(self):
        self.read("f(x: u8) -> u8")
        self.assertEqual(c.leave_behind("x", "u8", 1, 1), "")
        self.assertEqual(c.leave_behind("x", "u8", 1, 2), "*x = 2;")
        self.assertEqual(c.leave_behind("s", "[u8]", [1, 2, 3], [1, 5, 3]), "s[1] = 5;")
        self.assertEqual(c.leave_behind("p", "P", {"a": 1}, {"a": 2}), "*p = P { a: 2 };")
        # What was there has to go somewhere, if it can't be dropped.
        c.read_functions("pub struct Kept { pub a: u8 } #[derive(Clone, Copy)] pub struct Pair { pub a: u8 }")
        self.assertEqual(c.leave_behind("k", "Kept", {"a": 1}, {"a": 2}), "match core::mem::replace(k, Kept { a: 2 }) { Kept { a: _ } => {  } }")
        self.assertEqual(c.leave_behind("k", "[Kept]", [{"a": 1}, {"a": 1}], [{"a": 1}, {"a": 2}]), "match core::mem::replace(&mut k[1], Kept { a: 2 }) { Kept { a: _ } => {  } }")
        self.assertEqual(c.leave_behind("k", "[Pair]", [{"a": 1}], [{"a": 2}]), "k[0] = Pair { a: 2 };")

    def test_a_reference_needs_a_proof_for_every_input(self):
        # A few inputs that have a result aren't enough here. And the hash has the `&` in it, because the contract's text may not show one.
        plain = self.read("f(x: u8) -> u8")
        self.assertTrue(c.has_first_types(plain))
        hashes = {c.contract_hash("same", plain)}
        for signature in ("f(x: &u8) -> u8", "f(x: &mut u8) -> u8", "f(x: u8) -> &'static u8"):
            f = self.read(signature)
            self.assertEqual((f.skip, c.has_first_types(f)), (None, False), signature)
            hashes.add(c.contract_hash("same", f))
        self.assertEqual(len(hashes), 4)

    def test_an_answer_at_one_input_keeps_the_length_too(self):
        f, at = self.read("f(s: &mut [u8])"), {"s": [1]}
        pair = c.confirm_lemma(f, {"inputs": at, "r": [2], "s": [3]}, "Unit", "Unit", "a")
        for lemma, answer in ((c.some_lemma(f, at, "a"), "res_r"), (c.impossible_lemma(f, at, "Unit", "a"), "res_r"), (pair, "(2 ∷ [])"), (pair, "(3 ∷ [])")):
            self.assertIn(f"length {{A = ℕ}} {answer} ≡ length {{A = ℕ}} (1 ∷ [])", lemma)

    def test_strengthen_and_keep_leave_references_alone(self):
        build = lambda *_: self.fail("there's nothing to build here")
        for signature in ("f(x: &mut u8) -> u8", "f(x: &u8) -> u8", "f(x: &[u8; 2]) -> &u8", "f(s: &mut [u8]) -> u8"):
            with self.subTest(signature=signature):
                f = self.read(signature)
                self.assertEqual(c.check_keep("demo", f, "result", "Unit", "", build, build, None), {"ok": False, "why": c.NO_REFS})
                self.assertEqual(c.check_proposal("demo", f, "result ≡ 1", {"verdict": "loose"}, "Unit", "", build, build)["why"], c.NO_REFS)

    def test_the_report_names_each_part(self):
        f = self.read("f(x: &mut u8) -> bool")
        entry = {"verdict": "loose", "counterexample": {"inputs": {"x": 0}, "r": {"0": 1, "1": "true"}, "s": {"0": 0, "1": "true"}}}
        c.for_report(f, entry)
        self.assertEqual((entry["changes"], entry["counterexample"]["r"]), (["x"], {"x": 1, "result": "true"}))
        self.assertEqual(c.detail_of(entry), "x=0 → after the call both x=1 result=true and x=0 result=true pass")
        # AnTT can confirm that something passes without Couplet knowing what.
        entry = {"verdict": "tight", "answer": {"inputs": {"x": 0}, "result": None}}
        c.for_report(f, entry)
        self.assertEqual(entry["answer"], {"inputs": {"x": 0}, "result": None})


class AnyFolder(unittest.TestCase):
    """A crate outside a Rattle checkout is proved by the Foundation's `cargo-rattle`, in a copy that holds only what it reads."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        for change in (patch.object(c, "in_checkout", IN_CHECKOUT), patch.object(c, "cargo_rattle", lambda: "/opt/rattle/cargo-rattle"),
                       patch.object(c, "LEDGER", c.HERE / "couplet.ledger.json"), patch.dict(os.environ)):   # tests/run.sh sets another ledger
            change.start()
            self.addCleanup(change.stop)
        os.environ.pop("COUPLET_LEDGER", None)   # patch.dict puts it back

    def write(self, files):
        for name, text in files.items():
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(text)

    LOAD = 'load("@rattle//bazel:rules.bzl", "rattle_library")\n'
    ONE = "pub fn f(x: u8) -> u8 ensures { result ≡ x } { x }\n"

    def test_what_counts_as_the_checkout(self):
        with patch.object(c, "ROOT", self.root):
            self.assertFalse(IN_CHECKOUT(self.root / "a"))   # Couplet may be cloned into any folder, even one next to the crate
            self.write({"bazel/rules.bzl": ""})
            self.assertTrue(IN_CHECKOUT(self.root / "a"))
            self.assertFalse(IN_CHECKOUT(self.root.parent))

    def test_the_project_and_its_names(self):
        self.write({"app/.git": "", "app/crates/core/src/lib.rt": self.ONE, "loose/src/lib.rt": self.ONE})
        core, loose = self.root / "app/crates/core", self.root / "loose"
        self.assertEqual((c.project_of(core), c.project_of(loose)), (self.root / "app", loose))
        self.assertEqual((str(c.module_path(core)), str(c.module_path(loose))), ("app/crates/core", "loose"))
        self.assertNotEqual(c.work_name(core), "app_crates_core")   # two projects can have the same name
        # Accepted contracts live with their project, so they can be committed there. A clone may have another name.
        self.assertEqual(c.ledger_of(core), (self.root / "app/couplet.ledger.json", "crates/core"))
        self.assertEqual(c.ledger_of(loose), (loose / "couplet.ledger.json", "."))
        self.write({"app/couplet.ledger.json": json.dumps({"crates/core:f": {"reason": "ok"}, "crates/core2:f": {"reason": "no"}, "other:f": {"reason": "no"}})})
        self.assertEqual(c.load_ledger(core), {"app/crates/core:f": {"reason": "ok"}})
        with patch.dict(os.environ, {"COUPLET_LEDGER": "x"}):
            self.assertEqual(c.ledger_of(core)[0], c.LEDGER)

    def test_what_a_crate_needs(self):
        self.write({"MODULE.bazel": "", "a/BUILD.bazel": self.LOAD + 'rattle_library(name = "a", deps = ["//b", "//b/in:deep", "@rattle//library/std", "//library/alloc:alloc"])\n',
                    "b/BUILD.bazel": self.LOAD + 'rattle_library(name = "b", deps = ["//b/in:deep"])\n', "b/in/BUILD.bazel": self.LOAD + 'rattle_library(name = "deep")\n'})
        self.assertEqual([(name, str(folder.relative_to(self.root)), deps) for name, folder, deps, _ in c.read_graph(self.root / "a")],
                         [("a", "a", ["b", "deep", "std", "alloc"]), ("b", "b", ["deep"]), ("deep", "b/in", [])])
        self.assertEqual(c.library_of(self.root / "a"), "std")
        for deps in ('["@other//x"]', '["//nowhere"]', 'glob(["x"])'):
            with self.subTest(deps=deps), self.assertRaises(c.CoupletError):
                self.write({"a/BUILD.bazel": self.LOAD + f'rattle_library(name = "a", deps = {deps})\n'})
                c.read_graph(self.root / "a")
        # `//` stands for the Bazel module, also in a repository inside it that has a `b` of its own.
        self.write({"sub/.git": "", "sub/a/BUILD.bazel": self.LOAD + 'rattle_library(name = "a", deps = ["//b"])\n', "sub/b/BUILD.bazel": self.LOAD + 'rattle_library(name = "b")\n'})
        self.assertEqual([folder for _, folder, _, _ in c.read_graph(self.root / "sub/a")][1], self.root / "b")
        # A project can have a folder by the name of one of Rattle's. Then only `@rattle` says that Rattle's is meant.
        plain, library = self.LOAD.replace("@rattle", ""), 'rattle_library(name = "b", deps = ["//library/alloc"])\n'
        self.write({"library/alloc/BUILD.bazel": "", "bazel/rules.bzl": "", "a/BUILD.bazel": self.LOAD + 'rattle_library(name = "a", deps = ["//b"])\n'})
        for text, own in ((self.LOAD + library, "//library/alloc"), (plain + 'rattle_library(name = "b")\n', "//bazel:rules.bzl")):
            self.write({"MODULE.bazel": 'module(name = "mine")\n', "b/BUILD.bazel": text})
            with self.subTest(own=own), self.assertRaisesRegex(c.CoupletError, f"names {own}, and .* folder of its own"):
                c.read_graph(self.root / "a")
            self.write({"b/BUILD.bazel": text.replace('"//', '"@rattle//')})
            self.assertEqual(len(c.read_graph(self.root / "a")), 2)
            self.write({"MODULE.bazel": 'module(name = "rattle")\n', "b/BUILD.bazel": text})   # another checkout of Rattle
            self.assertEqual(len(c.read_graph(self.root / "a")), 2)
        # With this feature its .rs files can say something else, and cargo-rattle can't turn it on.
        self.write({"a/BUILD.bazel": self.LOAD + 'rattle_library(name = "a", deps = ["//b"])\n',
                    "b/BUILD.bazel": self.LOAD + 'rattle_library(name = "b", large = True, crate_features = ["big"])\n'})
        with self.assertRaisesRegex(c.CoupletError, "b sets crate_features"):
            c.read_graph(self.root / "a")

    def test_a_macro_may_load_a_file_of_another_crate(self):
        self.write({"Rattle.json": json.dumps({"name": "p", "crates": {"one": {"path": "one", "deps": ["two"]}, "two": {"path": "two"}}}),
                    "one/src/lib.rt": self.ONE, "one/src/x.txt": self.ONE, "two/src/lib.rt": "macro_rules! m { () => { two::on! { } } }\n"})
        self.assertIsNone(c.asks_where(self.root / "one"))   # no source has the word that it takes
        self.write({"two/src/lib.rt": "macro_rules! m { () => { two::on! { path } } }\n"})
        self.assertIn("may load x.txt with #[path]", c.asks_where(self.root / "one"))
        self.write({"two/src/lib.rt": "macro_rules! here { () => { file!() } }\n"})
        self.assertIn("two may use `file!`", c.asks_where(self.root / "one"))

    def test_the_report_names_the_build(self):
        with patch.object(c.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "cargo rattle 9.9\n", "")):
            said = c.checker_of(self.root / "a")
        self.assertIn("cargo rattle 9.9, the Rattle Foundation's", said)
        self.write({"bazel/rules.bzl": ""})
        with patch.object(c, "ROOT", self.root):
            self.assertEqual(c.checker_of(self.root / "a"), c.CHECKOUT)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            c.name_checker([{"checker": c.CHECKOUT}, {"checker": said}, {"checker": said}, {}])
        self.assertEqual(out.getvalue(), f"Checked with {said}.\n")

    def test_what_only_the_tests_need(self):
        # cargo-rattle proves the tests of every crate too, and it reads only `deps`. Skim proves none.
        def copied():
            shutil.rmtree(self.root / "copy", ignore_errors=True)
            c.kit_copy(self.root / "a", self.root / "copy")
            crates = json.loads((self.root / "copy/Rattle.json").read_text())["crates"]
            self.assertTrue(all((self.root / "copy" / entry["path"] / "src/lib.rt").exists() for entry in crates.values()))
            return {name: entry["deps"] for name, entry in crates.items()}

        library = lambda name, more: {f"{name}/BUILD.bazel": self.LOAD + f'rattle_library(name = "{name}", {more})\n', f"{name}/src/lib.rt": self.ONE}
        without = {"a": ["b"], "b": ["std"]}
        self.write({"MODULE.bazel": "", **library("a", 'deps = ["//b"]'), **library("b", 'deps = ["//library/std"], test_deps = ["//hex", "//library/std"]'),
                    **library("hex", 'deps = ["//library/alloc"]')})
        self.assertEqual(copied(), {"a": ["b"], "b": ["std", "hex"], "hex": ["alloc"]})
        self.assertEqual([crate[2] for crate in c.read_graph(self.root / "a")], list(without.values()))   # no contract can name one of its types
        with patch.object(c, "SKIM", True):
            self.assertEqual(copied(), without)
        for more in ('test_deps = ["@vectors//x"]', 'test_deps = glob(["x"])', 'test_deps = ["//nowhere"]'):   # then cargo-rattle says what's missing
            with self.subTest(more=more):
                self.write(library("b", f'deps = ["//library/std"], {more}'))
                self.assertEqual(copied(), without)
        self.write({"Rattle.json": json.dumps({"name": "p", "crates": {"a": {"path": "a", "deps": ["b"]}, "b": {"path": "b", "deps": ["std"], "test_deps": ["std", "hex"]},
                                                                       "hex": {"path": "hex"}}})})
        self.assertEqual(copied(), {"a": ["b"], "b": ["std", "hex"], "hex": []})

    def test_a_crate_in_a_rattle_json(self):
        self.write({"Rattle.json": json.dumps({"name": "p", "crates": {"one": {"path": "one", "deps": ["two", "std"], "x86-64-features": ["avx2"]},
                                                                       "two": {"path": "libs/two", "deps": []}, "far": {"path": "far"}}}),
                    "one/src/lib.rt": self.ONE, "libs/two/src/lib.rt": self.ONE})
        self.assertEqual([(name, str(folder.relative_to(self.root)), deps, more) for name, folder, deps, more in c.read_graph(self.root / "one")],
                         [("one", "one", ["two", "std"], {"x86-64-features": ["avx2"]}), ("two", "libs/two", [], {})])
        broken = [json.dumps({"crates": {"one": {"path": "one", "deps": deps}}}) for deps in (None, 5, "std", [{}])]
        for text in ("{", "[" * 100000, '{"crates": 1}', '{"crates": {"one": 1}}', *broken):
            self.write({"Rattle.json": text})
            with self.subTest(text=text[:60]), self.assertRaisesRegex(c.CoupletError, "can't read .*Rattle.json"):
                c.read_graph(self.root / "one")

    def test_a_crate_that_reaches_out(self):
        # The name of a needed crate becomes a folder below the copy, so it must not lead anywhere else.
        for name in ("../../out", "..", "a/b", "b c", "", "-b", "my-crate", "Upper", "_under"):
            self.write({"Rattle.json": json.dumps({"name": "p", "crates": {"one": {"path": "one", "deps": [name]}, name: {"path": "two"}}}),
                        "one/src/lib.rt": self.ONE, "two/src/lib.rt": self.ONE})
            with self.subTest(name=name), patch.object(c, "WORK", self.root / "work"), self.assertRaisesRegex(c.CoupletError, "takes no crate called"):
                c.make_copy(self.root / "one")
        self.assertFalse((self.root / "work").exists())
        self.write({"Rattle.json": json.dumps({"name": "p", "crates": {"one": {"path": "one", "deps": ["two"]}, "two": {"path": "two"}}})})
        c.read_graph(self.root / "one")
        for link in ("two/src/round", "two/proofs", "two/src/.#round"):   # the last one has a name like Emacs' locks, but it leads somewhere
            with self.subTest(link=link):
                (self.root / link).symlink_to(self.root / "two")
                with self.assertRaisesRegex(c.CoupletError, "is a symbolic link"):
                    c.read_graph(self.root / "one")
                (self.root / link).unlink()

    def test_an_open_editor_is_no_change(self):
        # Emacs keeps a link to nowhere beside a file with changes to save, Vim a file of its own. An accepted contract stays accepted.
        rule = 'load("@rattle//bazel:rules.bzl", "rattle_library")\nrattle_library(name = "one")\n'
        self.write({"one/src/lib.rt": self.ONE, "one/BUILD.bazel": rule})
        crate = self.root / "one"
        with patch.object(c, "WORK", self.root / "work"), patch.object(c, "ROOT", self.root):
            for inside in (False, True):
                with self.subTest(inside=inside), patch.object(c, "in_checkout", lambda path: inside):
                    before = c.contract_files(c.make_copy(crate))
                    (crate / "src/.#lib.rt").symlink_to("me@laptop.4711:1766700000")
                    self.write({"one/src/.lib.rt.swp": "b0VIM"})
                    self.assertIsNone(c.bad_link(crate))
                    self.assertEqual(c.contract_files(c.make_copy(crate)), before)
                    self.assertEqual(c.unread_public(crate, []), 1)
                    for name in (".#lib.rt", ".lib.rt.swp"):
                        (crate / "src" / name).unlink()

    def test_accept_finds_the_folder(self):
        # Two crates outside a checkout can have the same name. The entry goes to the ledger next to the right one.
        entry = {"function": "f", "verdict": "loose", "hash": "full2-" + "a" * 32, "contract": "x"}
        self.write({"x/pkg/src/lib.rt": self.ONE, "y/pkg/src/lib.rt": self.ONE, "last.json": json.dumps(
            [{"crate": "pkg", "folder": str(self.root / side / "pkg"), "functions": [entry, dict(entry, function=side)]} for side in ("x", "y")])})
        with patch.object(c, "LAST_RUN", self.root / "last.json"), contextlib.redirect_stdout(io.StringIO()):
            c.accept("x", "because")
            with self.assertRaisesRegex(c.CoupletError, "in several crates.*x/pkg:f, .*y/pkg:f"):
                c.accept("pkg:f", "because")
            c.accept(f"{self.root}/y/pkg:f", "because")
            ledgers = {side: self.root / side / "pkg" / "couplet.ledger.json" for side in ("x", "y")}
            self.assertEqual([[key.rpartition(":")[2] for key in json.loads(ledgers[side].read_text())] for side in ("x", "y")], [["x"], ["f"]])
            ledgers["x"].unlink()
            ledgers["x"].symlink_to(ledgers["y"])
            with self.assertRaisesRegex(c.CoupletError, "is a symbolic link"):
                c.accept("x", "because")
            with patch.object(c, "LEDGER", ledgers["x"]), patch.dict(os.environ, {"COUPLET_LEDGER": "x"}):   # your own may be one
                c.accept("x", "because")
            self.assertEqual(len(json.loads(ledgers["y"].read_text())), 2)

    def test_what_a_check_leaves_behind(self):
        # A report for each crate, also when two projects have one name. The last run holds a folder only for crates outside a
        # checkout: a checkout can move, and what `accept` writes has to stay in it.
        crates = [str(self.root / side / "app") for side in ("x", "y")]
        self.write({f"{crate}/src/lib.rt": self.ONE for crate in crates})
        args = argparse.Namespace(command="check", crates=crates, plain=True, private=False, no_witness=True, no_fail=False, json=True, minutes=None)
        def check(crate_dir, **_):
            return {"crate": str(c.module_path(crate_dir)), "functions": []}
        for inside, folders in ((False, crates), (True, [None, None])):
            work = self.root / f"work{inside}"
            with patch.object(c, "WORK", work), patch.object(c, "REPORTS", work / "reports"), patch.object(c, "LAST_RUN", work / "last.json"), \
                    patch.object(c, "ROOT", self.root), patch.object(c, "in_checkout", lambda _: inside), patch.object(c, "find_crate", Path), \
                    patch.object(c, "require_builder"), patch.object(c, "check_crate", check), patch.object(c, "checker_of", lambda _: "x"), \
                    contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                c.run_check(args)
            self.assertEqual(len(list((work / "reports").iterdir())), 2)
            self.assertEqual([r.get("folder") for r in json.loads((work / "last.json").read_text())], folders)

    def test_more_time_for_a_crate(self):
        crates = [str(self.root / side / "app") for side in ("x", "y", "z")]
        self.write({f"{crate}/src/lib.rt": self.ONE for crate in crates})
        for minutes, limit, started in ((None, 600, 2), (45, 2700, 3)):   # with 45 minutes for each, the third one starts, too
            clock, seen = [0.0], []

            def check(crate_dir, **_):
                clock[0] += 1000
                seen.append((c.CRATE_LIMIT, c.out_of_time()))
                return {"crate": str(c.module_path(crate_dir)), "functions": []}
            args = argparse.Namespace(command="check", crates=crates, plain=True, private=False, no_witness=True, no_fail=False, json=True, minutes=minutes)
            work = self.root / f"work{minutes}"
            with patch.object(c, "WORK", work), patch.object(c, "REPORTS", work / "reports"), patch.object(c, "LAST_RUN", work / "last.json"), \
                    patch.object(c, "ROOT", self.root), patch.object(c, "in_checkout", lambda _: False), patch.object(c, "find_crate", Path), \
                    patch.object(c, "require_builder"), patch.object(c, "check_crate", check), patch.object(c, "checker_of", lambda _: "x"), \
                    patch.object(c, "CRATE_LIMIT", 600), patch.object(c, "BATCH_LIMIT", 1500), patch.object(c.time, "time", lambda: clock[0]), \
                    contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                c.run_check(args)
            self.assertEqual(seen, [(limit, f"over the {limit // 60} minute limit for one crate")] * started)
        for text in ("0", "-3", "1.5", "ten", "10000", ""):
            with self.assertRaises(argparse.ArgumentTypeError):
                c.minutes(text)
        self.assertEqual([c.minutes(text) for text in ("1", "30", "9999")], [1, 30, 9999])

    def test_a_copy_holds_only_what_is_read(self):
        self.write({"MODULE.bazel": "", "a/BUILD.bazel": self.LOAD + 'rattle_library(name = "a", deps = ["//b"])\n', "a/src/lib.rt": self.ONE, "a/src/main.rt": "fn main() {}\n",
                    "a/specs/Lib.antt": "", "a/notes/big.bin": "x", "a/.env": "secret", "b/BUILD.bazel": self.LOAD + 'rattle_library(name = "b")\n', "b/src/lib.rt": self.ONE, "b/specs/Lib.antt": ""})
        with patch.object(c, "WORK", self.root / "work"):
            copy = c.make_copy(self.root / "a")
            c.make_copy(self.root / "a")   # and again, over the first one
        self.assertEqual([name for name, _ in c.contract_files(copy)], ["specs/Lib.antt", "src/lib.rt"])   # an edit to `b` doesn't change the hash of `a`
        self.assertEqual({str(p.relative_to(copy)) for p in copy.rglob("*") if p.is_file()},
                         {"Rattle.json", "src/lib.rt", "specs/Lib.antt", "proofs/Lib.antt", "needs/b/src/lib.rt", "needs/b/specs/Lib.antt"})
        self.assertEqual(json.loads((copy / "Rattle.json").read_text())["crates"], {"a": {"path": ".", "deps": ["b"]}, "b": {"path": "needs/b", "deps": []}})
        self.assertEqual((self.root / "a/src/main.rt").read_text(), "fn main() {}\n")   # the crate itself is never touched

    def test_witness_copies_share_a_path_but_build_both_bodies(self):
        self.write({"a/src/lib.rt": self.ONE})
        crate = self.root / "a"
        f, = c.read_crate(crate, crate / "src/lib.rt")
        pair = {"inputs": {"x": 1}, "r": 1, "s": 2}
        builds = []
        def build(copy, target):
            source = (copy / "src/lib.rt").read_text()
            builds.append((copy, source))
            return "return 1;" in source, "proof log", 1

        with patch.object(c, "WORK", self.root / "work"), patch.object(c, "EVIDENCE", self.root / "evidence"), patch.object(c, "build", build):
            verdicts = c.build_witness(crate, "a", None, f, pair, lambda _: None)
        self.assertEqual(verdicts, {"1": "accepted", "2": "refused"})
        self.assertEqual(len({path for path, _ in builds}), 1)
        self.assertIn("return 2;", builds[1][1])
        self.assertNotIn("return 1;", builds[1][1])
        self.assertEqual((crate / "src/lib.rt").read_text(), self.ONE)

    def test_which_program_proves_it(self):
        calls = []
        def run(command, timeout, cwd, env):
            calls.append((command, cwd, env.get("CARGO_RATTLE_HOME"), env.get("CARGO_RATTLE_PROVE_CACHE")))
            return subprocess.CompletedProcess(command, 0, "", "")
        self.write({"a/src/lib.rt": self.ONE})
        with patch.object(c, "WORK", self.root / "work"), patch.object(c, "run_group", run), patch.dict(os.environ):
            os.environ.pop("CARGO_RATTLE_PROVE_CACHE", None)
            copies = [c.make_copy(self.root / "a", suffix) for suffix in ("", "__witness")]
            for copy in copies:
                self.assertTrue(c.build(copy, "a")[0])
            self.assertEqual(calls, [(["/opt/rattle/cargo-rattle", "prove"], copy, str(self.root / "work/cargo-rattle"), None)
                                     for copy in copies])
            with patch.dict(os.environ, CARGO_RATTLE_PROVE_CACHE="0"):
                c.build(copies[1], "a")
                self.assertEqual(calls[-1][-1], "0")
            # With the compiler's whole package around it, only that one may judge. The report names its version.
            self.write({"kit/prove/KIT.json": "", "kit/cargo-rattle": ""})
            (self.root / "on-path").symlink_to(self.root / "kit/cargo-rattle")
            with patch.object(c, "cargo_rattle", lambda: str(self.root / "on-path")):
                c.build(copies[0], "a")
        self.assertEqual(calls[-1][0], [str(self.root / "on-path"), "prove", "--compiler", str(self.root / "kit")])

    def test_a_compiler_that_does_not_fit(self):
        # cargo-rattle takes the `rattle` on the PATH before the one beside it, and that can be an older one.
        self.write({"a/src/lib.rt": self.ONE})
        end = "error: the theorem of `a` failed, so nothing is proved\n"
        for said, why in (("error: unknown option `--then-typing`\nhelp: the compiler is older\n", "error: unknown option `--then-typing`"),
                          ("ERROR: a/BUILD.bazel:1:1 failed\n", "ERROR: a/BUILD.bazel:1:1 failed"), ("", "no AnTT answer"),
                          ("cargo rattle: the proof kit is for another compiler\n", "cargo rattle: the proof kit is for another compiler")):
            with self.subTest(why=why), patch.object(c, "WORK", self.root / "work"), patch.object(c, "build", lambda *_: (False, said + end, 1)):
                report = c.check_crate(self.root / "a", witness=False, log=lambda text: None)
                self.assertEqual([e["why"] for e in report["functions"]], ["the copy doesn't build: " + why])

    def test_the_time_limit_ends_the_compiler_too(self):
        late = self.root / "late"
        starts_another = ["sh", "-c", f"(sleep 1; echo still here > '{late}') & wait"]
        with self.assertRaises(subprocess.TimeoutExpired):
            c.run_group(starts_another, 0.3)
        time.sleep(1.2)
        self.assertFalse(late.exists())
        done = c.run_group(["sh", "-c", "echo out; echo err >&2; exit 3"], 60)
        self.assertEqual((done.returncode, done.stdout, done.stderr), (3, "out\n", "err\n"))

    def bazel(self, on_ctrl_c):
        """A `bazel` that only ends when it's told to."""
        self.write({"bazel": f"#!/bin/sh\ntrap '{on_ctrl_c}' INT\nwhile :; do sleep 0.1; done\n"})
        (self.root / "bazel").chmod(0o755)
        return patch.dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}")

    def test_the_time_limit_stops_bazel_with_ctrl_c(self):
        # If Bazel is only killed, its server finishes the build, and the build that confirms the finished verdicts waits for that.
        with self.bazel("echo > stopped; exit 8"), patch.object(c, "ROOT", self.root):
            self.assertEqual(c.build(self.root / "a", "a", 1)[:2], (False, "TIMEOUT after 1 s\n"))
        self.assertTrue((self.root / "stopped").exists())

    def test_bazel_is_killed_when_ctrl_c_is_not_enough(self):
        late, again, wait = subprocess.TimeoutExpired("bazel", 20), KeyboardInterrupt(), subprocess.Popen.communicate
        for on_ctrl_c, end in ("", late), ("", again), ("exit 8", again):   # the 20 s are over, or someone presses Ctrl-C a second time
            def communicate(run, timeout):
                if timeout == 20:
                    if on_ctrl_c:
                        wait(run)   # this one has ended already, and the second Ctrl-C still counts
                    raise end
                return wait(run, timeout=timeout)
            with self.subTest(on_ctrl_c=on_ctrl_c, end=end), self.bazel(on_ctrl_c), patch.object(subprocess.Popen, "communicate", communicate), \
                    patch.object(os, "killpg", wraps=os.killpg) as killpg:
                self.assertRaises(type(end), c.run_group, ["bazel"], 0.5)
                self.assertEqual([call.args[1] for call in killpg.call_args_list], [c.signal.SIGINT, c.signal.SIGKILL])

    def test_a_computer_that_sleeps_does_not_end_the_compiler(self):
        with patch.object(c.time, "time", side_effect=itertools.count(0, 3600)):   # each look at the clock is an hour later
            self.assertEqual(c.run_group(["sh", "-c", "sleep 0.2; echo done"], 60).stdout, "done\n")

    def test_the_compiler_has_a_full_path(self):
        # The build runs in the copy's folder, where a path like tools/cargo-rattle leads nowhere.
        self.write({"cargo-rattle": "#!/bin/sh\n"})
        (self.root / "cargo-rattle").chmod(0o755)
        here = os.path.relpath(self.root / "cargo-rattle")
        for said in ({"COUPLET_CARGO_RATTLE": here}, {"COUPLET_CARGO_RATTLE": "", "PATH": os.path.dirname(here)}):
            with self.subTest(said=said), patch.dict(os.environ, said):
                self.assertEqual(CARGO_RATTLE(), str(self.root / "cargo-rattle"))

    def test_a_missing_compiler_is_one_line(self):
        self.write({"a/src/lib.rt": self.ONE})
        self.assertEqual(c.find_crate(str(self.root / "a")), self.root / "a")
        with patch.object(c, "cargo_rattle", lambda: None), self.assertRaisesRegex(c.CoupletError, "`cargo-rattle` isn't on your PATH"):
            c.find_crate(str(self.root / "a"))


class NextDoor(unittest.TestCase):
    """The structs and enums that a crate takes from the crates it needs."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        for change in (patch.object(c, "in_checkout", IN_CHECKOUT), patch.object(c, "cargo_rattle", lambda: "/opt/rattle/cargo-rattle")):
            change.start()
            self.addCleanup(change.stop)
        self.write(self.HOUSE)

    def write(self, files):
        for name, text in files.items():
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(text)

    HOUSE = {
        "Rattle.json": json.dumps({"name": "p", "crates": {"shop": {"path": "shop", "deps": ["house", "far"]}, "house": {"path": "house", "deps": ["far"]},
                                                           "far": {"path": "far"}, "stranger": {"path": "stranger"}}}),
        "house/src/lib.rt": "pub mod shapes; mod inner; pub use inner::Deep; pub use inner::Hidden as Shown;\n"
                            "#[derive(Clone, Copy)] pub struct Move { pub at: u8 } pub enum Side { Left, Right(u8) } pub struct Wrap(pub u8);\n"
                            "pub struct Sealed { x: u8 } pub struct Half { pub x: u8, pub(crate) y: u8 } pub struct Half2(pub u8, u8); struct Own { pub x: u8 }\n"
                            "pub struct Tag { pub id: u8 } pub struct Boxed { pub tag: Tag } pub struct Chest { pub boxed: Boxed }\n"
                            "pub struct Twice { pub x: u8 } use far::Far; pub struct Holds { pub far: Far } pub struct Owns { pub own: Own } pub enum Dot { Dot, Line }\n"
                            "pub fn g(m: Move) -> u8 ensures { result ≡ m.at } { m.at }\n",
        "house/src/shapes.rt": "use crate::Move; pub struct Line { pub first: Move, #[doc(hidden)] pub long: u16 }",
        "house/src/inner.rt": "pub struct Deep { pub x: u8 } pub struct Hidden { pub x: u8 } pub struct Lost { pub x: u8 }",
        "far/src/lib.rt": "pub struct Far { pub x: u8 } pub struct Twice { pub x: u16 }",
        "stranger/src/lib.rt": "pub struct Strange { pub x: u8 }"}

    def test_which_types_can_be_taken(self):
        self.write({"shop/src/lib.rt": ""})
        found = c.types_next_door(self.root / "shop", {"Tag"})
        self.assertEqual({name: known[1:4] for name, known in found.items()}, {
            "Move": ("house", "Move", "::house::Move"), "Side": ("house", "Side", "::house::Side"), "Wrap": ("house", "Wrap", "::house::Wrap"),
            "Line": ("house", "shapes-Line", "::house::shapes::Line"), "Deep": ("house", "inner-Deep", "::house::Deep"),
            "Hidden": ("house", "inner-Hidden", "::house::Shown"), "Dot": ("house", "Dot-Type", "::house::Dot"), "Far": ("far", "Far", "::far::Far"),
            "Sealed": ("house", "Sealed", "::house::Sealed"), "Half": ("house", "Half", "::house::Half"), "Half2": ("house", "Half2", "::house::Half2")})
        # One private field is enough: no code here can write such a value down. A proof can still name its fields.
        self.assertEqual({name: known[0][:2] for name, known in found.items() if known[0][0] == "hidden"},
                         {"Sealed": ("hidden", "x"), "Half": ("hidden", "x y"), "Half2": ("hidden", "field-0 field-1")})
        self.assertFalse([name for name, known in found.items() if known[4]])
        # Without a Tag here, a Boxed holds nothing that could be mixed up.
        self.assertLess({"Tag", "Boxed", "Chest"}, set(c.types_next_door(self.root / "shop", set())))

    def test_one_name_in_two_crates(self):
        """Then Couplet reads neither, whichever crate comes first, and also if it couldn't read one of them anyway."""
        self.write({"shop/src/lib.rt": "", "a/src/lib.rt": "pub struct Move { pub bytes: [u8; 129] }", "b/src/lib.rt": "pub struct Move { pub v: u8 } pub struct Other { pub v: u8 }"})
        for deps in (["a", "b"], ["b", "a"]):
            with self.subTest(deps=deps):
                self.write({"Rattle.json": json.dumps({"name": "p", "crates": {"shop": {"path": "shop", "deps": deps}, "a": {"path": "a"}, "b": {"path": "b"}}})})
                self.assertEqual(set(c.types_next_door(self.root / "shop", set())), {"Other"})

    def test_a_few_inputs_say_too_little_about_one(self):
        self.write({"shop/src/lib.rt": "use house::Move; pub struct Cart { pub n: u8 } pub fn a(x: Cart) -> Cart ensures { ⊤ } { x } pub fn b(x: Move) -> u8 ensures { ⊤ } { 0 }\n"
                                       "pub fn d(x: u8) -> Move ensures { ⊤ } { loop {} }"})
        self.assertEqual([(f.name, f.skip, c.has_first_types(f)) for f in c.read_crate(self.root / "shop", self.root / "shop/src/lib.rt")],
                         [("a", None, True), ("b", None, False), ("d", None, False)])

    def test_one_that_a_contract_may_not_see_all_of(self):
        """A contract can name a private field, but not what's in a `Cell`, or more of a `Clock` than its model. So `any two results are the same` isn't
        true of the real values."""
        clock = "pub struct Clock { minutes: u16 } impl Model for Clock { ghost Value = { ℕ }; ghost Clock = { λ minutes. minutes / 60 }; }\n"
        dim = {"Counter": "{ n: Cell<u8> }", "Watch": "{ clock: Clock }", "Case": "{ n: u8, watch: Watch }", "Pair": "(pub u8, Option<Watch>)", "Abroad": "{ far: far::Far }",
               "Odd": "{ pub n: u8, x: f32 }"}
        clear = {"Sealed": "{ x: u8 }", "Nested": "{ sealed: Sealed }", "Guarded": "{ n: u8, ghost low: { n < 9 } }", "Open": "{ pub clock: Clock }"}
        ends = {True: ";", False: ""}
        self.write({"house/src/lib.rt": clock + "".join(f"pub struct {name} {body}{ends[body[0] == '(']}\n" for name, body in (dim | clear).items()),
                    "shop/src/lib.rt": "".join(f"pub fn {name.lower()}(x: house::{name}) -> house::{name} ensures {{ result ≡ x }} {{ x }}\n" for name in ("Clock", *dim, *clear))})
        found = c.types_next_door(self.root / "shop", set())
        self.assertEqual({name for name, known in found.items() if known[4]}, set(dim))
        self.assertEqual({name for name, known in found.items() if known[1] == "house" and known[0][0] != "hidden"}, {"Open"})
        functions = c.read_crate(self.root / "shop", self.root / "shop/src/lib.rt")
        self.assertEqual((c.DIM, [f.name for f in functions if f.skip]), (set(dim), []))

        def build(copy, target, timeout):
            text = (copy / "proofs/Couplet.antt").read_text()
            if "\ncouplet-probe" in text:
                return False, errors(text, "couplet-probe").replace("refused", "computed as far as they go, the two types are `⊥` (expected) and `Unit` (found)"), 0
            no = tuple(f"pub couplet-{word}" for word in ("lone", "vacuous", "impossible"))   # AnTT says that any two results are the same
            return (False, errors(text, no), 0) if any(line.startswith(no) for line in text.splitlines()) else (True, "", 0)

        text = (self.root / "shop/src/lib.rt").read_text().replace("pub fn", "#[total] pub fn") + "#[total] pub fn count(x: &house::Counter) -> u8 ensures { result ≡ 0 } { 0 }"
        (self.root / "shop/src/lib.rt").write_text(text)
        with patch.object(c, "WORK", self.root / "work"), patch.object(c, "build", build):
            entries = {e["function"]: e for e in c.check_crate(self.root / "shop", witness=False, log=lambda _: None)["functions"]}
        self.assertEqual({name for name, e in entries.items() if e["verdict"] == "tight"}, {"clock", "count", "sealed", "nested", "guarded"})   # a counter that comes in does no harm
        self.assertIn("it can't write down a Clock", entries["open"]["why"])
        for name in dim:
            self.assertEqual((entries[name.lower()]["reason"], entries[name.lower()]["why"]),
                             ("unsupported", f"a contract may not see everything in {c.an(name)}, so it can't say which one comes back"))

    # A type can hold others of its crate, and name what it holds in any way that works there.
    INSIDES = {"house/src/lib.rt": "pub mod parts; mod inner; use parts::{Mark, Phase}; const LEN: usize = 4; pub use inner::Deep as Shown; type Pages = u16;\n"
                                   "pub struct Shelf { pub books: Pages, mark: Option<Mark>, all: [Phase; LEN], who: Vec<String> } pub struct Tray(u8, Empty); pub struct Empty;\n"
                                   "pub enum Task { Shelf, Other(u8) } pub struct Holder { x: inner::Lost } pub struct Depth { x: inner::Deep } pub struct Open { pub tray: Tray }\n"
                                   "pub struct Doors(u8, pub(crate) i8, pub (u8, u8), #[doc(hidden)] pub u16, pub(in crate) u32);",
               "house/src/parts.rt": "pub struct Mark { n: char } pub enum Phase { Idle, Held { at: u16, by: (i8, bool) } }",
               "house/src/inner.rt": "pub struct Deep { x: isize } pub struct Lost { pub x: u8 }"}

    def test_what_couplet_read_inside_them(self):
        """No line of Rust here can look into a private field. So AnTT compares what Couplet read there with the real type."""
        self.write({**self.INSIDES, "shop/src/lib.rt": "pub fn a(x: u8) -> house::Shelf ensures { ⊤ } { loop {} } pub fn b(x: house::Shelf) -> u8 ensures { ⊤ } { 0 }\n"
                                                       "pub fn c() -> house::Holder ensures { ⊤ } { loop {} } pub fn d(x: &mut Option<house::Open>) ensures { ⊤ } { }\n"
                                                       "pub fn e() -> (house::Depth, u8) ensures { ⊤ } { loop {} }"})
        a, b, holder, d, e = c.read_crate(self.root / "shop", self.root / "shop/src/lib.rt")
        self.assertEqual({name: read for (crate, name), read in c.SHOWN.items() if crate == "house"}, {
            # The way AnTT writes each name, whether it's an enum, what's in each case, and which of those are the crate's own.
            "Shelf": ("Shelf-Type", False, [["pub ::core::primitive::u16", "::core::option::Option<::house::parts::Mark>", "[::house::parts::Phase; 4]", "::alloc::vec::Vec<::std::string::String>"]], {"Mark", "Phase"}),
            "Mark": ("parts-Mark", False, [["::core::primitive::char"]], set()), "Phase": ("parts-Phase", True, [[], ["::core::primitive::u16", "(::core::primitive::i8, ::core::primitive::bool)"]], set()),
            "Tray": ("Tray", False, [["::core::primitive::u8", "::house::Empty"]], {"Empty"}), "Empty": ("Empty", False, [[]], set()), "Open": ("Open", False, [["pub ::house::Tray"]], {"Tray"}),
            # Rattle lists the fields that are `pub` to everyone first, so those have to be so in Couplet's type, too.
            "Doors": ("Doors", False, [["::core::primitive::u8", "::core::primitive::i8", "pub (::core::primitive::u8, ::core::primitive::u8)", "pub ::core::primitive::u16", "::core::primitive::u32"]], set()),
            "Task": ("Task", True, [[], ["::core::primitive::u8"]], set()), "Deep": ("inner-Deep", False, [["::core::primitive::isize"]], set()), "Depth": ("Depth", False, [["::house::Shown"]], {"Deep"})})
        self.assertEqual(c.DIM, {"Holder"})   # there's no way to a `Lost` from here, so nothing to compare it with
        house = lambda *names: [("house", name) for name in names]
        self.assertEqual([c.to_show(f) for f in (a, b, holder, d, e)], [house("Shelf", "Mark", "Phase"), [], [], house("Tray", "Empty"), house("Depth", "Deep")])   # only for what a function gives back
        self.assertEqual([c.shows_line(n, key) for n, key in enumerate(house("Tray", "Empty", "Phase"))], [
            "struct CoupletShows0(::core::primitive::u8, ::house::Empty);", "struct CoupletShows1;",
            "enum CoupletShows2 { V0, V1(::core::primitive::u16, (::core::primitive::i8, ::core::primitive::bool)) }"])
        self.assertEqual(c.shows_imports(7, ("house", "Mark"), "shop", "desk-"), [
            "from Rattle.house.contracts use parts-Mark-variants as couplet-variants-7, parts-Mark-Value as couplet-value-7", "from Rattle.house.types use parts-Mark as couplet-type-7",
            "from Rattle.shop.contracts use desk-CoupletShows7-variants as couplet-shown-7"])
        self.assertEqual(c.shows_lemma(7, ("house", "Mark")), "pub couplet-plain-7 : couplet-value-7 ≡ couplet-type-7\ncouplet-plain-7 = refl\n"
                         "pub couplet-shows-7 {𝓁} : couplet-variants-7 {𝓁} ≡ couplet-shown-7 {𝓁}\ncouplet-shows-7 = refl")
        # A namesake among the cases gets `-Type`, but not in front of `-variants`. And with a text inside, AnTT asks for one more thing.
        self.assertEqual(c.shows_imports(0, ("house", "Shelf"), "shop", ""), [
            "from Rattle.house.contracts use Shelf-variants as couplet-variants-0, Shelf-Value as couplet-value-0", "from Rattle.house.types use Shelf-Type as couplet-type-0",
            "from Rattle.shop.contracts use CoupletShows0-variants as couplet-shown-0", "from Rattle.std.contracts use string-String-read-Hidden as couplet-given-std-string-String-read-Hidden"])
        self.assertIn("pub couplet-shows-0 {𝓁} : ⦃h0 : couplet-given-std-string-String-read-Hidden {𝓁}⦄ → couplet-variants-0 {𝓁} ≡ ", c.shows_lemma(0, ("house", "Shelf")))
        # If AnTT doesn't confirm one, then nobody knows what's in the types that hold it either.
        c.go_dim(house("Phase", "Empty"))
        self.assertEqual((c.DIM, [c.to_show(f) for f in (a, d, e)]), ({"Holder", "Shelf", "Tray"}, [[], [], house("Depth", "Deep")]))

    def confirms(self, *no, missing=None, wrong=None, wants=None, more="", **how):
        """What a check says about two functions of a crate that gets a Tray from next door, and the lemmas of each build. AnTT refuses the lemmas that begin
        like one of `no`, one import has nothing behind it if it holds `missing`, and Rust refuses the line that holds `wrong`. With `wants`, AnTT says that
        about the name of the Tray until it gets something first. The crate can have `more` functions."""
        self.write({**self.INSIDES, "shop/src/lib.rt": "#[total] pub fn back(x: house::Tray) -> house::Tray ensures { result ≡ x } { x }\n#[total] pub fn none(x: &house::Tray) -> u8 ensures { result ≡ 0 } { 0 }\n" + more})
        builds, starts = [], tuple(f"pub couplet-{word}" for word in ("vacuous", "impossible", *no))

        def build(copy, target, timeout):
            text, rust = (copy / "proofs/Couplet.antt").read_text(), (copy / "src/lib.rt").read_text().split("\n")
            builds.append((text, rust))
            at = [f"Couplet.antt:{n}" for n, line in enumerate(text.split("\n"), 1) if missing and missing in line] or [f"src/lib.rt:{n}" for n, line in enumerate(rust, 1) if wrong and wrong in line]
            if at:
                return False, "".join(f"error: there is no such thing\n --> {place}:1\n" for place in at) + f"found {len(at)} errors", 0
            if "\ncouplet-probe" in text:
                says = errors(text, ("couplet-probe", *starts)).replace("refused", "computed as far as they go, the two types are `⊥` (expected) and `Unit` (found)")
                if wants and "\npub couplet-named-2 {𝓁} : couplet-holds-2" in text:
                    says = errors(text, "pub couplet-named-2 ").replace("refused", wants).replace("found 1 errors", "") + says
                return False, says, 0
            return (False, errors(text, starts), 0) if any(line.startswith(starts) for line in text.splitlines()) else (True, "", 0)

        with tempfile.TemporaryDirectory() as work, patch.object(c, "WORK", Path(work) / "work"), patch.object(c, "build", build):
            report = c.check_crate(self.root / "shop", **{"witness": False, "log": lambda _: None, **how})
        return {e["function"]: (e["verdict"], e.get("why")) for e in report["functions"]}, builds

    def test_antt_has_to_confirm_it(self):
        for no in ((), ("shows-0",), ("shows-1",), ("plain-0",), ("plain-1",), ("plain-0", "unique", "confirm")):   # a proof about a type with a model fails, since it has no fields
            with self.subTest(no=no):
                says, builds = self.confirms(*no)
                self.assertEqual(says["none"][0], "unknown" if "unique" in no else "tight")   # a Tray that only comes in does no harm
                self.assertEqual(says["back"], ("unknown", "a contract may not see everything in a Tray, so it can't say which one comes back") if no else ("tight", None))
                self.assertIn("struct CoupletShows0(::core::primitive::u8, ::house::Empty);", builds[0][1])
                for text in (builds[1][0], *[builds[-1][0]] * (not no)):   # with the questions, and with the winning proofs
                    self.assertIn("\nfrom Rattle.house.contracts use Tray-variants as couplet-variants-0, Tray-Value as couplet-value-0\n", text)
                    self.assertIn("\npub couplet-plain-0 : couplet-value-0 ≡ couplet-type-0\ncouplet-plain-0 = refl\npub couplet-shows-0 {𝓁} : ", text)
                self.assertFalse(any("couplet-probe" in text for text, _ in builds[1:]))

    def test_which_type_a_name_stands_for(self):
        """`house::Tray` can be another Tray than the one Couplet read, say one that a macro made. So AnTT compares their names. No two types have the same one."""
        self.write({**self.INSIDES, "shop/src/lib.rt": "pub fn a(x: &house::Task, y: house::Shelf) -> Option<house::Open> ensures { ⊤ } { loop {} } pub fn b(x: &mut house::Task, y: u8) ensures { ⊤ } { }"})
        a, b = c.read_crate(self.root / "shop", self.root / "shop/src/lib.rt")
        named = lambda *names: [("named", ("house", name)) for name in names]
        self.assertEqual(c.to_ask(a), [("shows", ("house", "Tray")), ("shows", ("house", "Empty")), *named("Task", "Open", "Tray", "Empty")])   # a Shelf only comes in, so any will do
        self.assertEqual((c.to_ask(a, insides=False), c.to_ask(b)), (named("Task", "Open"), named("Task")))
        ask, = named("Shelf")
        self.assertEqual((c.ask_line(3, named("Deep")[0]), c.ask_line(4, ask), c.ask_line(5, ("shows", ("house", "Empty")))),
                         ("struct CoupletHolds3(::house::Shown);", "struct CoupletHolds4(::house::Shelf);", "struct CoupletShows5;"))
        lines = ["from Rattle.shop.contracts use desk-CoupletHolds4-variants as couplet-holds-4", "from Rattle.house.types use Shelf-name as couplet-name-4",
                 "from RattleGenerated.Prelude use [] as couplet-nil, ◌∷◌ as couplet-cons"]
        lemma = "couplet-holds-4 {𝓁} ≡ (λ a b c. couplet-cons (couplet-cons couplet-name-4 couplet-nil) couplet-nil)\ncouplet-named-4 = refl"
        c.GIVEN.clear()
        self.assertEqual((c.ask_imports(4, ask, "shop", "desk-"), c.ask_lemma(4, ask)), (lines, "pub couplet-named-4 {𝓁} : " + lemma))
        c.GIVEN["house", "Shelf"] = [("std", "string-String-read-Hidden"), ("far", "Far-read-Hidden")]   # what AnTT wants to be given first
        self.assertEqual(c.ask_imports(4, ask, "shop", "desk-"), [*lines, "from Rattle.std.contracts use string-String-read-Hidden as couplet-given-std-string-String-read-Hidden",
                                                                  "from Rattle.far.contracts use Far-read-Hidden as couplet-given-far-Far-read-Hidden"])
        self.assertEqual(c.ask_lemma(4, ask), "pub couplet-named-4 {𝓁} : ⦃h0 : couplet-given-std-string-String-read-Hidden {𝓁}⦄ → ⦃h1 : couplet-given-far-Far-read-Hidden {𝓁}⦄ → " + lemma)

    def test_antt_has_to_confirm_the_name(self):
        more = "#[total] pub fn task(x: house::Task) -> u8 ensures { result ≡ 0 } { 0 }\n"
        says, builds = self.confirms(more=more)
        self.assertEqual(says, {"back": ("tight", None), "none": ("tight", None), "task": ("tight", None)})
        for text, rust in (builds[0], builds[1], builds[-1]):   # first of all, with the questions, and with the winning proofs
            for n, name in ((0, "Task"), (3, "Tray"), (4, "Empty")):
                self.assertIn(f"\npub couplet-named-{n} {{𝓁}} : couplet-holds-{n} {{𝓁}} ≡ ", text)
                self.assertIn(f"struct CoupletHolds{n}(::house::{name});", rust)
        hidden, other = "a contract may not see everything in a Tray, so it can't say which one comes back", "not checked: AnTT says ::house::Task isn't the Task Couplet read"
        for no, back, task in (("named-3", hidden, None), ("named-4", hidden, None), ("named-0", None, other)):
            with self.subTest(no=no):
                says, builds = self.confirms(no, more=more)
                self.assertEqual(says, {name: ("unknown", why) if why else ("tight", None) for name, why in (("back", back), ("none", None), ("task", task))})
                self.assertEqual(["couplet-probe" in text for text, _ in builds[:3]], [True, True, False])
        # A name that only a later round refuses counts just as much.
        ask_lemma = c.ask_lemma
        for name, other in (("Tray", "back"), ("Task", "task")):
            asked = []   # the first two are for the probes
            with patch.object(c, "ask_lemma", lambda n, ask: ask_lemma(n, ask).replace("pub couplet-named", "pub couplet-late" if asked.append(ask) or asked.count(ask) > 1 and ask[1][1] == name else "pub couplet-named")):
                says, _ = self.confirms("late", more=more)
            self.assertEqual({function for function, (verdict, _) in says.items() if verdict != "tight"}, {other})

    def test_what_else_antt_wants(self):
        """Before AnTT looks into some types, it has to be given something. It says what, and Couplet asks again."""
        for wants in ("there's nothing here of type `string-String-read-Hidden`\n  add: from Rattle.std.contracts use string-String-read-Hidden",
                      "there's nothing here of type `couplet-given-std-string-String-read-Hidden`"):   # by the name that it has in this file, once there's an import for it
            with self.subTest(wants=wants):
                says, builds = self.confirms(wants=wants)
                self.assertEqual((says["back"], says["none"]), (("tight", None), ("tight", None)))
                self.assertEqual(["couplet-probe" in text for text, _ in builds[:3]], [True, True, False])
                for text, _ in (builds[1], builds[2], builds[-1]):
                    self.assertIn("\nfrom Rattle.std.contracts use string-String-read-Hidden as couplet-given-std-string-String-read-Hidden\n", text)
                    self.assertIn("\npub couplet-named-2 {𝓁} : ⦃h0 : couplet-given-std-string-String-read-Hidden {𝓁}⦄ → couplet-holds-2 {𝓁} ≡ ", text)
        with patch.object(c, "GIVEN", {}):   # and if that isn't all, it doesn't ask for the same thing forever
            lemmas = c.Lemmas("shop", [])
            for name in ("Tray", "Task"):
                lemmas.add(("named", ("house", name)), f"pub couplet-named-{name} : Unit\ncouplet-named-{name} = refl")
            says = errors(lemmas.text, "pub couplet-named-Tray").replace("refused", wants)
            self.assertEqual(c.wants_more(says, lemmas), {("house", "Tray"): ("std", "string-String-read-Hidden")})
            c.GIVEN["house", "Tray"] = [("std", "string-String-read-Hidden")]
            self.assertEqual(c.wants_more(says, lemmas), {})

    def test_a_source_that_cannot_be_followed(self):
        """For all that Couplet knows, something in there may end without a result. So Rattle's proof doesn't count then."""
        more, no = "#[total] pub fn maybe(x: Option<u8>) -> Option<u8> ensures { result ≡ x } { x }\n", ("some", "every", "direct")   # AnTT has no proof for every input
        self.assertEqual(self.confirms(*no, more=more)[0]["maybe"], ("tight", None))
        self.write({"far/src/lib.rt": '#! "\npub struct Far; // "'})
        verdict, why = self.confirms(*no, more=more)[0]["maybe"]
        self.assertEqual(verdict, "unknown")
        self.assertIn("Rattle's proof of #[total] doesn't count here: something in this crate, or in one it needs, may end without a result", why)

    def test_what_rattle_does_not_have(self):
        """An import with nothing behind it, or a line that Rust refuses, also says that Couplet read a type wrong. Then the check goes on without it."""
        for how in ({"missing": "Tray-Value as"}, {"missing": "use Empty as"}, {"missing": "CoupletShows0-variants"}, {"wrong": "struct CoupletShows0"}, {"wrong": "struct CoupletShows1"},
                    {"missing": "Tray-name as"}, {"missing": "CoupletHolds3-variants"}, {"wrong": "struct CoupletHolds2"}):
            with self.subTest(**how):
                says, builds = self.confirms(**how)
                self.assertEqual((says["none"][0], says["back"]), ("tight", ("unknown", "a contract may not see everything in a Tray, so it can't say which one comes back")))
                self.assertEqual(["couplet-probe" in text for text, _ in builds[:3]], [True, True, False])
                self.assertFalse(any("CoupletShows" in text or "CoupletShows" in "".join(rust) for text, rust in builds[1:]))

    def test_whose_fields_count(self):
        """Couplet compares two results field by field, so AnTT has to confirm the list of those. What only comes in is a name."""
        self.write({**self.INSIDES, "shop/src/lib.rt": "pub struct Cart { pub n: u8 } pub fn a(x: house::Tray, y: Cart) -> u8 ensures { ⊤ } { 0 } pub fn b() -> house::Tray ensures { ⊤ } { loop {} }"})
        a, b = c.read_crate(self.root / "shop", self.root / "shop/src/lib.rt")
        self.assertEqual((c.used_structs([a]), c.used_structs([b]), c.used_structs([a, b])), (["Cart"], ["Tray"], ["Cart", "Tray"]))
        c.go_dim([("house", "Tray")])
        self.assertEqual(c.used_structs([a, b]), ["Cart"])
        says, builds = self.confirms("fields")   # AnTT refuses the list of a Tray
        self.assertEqual((says["none"][0], says["back"][0]), ("tight", "unknown"))
        self.assertIn("field list for Tray wasn't confirmed", says["back"][1])

    def test_who_does_not_ask(self):
        """A guess proves nothing, and the other commands have no ONE-LINER to give."""
        self.assertFalse(any("CoupletShows" in "".join(rust) for _, rust in self.confirms(among=["none"])[1]))
        with patch.object(c, "SKIM", SimpleNamespace(note=None)):
            self.assertFalse(any("CoupletShows" in "".join(rust) for _, rust in self.confirms()[1]))

    def test_who_asks_from_next_door(self):
        """Hunt and Skim ask from a crate of their own, and that one only sees what's public. So in the copy, what these questions need is public. Hunt goes on
        with the copy, and there each function has to be where Couplet read it."""
        more = "#[total] pub fn task(x: house::Task) -> u8 ensures { result ≡ 0 } { 0 }\npub struct Own { pub n: u8 } impl Own { pub fn get(self) -> u8 ensures { result ≡ self.n } { self.n } }\n"
        for how, refused in (({}, {"task": "unknown", "Own::get": "tight"}), ({"among": True}, {"task": "unknown"})):
            with self.subTest(**how), patch.object(c, "SKIM", SimpleNamespace(note=None)), patch.object(c, "write_type_checks", wraps=c.write_type_checks) as wrote:
                says, builds = self.confirms("named", more=more, **how)
                self.assertEqual({name: says[name][0] for name in refused}, refused)
                self.assertEqual(says["task"][1], "not checked: AnTT says ::house::Task isn't the Task Couplet read")
                text, rust = builds[0][0], "\n".join(builds[0][1])
                self.assertRegex(rust, r"\npub struct CoupletHolds\d+\(::house::Task\);")
                self.assertRegex(rust, r" pub fn couplet_block_(\d+)\(\) \{\} \}")
                self.assertRegex(text, r"\nfrom Rattle\.shop\.contracts use impl-Own-couplet_block_\d+-ensures\n")
                self.assertEqual(len(wrote.call_args.args), 3 if how else 4)   # the last time without the questions

    def test_a_crate_that_cannot_be_read(self):
        self.write({"shop/src/lib.rt": ""})
        for broken in ("pub struct Far {", "pub struct Far { pub x: u8, } pub struct Far { pub x: u16 }"):
            with self.subTest(broken=broken):
                self.write({"far/src/lib.rt": broken})
                found = c.types_next_door(self.root / "shop", set())
                self.assertEqual(("Move" in found, "Far" in found), (True, False))
        self.write({"far/src/main.rt": "pub struct Far { pub x: u8 } fn main() {}"})
        (self.root / "far/src/lib.rt").unlink()
        self.assertNotIn("Far", c.types_next_door(self.root / "shop", set()))   # a program has no types for others
        self.write({"Rattle.json": "{"})
        self.assertEqual(c.types_next_door(self.root / "shop", set()), {})

    def test_a_crate_that_uses_them(self):
        self.write({"shop/src/lib.rt": "pub mod desk; use house::{Move, Side}; use house::shapes::Line; pub struct Tag { pub id: u16 } pub struct Cart { pub first: Move }\n"
                                       "pub fn a(m: Move, s: &house::Side) -> house::shapes::Line ensures { ⊤ } { loop {} }\n"
                                       "pub fn b(c: Cart, t: Tag, ms: &[Move]) -> house::Deep ensures { ⊤ } { loop {} }\n"
                                       "pub fn c(b: house::Boxed) -> u8 ensures { ⊤ } { 0 }\n"
                                       "pub fn d(s: house::Sealed) -> u8 ensures { ⊤ } { 0 }\n",
                    "shop/src/desk.rt": "use house::Move; pub fn e(m: &mut Move) ensures { ⊤ } { }"})
        functions = {f.name: f for f in c.read_crate(self.root / "shop", self.root / "shop/src/lib.rt")}
        self.assertEqual({name: f.skip for name, f in functions.items()}, {
            "a": None, "b": None, "desk::e": None, "c": "parameter b: house::Boxed is unsupported", "d": None})
        self.assertEqual([c.not_plain(functions[name]) for name in "abd"], [None, None, "Sealed"])
        self.assertEqual([(functions[name].params, functions[name].ret) for name in ("a", "b", "desk::e")], [
            ([("m", "Move"), ("s", "Side")], "Line"), ([("c", "Cart"), ("t", "Tag"), ("ms", "&[Move]")], "Deep"), ([("m", "Move")], "Move")])
        # In AnTT each type comes from its own crate, and a body Couplet writes names it in full, in any file.
        self.assertEqual(c.own_imports("shop", {"Move", "Line", "Deep", "Side", "Cart", "Tag", "u8", "&[Move]"}),
                         ["from Rattle.house.types use Move, Side, inner-Deep, shapes-Line", "from Rattle.shop.types use Cart, Tag"])
        self.assertEqual(c.own_imports("shop", {"Move", "Cart"}, near=False, name=lambda name: f"{name} as old-{name}"), ["from Rattle.shop.types use Cart as old-Cart"])
        body = "return Cart { first: Move { at: 1 } }; Side::Left; Line { long: 2 }"
        for file, cart in (("lib.rt", "Cart"), ("desk.rt", "crate::Cart")):
            self.assertEqual(c.seen_from(Path(file), body), f"return {cart} {{ first: ::house::Move {{ at: 1 }} }}; ::house::Side::Left; ::house::shapes::Line {{ long: 2 }}")
        lemmas = c.Lemmas("shop", [functions["b"]])
        self.assertIn("\nfrom Rattle.house.types use Move, inner-Deep\nfrom Rattle.shop.types use Cart, Tag\n", lemmas.text)

    def test_in_a_checkout(self):
        self.write({"bazel/rules.bzl": "", "library/alloc/BUILD.bazel": build_file("rattle_library", "alloc"), "library/alloc/src/lib.rt": "pub struct Heap { pub x: u8 }",
                    "house/BUILD.bazel": build_file("rattle_library", "house"), "stranger/BUILD.bazel": build_file("rattle_library", "stranger"),
                    "shop/src/lib.rt": "",
                    "shop/BUILD.bazel": build_file("rattle_library", "shop").replace('"shop"', '"shop", deps = ["//house", "//library/alloc", "@rattle//stranger:stranger"]')})
        with patch.object(c, "ROOT", self.root):
            self.assertEqual([(name, str(folder.relative_to(self.root))) for name, folder in c.next_door(self.root / "shop")], [("house", "house"), ("stranger", "stranger")])
            found = set(c.types_next_door(self.root / "shop", set()))
            self.assertLess({"Move", "Strange", "Twice"}, found)   # `far` isn't a need of this crate, so nothing else here is a Twice
            self.assertFalse({"Owns", "Heap", "Far"} & found)
            (self.root / "shop/BUILD.bazel").unlink()
            self.assertEqual(c.next_door(self.root / "shop"), [])

    def test_the_ways_in(self):
        def ways(**files):
            return {name: way for (_, name), way in c.ways_in([(f"{module or 'lib'}.rt", module.replace("__", "::"), text) for module, text in files.items()]).items()}
        kind = "pub struct T { pub x: u8 } pub enum E { A } struct Own;"
        for lib, found in (("pub mod m;", {"T": "m::T", "E": "m::E"}), ("mod m;", {}), ("pub(crate) mod m;", {}), ("mod m; pub use m::T;", {"T": "T"}),
                           ("mod m; pub use self::m::*;", {"T": "T", "E": "E"}), ("mod m; pub use crate::m::{E as F, T};", {"T": "T", "E": "F"}),
                           ("mod m; pub(crate) use m::T; use m::E;", {}), ("mod m; /* pub use m::T; */", {})):
            with self.subTest(lib=lib):
                self.assertEqual(ways(**{"": lib, "m": kind}), found)
        self.assertEqual(ways(**{"": "pub mod a;", "a": "pub mod b; mod c; pub use c::T;", "a__b": "pub struct B; pub use super::c::E as Out;", "a__c": kind}), {"B": "a::b::B", "T": "a::T", "E": "a::b::Out"})
        # A star only brings the names that the module doesn't have, whoever can see those.
        for has in ("pub use m::E as T;", "use m::E as T;", "pub struct T;", "enum T { A }", "type T = u8;", "mod T;", "trait T {}"):
            for lib in (f"mod m; pub use m::*; {has}", f"mod m; {has} pub use m::*;"):
                with self.subTest(lib=lib):
                    found = c.ways_in([("lib.rt", "", lib), ("m.rt", "m", kind)])
                    self.assertEqual((found.get(("m", "T")), found["m", "E"]), (None, "E"))

    def test_a_name_that_goes_before_a_star(self):
        """Then `house::Lamp` isn't the Lamp that the star would bring."""
        inner = "pub struct Lamp { pub n: u8 } pub struct Dimmed { pub n: u8 }"
        self.write({"house/src/lib.rt": "mod inner; pub use inner::*; pub use inner::Dimmed as Lamp;", "house/src/inner.rt": inner, "shop/src/lib.rt": "pub fn f(x: house::Lamp) -> u8 ensures { ⊤ } { 0 }"})
        self.assertNotIn(("Lamp", "::house::Lamp"), [(name, known[3]) for name, known in c.types_next_door(self.root / "shop", set()).items()])
        f, = c.read_crate(self.root / "shop", self.root / "shop/src/lib.rt")
        self.assertIsNotNone(f.skip)
        # In one crate too. There, each file with a function gets a line about its signature, and Rattle sees that those are two types.
        self.write({"shop/src/lib.rt": "mod inner; pub use inner::*; pub use inner::Dimmed as Lamp; pub fn f() -> Lamp ensures { ⊤ } { loop {} }", "shop/src/inner.rt": inner})
        f, = c.read_crate(self.root / "shop", self.root / "shop/src/lib.rt")
        info = c.write_type_checks(self.root / "shop", [f], {})
        self.assertEqual((f.ret, {rel.name: data["types"] for rel, data in info.items()}), ("Lamp", {"lib.rt": [], "inner.rt": ["u8", "Lamp"]}))
        self.assertIn("\nfn couplet_is_fn_0() -> u8 { return 0u8; let _f: fn() -> crate::inner::Lamp = self::f; }\n", (self.root / "shop/src/lib.rt").read_text())
        self.assertRegex((self.root / "shop/src/inner.rt").read_text(), r"\nfn couplet_is_Lamp_\d\(v: crate::inner::Lamp\) -> Lamp { let Lamp { n: p0 } = v; ")


class ActionScript(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location("action_run", c.HERE / "action/run.py")
        self.run = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.run)

    def report(self, *verdicts, **more):
        return {"crates": [{"crate": "app/core", "functions": [{"function": f"f{n}", "verdict": v, "name": c.VERDICTS[v][0], "detail": "x=1 → both 1 and 2 pass"}
                                                              for n, v in enumerate(verdicts)], **more}]}

    def test_equality_in_reports_and_action(self):
        report = self.report("tight", "tight")
        exact, model = report["crates"][0]["functions"]
        model["as_modeled"] = ["Clock"]
        for entry in (exact, model):
            entry["strategy"] = "grind"
            c.for_report(c.Function("f", [], "u8", "", True, False, 0), entry)
            entry["detail"] = c.detail_of(entry)
        data = json.loads(c.as_json(report))
        self.assertEqual([e["equality"] for e in data["crates"][0]["functions"]], ["exact", "model"])
        self.assertEqual(self.run.exit_code(data, "unsettled"), 0)
        for kind in ("exact", "model"):
            self.assertIn(f"| ONE-LINER | {kind} equality", self.run.summary(data))
        for plain in (True, False):
            with contextlib.redirect_stdout(io.StringIO()) as out:
                c.show(data["crates"], {"plain": plain, "colors": {}})
            self.assertIn("(1 exact, 1 model)", out.getvalue())

    def test_when_the_step_fails(self):
        for verdict, codes in (("tight", (0, 0, 0)), ("accepted", (0, 0, 0)), ("unknown", (0, 0, 1)), ("loose", (0, 1, 1)), ("changed", (0, 1, 1)), ("impossible", (0, 1, 1))):
            with self.subTest(verdict=verdict):
                self.assertEqual(tuple(self.run.exit_code(self.report("tight", verdict), on) for on in ("never", "loose", "unsettled")), codes)
        self.assertEqual([self.run.exit_code(self.report("tight", error="no src/lib.rt"), on) for on in self.run.FAILS], [2, 2, 2])
        self.assertEqual([self.run.exit_code(self.report("tight", unread_public=1), on) for on in ("never", "loose", "unsettled")], [0, 0, 1])
        stopped = {"crates": [], "error": "couplet: there is no folder a|b"}   # Couplet stopped before it checked anything
        self.assertEqual([self.run.exit_code(stopped, on) for on in self.run.FAILS], [2, 2, 2])
        self.assertIn("there is no folder a\\|b", self.run.summary(stopped))

    def test_a_crate_cannot_write_its_own_row(self):
        report = self.report("loose")
        report["crates"][0]["functions"][0]["detail"] = "a | ONE-LINER |\n| fake | <b>ONE-LINER</b> `x`"
        table = [line for line in self.run.summary(report).splitlines() if line.startswith("|")]
        self.assertEqual(len(table), 3)
        self.assertEqual(len(re.findall(r"(?<!\\)\|", table[2])), 4)
        self.assertNotIn("<b>", table[2].replace("\\<b\\>", ""))

    def test_only_the_users_own_folders(self):
        # Couplet also looks for a crate in its own folder. There, a wrong path could pass.
        seen = []
        def run(command, **more):
            seen.extend(command[2:])
            return subprocess.CompletedProcess(command, 2, "", "")
        with patch.dict(os.environ, {"COUPLET_CRATES": "cases/bigger_weak\n/far/away", "COUPLET_CARGO_RATTLE": "x", "COUPLET_PRIVATE": "true"}), \
                patch.object(self.run.subprocess, "run", run):
            self.assertEqual(self.run.main(), 2)
        self.assertEqual(seen, ["check", "--json", "--no-fail", "--private", "--", str(Path.cwd() / "cases/bigger_weak"), "/far/away"])

    def test_only_the_checked_compiler_runs(self):
        with tempfile.TemporaryDirectory() as folder:
            cache, place = Path(folder) / "cache", Path(folder) / "place"
            for name in ("new/rattle-x86_64-linux", "cache", "place/aaa", "place/rattle-x86_64-linux"):
                (Path(folder) / name).mkdir(parents=True)
                (Path(folder) / name / "cargo-rattle").write_text(name)
            file = cache / get_rattle.URL.rpartition("/")[2]
            with tarfile.open(file, "w:xz") as archive:
                archive.add(Path(folder) / "new/rattle-x86_64-linux", "rattle-x86_64-linux")
            with patch.object(get_rattle, "SHA256", hashlib.sha256(file.read_bytes()).hexdigest()):
                found = self.run.get_rattle.get_rattle(cache, place)
            self.assertEqual((found, found.read_text()), (place / "rattle-x86_64-linux/cargo-rattle", "new/rattle-x86_64-linux"))
            self.assertFalse((place / "aaa").exists())   # an older one was here

    def test_a_download_that_is_not_the_right_one(self):
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / ".cache/couplet-action" / get_rattle.URL.rpartition("/")[2]
            file.parent.mkdir(parents=True)
            file.write_bytes(b"something else")
            with patch.dict(os.environ, {"HOME": folder, "RUNNER_TEMP": folder, "COUPLET_CARGO_RATTLE": ""}), self.assertRaisesRegex(SystemExit, "isn't the one expected"):
                self.run.main()
            self.assertFalse(file.exists() or (Path(folder) / "couplet-rattle").exists())


class Setup(unittest.TestCase):
    """`couplet setup` and an installed Couplet. The compiler here is a small fake one, and nothing is downloaded."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        (self.root / "new").mkdir()
        (self.root / "new/cargo-rattle").write_text("#!/bin/sh\n")
        (self.root / "new/cargo-rattle").chmod(0o755)
        self.archive = self.root / "there.tar.xz"
        with tarfile.open(self.archive, "w:xz") as archive:
            archive.add(self.root / "new", "rattle-x86_64-linux")
        self.asked = []
        self.place = self.root / "data/couplet" / f"rattle-{get_rattle.VERSION}"
        for change in (patch.dict(os.environ, {"XDG_DATA_HOME": str(self.root / "data"), "COUPLET_CARGO_RATTLE": "", "PATH": ""}),
                       patch.object(get_rattle, "SHA256", hashlib.sha256(self.archive.read_bytes()).hexdigest()),
                       patch.object(get_rattle.urllib.request, "urlopen", self.fetch),
                       patch.object(get_rattle.platform, "system", lambda: "Linux"), patch.object(get_rattle.platform, "machine", lambda: "x86_64")):
            change.start()
            self.addCleanup(change.stop)

    def fetch(self, url, timeout):
        self.asked.append(url)
        return open(self.archive, "rb")

    def couplet(self, *words, answer=EOFError):
        with patch("sys.argv", ["couplet", *words]), patch("builtins.input", side_effect=[answer]), \
                contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()) as err:
            return c.command(), out.getvalue(), err.getvalue()

    def test_yes_gets_the_compiler_and_couplet_finds_it(self):
        for words, answer in ((["setup"], "y"), (["setup", "--yes"], EOFError)):
            with self.subTest(words=words):
                self.assertIsNone(CARGO_RATTLE())
                code, out, _ = self.couplet(*words, answer=answer)
                self.assertEqual((code, self.asked), (0, [get_rattle.URL]))
                for said in (get_rattle.URL, "313 MB", str(self.place), "nobody has audited it"):
                    self.assertIn(said, out)
                self.assertEqual(CARGO_RATTLE(), str(self.place / "rattle-x86_64-linux/cargo-rattle"))
                self.assertEqual(list(self.place.parent.iterdir()), [self.place])   # the archive is gone
                self.assertEqual(self.couplet("setup")[0], 0)   # it's there, so there is no question and no download
                self.assertEqual(len(self.asked), 1)
            shutil.rmtree(self.place)
            self.asked.clear()

    def test_anything_but_yes_downloads_nothing(self):
        for answer in ("n", "", "maybe", EOFError):
            with self.subTest(answer=answer):
                code, out, _ = self.couplet("setup", answer=answer)
                self.assertEqual((code, self.asked, (self.root / "data").exists()), (2, [], False))
                self.assertIn("Nothing was downloaded.", out)

    def test_a_wrong_sum_is_deleted_before_it_is_unpacked(self):
        with patch.object(get_rattle, "SHA256", "0" * 64), patch.object(get_rattle.tarfile, "open") as unpack:
            code, _, err = self.couplet("setup", "--yes")
        self.assertEqual((code, unpack.called, list(self.place.parent.iterdir())), (2, False, []))
        self.assertRegex(err, r"\Acouplet: .*isn't the one expected.*\n\Z")

    def test_a_download_that_stops_leaves_nothing(self):
        for end in (OSError("no network"), KeyboardInterrupt()):
            with self.subTest(end=end), patch.object(get_rattle.shutil, "copyfileobj", side_effect=end):
                self.assertEqual(self.couplet("setup", "--yes")[0], 130 if isinstance(end, KeyboardInterrupt) else 2)
                self.assertEqual(list(self.place.parent.iterdir()), [])

    def test_unpacking_that_stops_does_not_look_finished(self):
        def half(archive, place, filter):
            (place / "rattle-x86_64-linux").mkdir(parents=True)
            (place / "rattle-x86_64-linux/cargo-rattle").write_text("half")
            raise OSError("No space left on device")
        with patch.object(tarfile.TarFile, "extractall", half):
            self.assertEqual(self.couplet("setup", "--yes")[0], 2)
        self.assertIsNone(CARGO_RATTLE())
        self.assertFalse(self.place.exists() or self.place.with_name(self.place.name + ".part").exists())

    def test_another_system_is_one_line(self):
        for system, machine in (("Darwin", "arm64"), ("Linux", "aarch64"), ("Windows", "AMD64")):
            with self.subTest(system=system), patch.object(get_rattle.platform, "system", lambda: system), patch.object(get_rattle.platform, "machine", lambda: machine):
                self.assertEqual(self.couplet("setup", "--yes"), (2, "", "couplet: the prebuilt Rattle compiler only runs on 64-bit x86 Linux.\n"))
                self.assertEqual(self.asked, [])

    def test_which_compiler_comes_first(self):
        named, on_path = self.root / "named/cargo-rattle", self.root / "path/cargo-rattle"
        for file in (named, on_path):
            file.parent.mkdir()
            shutil.copy(self.root / "new/cargo-rattle", file)
        self.assertEqual(self.couplet("setup", "--yes")[0], 0)
        with patch.dict(os.environ, {"PATH": str(on_path.parent)}):
            self.assertEqual(CARGO_RATTLE(), str(on_path))
            with patch.dict(os.environ, {"COUPLET_CARGO_RATTLE": str(named)}):
                self.assertEqual(CARGO_RATTLE(), str(named))
        with patch.dict(os.environ, {"COUPLET_CARGO_RATTLE": str(self.root / "gone")}):   # a wrong name must not lead to another compiler
            self.assertIsNone(CARGO_RATTLE())

    def test_without_a_compiler_it_says_what_to_run(self):
        (self.root / "a/src").mkdir(parents=True)
        (self.root / "a/src/lib.rt").write_text("")
        with patch.object(c, "in_checkout", IN_CHECKOUT):
            code, _, err = self.couplet("check", str(self.root / "a"))
        self.assertEqual(code, 2)
        self.assertRegex(err, r"\A[^\n]*`cargo-rattle` isn't on your PATH[^\n]*[Rr]un couplet setup[^\n]*\n\Z")

    def test_where_couplet_keeps_its_files(self):
        here = self.root / "x/y/couplet"
        here.mkdir(parents=True)
        with patch.dict(os.environ, {"HOME": str(self.root)}):
            for cache, wanted in (("", self.root / ".cache/couplet"), ("not/absolute", self.root / ".cache/couplet"), (str(self.root / "c"), self.root / "c/couplet")):
                with self.subTest(cache=cache), patch.dict(os.environ, {"XDG_CACHE_HOME": cache}):
                    self.assertEqual(c.own_folder(here), wanted)
        for sign in (here / ".git", self.root / "x/bazel/rules.bzl"):   # .git is a file in a worktree
            sign.parent.mkdir(exist_ok=True)
            sign.write_text("")
            with self.subTest(sign=sign):
                self.assertEqual(c.own_folder(here), here)
            sign.unlink()


class Cards(unittest.TestCase):
    """`couplet read` shows results that a contract allows and refuses. Each of the two needs a proof of its own."""

    TYPES = """#[derive(Clone, Copy)] pub struct P { lo: u8, hi: u8 }
        pub struct W(u8);
        pub enum Shape { Dot, Line(u8), Pane { w: u8, h: u8 } }
        """

    def read(self, signature):
        f, = c.read_functions(self.TYPES + f"pub fn {signature} ensures {{ true }} {{ loop {{}} }}")
        self.assertIsNone(f.skip)
        return f

    def card(self, passes, entry=None, wanted=None, allows=lambda x, y: True, silent=(), last=True, signature="bigger(x: u8, y: u8) -> u8", stops=None):
        """What read_contract gives when a small AnTT knows which results pass. It can't settle the results in `silent`. The time is up
        in the build `stops`."""
        f = self.read(signature)
        self.built = []

        def refused(lemma):
            kind = re.match(r"pub couplet-([a-z]+)", lemma)[1]
            x, y = map(int, re.findall(r"\((\d+)\)", re.search(r"-requires ct cc((?: \(\d+\))+)", lemma)[1]))
            result = re.search(r"-ensures ct cc \(\d+\) \(\d+\) \((\d+)\)", lemma)
            if kind == "allowed":
                return not allows(x, y)
            if kind == "ruledout":
                return allows(x, y)
            if kind == "impossible":
                return True
            right = passes(x, y, int(result[1]))
            return int(result[1]) in silent or not allows(x, y) or right != (kind == "answer")

        def run_all(lemmas, label):
            self.built.append(label)
            if label == stops:
                return {}, "timeout"
            return {key: ["error: refused"] for key, text in lemmas.texts.items() if refused(text)}, None

        def run(lemmas, label):
            self.built.append(label)
            self.assertFalse([text for text in lemmas.texts.values() if refused(text)])
            return last, "", [], []

        entry = {"verdict": "loose"} if entry is None else entry
        return c.read_contract(f, entry, c.wanted_values(f, wanted or {}), ("Unit {𝓁}", "in_x ≤ res_r", None), "", "",
                               lambda: c.Lemmas("crate", [f]), run_all, run)

    def test_compare_leaves_out_what_requires_may_not_say(self):
        def read(*refused):
            def build(copy, target, timeout):
                text = (copy / "proofs/Couplet.antt").read_text()
                no = ("couplet-probe", *refused)
                if not any(line.startswith(no) for line in text.splitlines()):
                    return True, "", 0
                first, *rest = errors(text, no).split("error: refused")
                of = "error: computed as far as they go, the two types are `⊥` (expected) and `{}` (found)".format
                return False, first + "".join(of(("res_r ≡ 3", "in_x ≤ in_x")[n % 2]) + part for n, part in enumerate(rest)), 0
            with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder)), patch.object(c, "build", build):
                report = c.check_crate(c.HERE / "cases/refs_traps", log=lambda _: None, among={"hidden"})
            return list(report["read"]), [e["reason"] for e in report["functions"]]
        self.assertEqual(read("pub couplet-steady-hidden"), (["hidden"], []))   # one of its two proofs is enough
        self.assertEqual(read("pub couplet-steady"), ([], ["unsupported"]))

    def test_what_a_loose_contract_allows(self):
        reading = self.card(lambda x, y, r: x <= r and y <= r)
        first = reading["inputs"][0]
        self.assertEqual(first["inputs"], {"x": 3, "y": 9})
        self.assertEqual((first["allowed"][:2], first["unsettled"]), ([9, 10], []))
        self.assertTrue({3, 8} <= set(first["refused"]))
        self.assertEqual(self.built, ["read-inputs", "read-1", "read-final"])

    def test_a_result_that_antt_did_not_accept_is_not_refused(self):
        first = self.card(lambda x, y, r: x <= r and y <= r, silent=(9, 3))["inputs"][0]
        self.assertEqual(sorted(first["unsettled"]), [3, 9])
        self.assertFalse({3, 9} & {*first["allowed"], *first["refused"]})

    def test_a_card_that_contradicts_its_verdict_stops(self):
        for verdict, passes in (("tight", lambda x, y, r: r <= 9), ("impossible", lambda x, y, r: r == 3)):
            entry = {"verdict": verdict, "example": {"x": 3, "y": 9}}
            with self.subTest(verdict=verdict), self.assertRaisesRegex(c.CoupletError, "something is wrong in Couplet"):
                self.card(passes, entry)
        with patch.object(c, "refused_lemma", lambda *args: c.answer_lemma(*args)), self.assertRaisesRegex(c.CoupletError, "both allows and refuses"):
            self.card(lambda x, y, r: True)
        self.assertTrue(self.card(lambda x, y, r: r == x, {"verdict": "tight"})["inputs"])

    def test_the_last_build_decides(self):
        reading = self.card(lambda x, y, r: x <= r, last=False)
        self.assertEqual(reading, {"inputs": [], "why": "the build that asks AnTT about examples failed"})
        for label in ("read-inputs", "read-1"):
            self.assertEqual(self.card(lambda x, y, r: x <= r, stops=label), {"inputs": [], "why": "over the 10 minute limit for one crate"})

    def test_one_input_and_one_result(self):
        wanted = {"at": ["y=2", "x=1"], "result": ["7"]}
        place, = self.card(lambda x, y, r: r == 7, wanted=wanted)["inputs"]
        self.assertEqual((place["inputs"], place["allowed"], place["unsettled"]), ({"x": 1, "y": 2}, [7], []))
        self.assertTrue({1, 2, 6, 8} <= set(place["refused"]))   # that result, and the usual ones too
        place, = self.card(lambda x, y, r: r < 9, wanted=dict(wanted, result=["200"]))["inputs"]
        self.assertEqual(place["refused"][0], 200)
        reading = self.card(lambda x, y, r: True, wanted=wanted, allows=lambda x, y: x > y)
        self.assertIn("requires doesn't allow this input", reading["why"])
        self.assertEqual(self.built, ["read-inputs", "read-final"])

    def test_values_as_the_card_shows_them(self):
        self.read("f(x: u8) -> u8")
        for rust in ("u8", "bool", "()", "&[u8]", "[u8; 2]", "Vec<u32>", "(u8, bool)", "(u8,)", "Option<u8>", "Option<(u8, Option<bool>)>",
                     "Result<P, Shape>", "P", "W", "Shape"):
            for value in c.Ty(rust).samples():
                with self.subTest(rust=rust, value=value):
                    self.assertEqual(c.typed_value(c.show_value(value), rust), value)
        for rust, text in (("u8", "9" * 5000), ("u8", "-1"), ("u8", "0x3"), ("bool", "True"), ("Option<u8>", "Some"), ("Option<u8>", "Some(3, 4)"), ("Option<u8>", "Many(3)"),
                           ("[u8; 2]", "[1, 2, 3]"), ("P", "{lo: 1}"), ("P", "{lo: 1, lo: 2}"), ("P", "(1, 2)"), ("(u8, bool)", "(1)"), ("&[u8]", "1, 2")):
            with self.subTest(rust=rust, text=text):
                self.assertIsNone(c.typed_value(text, rust))
        f = self.read("f(x: u8, o: Option<u8>) -> u8")
        self.assertEqual(c.wanted_values(f, {"at": ["o=Some(3)", "x=1"]}), {"at": {"x": 1, "o": ["Some", 3]}})
        for given in (["x=1"], ["x=1", "o=None", "z=1"], ["x=300", "o=None"], ["x=1", "x=2"], ["x", "o"]):
            with self.subTest(given=given), self.assertRaises(c.CoupletError):
                c.wanted_values(f, {"at": given})
        both = self.read("g(x: &mut u8) -> bool")
        self.assertEqual(c.wanted_values(both, {"result": ["x=4", "result=true"]}), {"result": {"0": 4, "1": "true"}})
        for given in ("[0; 2305843009213693952]", "[0; 97]"):   # a report can show such a list, but nobody can ask about it
            with self.subTest(given=given), self.assertRaisesRegex(c.CoupletError, r"Write it as the card does, with no list longer than 96\.$"):
                c.wanted_values(self.read("h(x: &[u8]) -> u8"), {"at": [f"x={given}"]})

    def test_easy_inputs_come_first(self):
        rows = c.inputs_to_read(self.read("bigger(x: u8, y: u8) -> u8"), [], "", [])
        self.assertEqual(rows[:3], [{"x": 3, "y": 9}, {"x": 9, "y": 3}, {"x": 4, "y": 4}])
        rows = c.inputs_to_read(self.read("f(s: Shape, o: Option<u8>) -> u8"), [], "", [])
        self.assertEqual([c.shown_inputs(at) for at in rows[:4]], ["s=Pane(3, 9) o=Some(5)", "s=Dot o=Some(5)", "s=Line(3) o=Some(5)", "s=Pane(3, 9) o=None"])

    def test_the_contract_as_written(self):
        crate = c.HERE / "cases/bigger_weak"
        f, = c.read_crate(crate, crate / "src/lib.rt")
        written = c.as_written(crate, f)
        self.assertEqual(written, ["pub fn bigger(x: u8, y: u8) -> u8", "    ensures { specs.is_max x y result }"])
        (name, lines), = c.specs_named(crate, written)
        self.assertEqual((name, lines[-1]), ("specs.is_max", "is_max x y r = (x ≤ r) × (y ≤ r)"))
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "src").mkdir()
            head = "pub fn big(x: u8) -> u8"
            for above, doc in (("/// Another one.\n#[inline] fn small(a: u8) -> u8 { a }", []), ("/// Mine.\n#[inline] #[must_use]", ["/// Mine."]),
                               ('/// Mine.\n#[doc = "see [1]"]\n#[inline]   // hot', ["/// Mine."])):
                (Path(folder) / "src/lib.rt").write_text(source := f"{above}\n{head} {{ x }}")
                f = c.read_functions(source)[-1]
                f.file = Path("lib.rt")
                self.assertEqual(c.as_written(Path(folder), f), doc + [head])

    def test_the_specs_a_contract_names(self):
        with tempfile.TemporaryDirectory() as folder:
            crate, days = Path(folder), ["days m r ="] + [f"    cond (eqb m {m}) (r ≡ 30) (" for m in range(1, 13)] + ["    r ≡ 31))))))))))))"]
            (crate / "specs").mkdir()
            (crate / "specs/Lib.antt").write_text("\n".join(
                ["pub use Rattle.demo.specs.Order as order", "", "-- How long a month is.", "abbrev pub days : ℕ → ℕ → Type 0", *days, "abbrev pub step : ℕ → ℕ → Type 0",
                 "step zero r = r ≡ 5", "", "step (suc n) r = r ≤ n", "step-up : ℕ → ℕ", "twice : ℕ → ℕ", "twice : ℕ → ℕ"]))
            (crate / "specs/Order.antt").write_text("least {A : Type 0} (x : ℕ) : Type 0\nleast x = x ≡ 0")
            said = dict(c.specs_named(crate, ["ensures { specs.days m result × specs.step x result }", "ensures { specs.order.least x × specs.twice x × specs.nope x }"]))
        self.assertEqual(said, {"specs.days": ["-- How long a month is.", "abbrev pub days : ℕ → ℕ → Type 0", *days],
                                "specs.step": ["abbrev pub step : ℕ → ℕ → Type 0", "step zero r = r ≡ 5", "", "step (suc n) r = r ≤ n"],
                                "specs.order.least": ["least {A : Type 0} (x : ℕ) : Type 0", "least x = x ≡ 0"],
                                "specs.twice": ["-- Couplet didn't find its definition"], "specs.nope": ["-- Couplet didn't find its definition"]})

    def test_a_definition_inside_a_comment_says_nothing(self):
        now, before = ["abbrev pub low : ℕ → Type 0", "low r = r ≤ 3"], ["abbrev pub low : ℕ → Type 0", "low r = Unit"]
        for lib, says in ((["{- Until May:", *before, "-}", *now], now), (["{-", *before, "{- two -}", *before, "-}", "pub from Order use *"], ["-- Couplet didn't find its definition"]),
                          (["-- {- this opens nothing", *now], ["-- {- this opens nothing", *now]), ([now[0], "{- by cases", "low r = Unit -}", now[1]], [now[0], "{- by cases", "low r = Unit -}", now[1]])):
            with self.subTest(lib=lib), tempfile.TemporaryDirectory() as folder:
                (Path(folder) / "specs").mkdir()
                (Path(folder) / "specs/Lib.antt").write_text("\n".join(lib))
                self.assertEqual(c.specs_named(Path(folder), ["ensures { specs.low result }"]), [("specs.low", says)])

    def test_the_card(self):
        place = {"inputs": {"x": 3, "y": 9}, "allowed": [255, 9, 10], "refused": [3, 0, 8, 4], "unsettled": []}
        entry = {"function": "bigger", "verdict": "loose", "counterexample": {"inputs": {"x": 0, "y": 0}, "r": 0, "s": 1},
                 "reading": {"written": ["pub fn bigger()", "\x1b[2J"], "specs": {}, "inputs": [place]}}

        def shown():
            with contextlib.redirect_stdout(io.StringIO()) as out:
                c.show_card({"crate": "folder/two", "functions": [entry]}, {"plain": False, "colors": {}})
            return out.getvalue()

        text = shown()
        self.assertTrue(text.startswith("Margin Notes on two::bigger\n\n    pub fn bigger()\n    \\x1b[2J\n"))
        self.assertIn("  At x = 3, y = 9\n    allowed    9, 10, 255\n    refused    3, 4, 8\n", text)
        self.assertIn("  COUPLET  x=0 y=0 → both 0 and 1 pass\n  AnTT checked each result.", text)
        for allowed, refused, said in (([9], [], "  AnTT checked each allowed and refused result."), ([], [], None)):   # it couldn't settle the others
            with patch.dict(place, allowed=allowed, refused=refused, unsettled=[7]):
                self.assertIn("    unsettled  7\n", text := shown())
                self.assertIn(said, text) if said else self.assertNotIn("AnTT checked", text)
        entry["reading"]["specs"] = {"specs.long": [f"line {n}" for n in range(30)]}   # a long spec is cut, and says so
        self.assertIn("    line 23\n    -- and 6 more lines\n\n  At x = 3", shown())
        entry["reading"]["specs"] = {}
        # A function that changes its input: what stays the same comes first, one line each.
        place.update(inputs={"x": 3}, allowed=[{"x": 4, "result": 3}, {"x": 3, "result": 3}], refused=[])
        entry.update(changes=["x"], counterexample=None)
        del entry["counterexample"]
        entry.update(verdict="unknown", reason="undecided", why="no")
        self.assertIn("    allowed    x stays 3 and returns 3\n               x becomes 4 and returns 3\n    refused    none found in 2 tries\n", shown())
        entry["reading"].update(inputs=[], why="nothing to show")
        self.assertIn("  DRAFT  undecided: no\n  No examples: nothing to show.\n", shown())
        # A ONE-LINER says exactly one only where AnTT proved that one passes.
        del entry["changes"]
        entry.update(verdict="tight", strategy="omega")
        every = "a result exists for every allowed input"
        for existence, said in ((every, "at every input, exactly one result passes"), ("total and verified; " + every, "at every input, exactly one result passes"),
                                (every + c.SHORT_LISTS, "at every input, at most one result passes, and exactly one with lists of up to a million items"),
                                ("total and verified; " + every + c.BY_RATTLE, "at every input, at most one result passes, and exactly one unless the code runs out of room"),
                                ("a result confirmed at every allowed input tried, other inputs weren't checked", "at every input, at most one result passes")):
            entry["existence"] = existence
            self.assertIn(f"  ONE-LINER  exact equality, {said}\n", shown())
        for head in (["pub fn bigger()"], ["pub fn bigger() // requires nothing"], ["pub fn bigger()", "    ensures {", "        result ≡ 3 -- requires nothing", "    }"],
                     ["pub fn bigger(requires: u8)", "    ensures { specs.what-requires requires result }"]):
            entry["reading"]["written"] = ["/// This one requires nothing.", *head]
            self.assertIn("  ONE-LINER  exact equality, at every input, at most", shown())
        entry["reading"]["written"] += ["    requires { x < 9 }"]
        self.assertIn("  ONE-LINER  exact equality, at every input that requires allows, at most", shown())

    def all_but(self, *no):
        """A stand-in for AnTT that accepts every lemma but those that start like one of these."""
        def build(copy, target, timeout):
            text = (copy / "proofs/Couplet.antt").read_text()
            if not any(line.startswith(no) for line in text.splitlines()):
                return True, "", 0
            first, *rest = errors(text, no).split("error: refused")
            of = "error: computed as far as they go, the two types are `⊥` (expected) and `{}` (found)".format
            return False, first + "".join(of(("res_r ≡ 3", "in_x ≤ in_x")[n % 2]) + part for n, part in enumerate(rest)), 0
        return patch.object(c, "build", build)

    def test_a_writers_block_names_the_tactic_that_proved_it(self):
        # omega can't take a bool, so grind proves those.
        for crate, name, tactic in (("cases/holes", "below", "grind"), ("cases/impossible", "pred", "omega")):
            with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder)), self.all_but("couplet-probe", "pub couplet-steady", "pub couplet-vacuous"):
                entry, = c.check_crate(c.HERE / crate, witness=False, only=name, log=lambda _: None)["functions"]
            self.assertEqual((entry["verdict"], entry["strategy"]), ("impossible", tactic))

    def test_no_examples_if_requires_may_look_at_a_later_value(self):
        # Then nobody can tell which inputs are allowed, so the card shows none.
        no = self.all_but("couplet-probe", "pub couplet-steady", "pub couplet-impossible", "pub couplet-vacuous")
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder)), no, \
                patch.object(c, "read_contract", side_effect=AssertionError("it asked for examples")):
            entry, = c.check_crate(c.HERE / "cases/refs_traps", witness=False, only="hidden", log=lambda _: None, wanted={})["functions"]
        self.assertEqual((entry["verdict"], entry["reading"]), ("unknown", {"inputs": [], "why": "Couplet can't tell which inputs requires allows"}))

    def test_the_card_comes_after_every_verdict(self):
        # All of a crate's questions share the 10 minutes. If the card's took them, the kept part would fail, and a FREE VERSE would be a COUPLET.
        asked = []
        said = lambda word, answer: lambda *args: asked.append(word) or answer
        no = self.all_but("couplet-probe", "couplet-full", "pub couplet-unique", "pub couplet-impossible", "pub couplet-vacuous")
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder)), no, patch.object(c, "build_witness", return_value={"r": "accepted", "s": "accepted"}), \
                patch.object(c, "check_keep", said("keep", {"ok": True})), patch.object(c, "read_contract", said("read", {"inputs": []})):
            check = lambda ledger: c.check_crate(c.HERE / "cases/bigger_weak", only="bigger", log=lambda _: None, wanted={}, ledger=ledger)
            report = check({})
            check({f"{report['crate']}:bigger": {"hash": report["functions"][0]["hash"], "keep": "result"}})
        self.assertEqual(asked, ["read", "keep", "read"])

    def test_a_crate_that_couplet_cant_read(self):
        args = SimpleNamespace(crate="x", fn="f", at=None, result=None, private=False, json=False, plain=False)
        report = {"crate": "x", "error": "couldn't read the source (src/lib.rt uses #[path])", "functions": []}
        with patch.object(c, "find_crate", return_value=Path("x")), patch.object(c, "require_builder"), patch.object(c, "load_ledger", return_value={}), \
                patch.object(c, "check_crate", return_value=report), self.assertRaisesRegex(c.CoupletError, "couldn't read the source"):
            c.read(args)


class Editions(unittest.TestCase):
    """`couplet compare` asks whether a new version still promises its callers what the old one did."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        for change in (patch.object(c, "in_checkout", IN_CHECKOUT), patch.dict(os.environ, {"COUPLET_CARGO_RATTLE": "/opt/rattle/cargo-rattle"}),
                       patch.object(c, "WORK", self.root / "work")):
            change.start()
            self.addCleanup(change.stop)

    def crate(self, name, lib, **files):
        """A crate called `d` in a folder of this name."""
        for path, text in {"Rattle.json": '{"crates": {"d": {"path": ".", "deps": ["alloc"]}}}', "src/lib.rt": lib, **files}.items():
            (self.root / name / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name / path).write_text(text)
        return self.root / name

    def compare(self, old, new, antt=None, before={}, **files):
        """compare_crates, with a small AnTT. `antt` says which lemmas it accepts, by (function, question or example), or with a function.
        `before` holds more files of the old version, and `files` of the new one."""
        self.asked = []

        def look(crate_dir, log, among):
            found = c.read_crate(crate_dir, crate_dir / "src/lib.rt")
            unit = [([f"in_{p}" for p, _ in f.params], {f"in_{p}": ty for p, ty in f.params}, "in_x ≤ 9", [("res_r", {"res_r": f.ret}, "res_r ≡ in_x")])
                    for f in found for _ in "1"]
            return {"functions": [{"function": f.name, "why": f.skip} for f in found if f.skip],
                    "read": {f.name: (f, ("in_x ≤ 9", "res_r ≡ in_x", None), [says]) for f, says in zip(found, unit) if f.name in among and not f.skip}}

        def asker(copy, target, log):
            says = antt if callable(antt) else lambda name, label: (antt or {}).get(name, name == "final")

            def collect_errors(lemmas, label):
                self.asked += list(lemmas.texts)
                refusal = f"`omega`: at `in_x` = 3, `res_r` = 4, write the line `unfolding after-{label}` under the signature"
                return {key: [refusal] for key in lemmas.texts if not says("canary" if key == ("canary",) else (key[1], key[0]), label)}, None
            return lambda lemmas, label: (says("final", label), "", [], []), collect_errors

        with patch.object(c, "check_crate", look), patch.object(c, "asker", asker):
            report = c.compare_crates(self.crate("one", old, **before), self.crate("two", new, **files), log=lambda _: None)
        self.report = report
        return {e["function"]: e for e in report["functions"]}

    F = "pub fn f(x: u8) -> u8 requires { x ≤ 9 } ensures { result ≡ x } { x }\n"
    YES = {("f", kind): True for kind in c.CHANGES}

    def test_a_method_in_a_generic_impl_is_not_compared(self):
        """`count` moves to a block with another bound, so not everybody can call it any more."""
        blocks = lambda *insides: "".join(f"impl<T: {bound}> Boxed<T> {{ {inside} }}\n" for bound, inside in zip(("Small", "Big"), insides))
        count = "pub fn count(&self) -> u8 { 1 }"
        self.assertEqual(self.compare(blocks(count, ""), blocks("", count)), {})
        self.assertEqual(self.report["unread_public"], 1)

    def test_same_without_a_proof_needs_the_same_files(self):
        same = {"function": "f", "change": "same", "how": "no file outside proofs/ changed"}
        graph = lambda crate: {"Rattle.json": '{"crates": {%s}}' % crate}
        self.assertEqual((self.compare(self.F, self.F)["f"], self.asked), (same, []))
        self.assertEqual(self.compare(self.F, self.F, **{"proofs/Lib.antt": "a = 1"})["f"], same)   # no contract rests on the crate's own proofs
        for lib, files in ((self.F + "// More.", {}), (self.F.replace("{ x }", "{ let y = x; y }"), {}), (self.F, {"specs/Lib.antt": "a = 1"}), (self.F, {"lemmas/Lib.antt": "a = 1"}),
                           (self.F, {"src/table.txt": "1"}), (self.F, {"proofs/Impls.antt": "a = 1"}), (self.F, {"proofs/Impls/Order.antt": "a = 1"}), (self.F, {"theory/A.antt": "a = 1"}),
                           (self.F, graph('"d": {"path": ".", "deps": ["alloc"], "some": true}')), (self.F, graph('"d": {"path": ".", "deps": ["std"]}')), (self.F, graph('"e": {"path": ".", "deps": ["alloc"]}'))):
            with self.subTest(lib=lib, files=files):
                shutil.rmtree(self.root / "two")
                self.assertNotIn("how", self.compare(self.F, lib, self.YES, **files)["f"])
                self.assertTrue(self.asked)
        where = self.F + "const P: &str = file!();"   # the same words, and they say something else in another folder
        self.assertNotIn("how", self.compare(where, where, self.YES)["f"])
        # A folder can be a link, in a checkout. What's behind it counts by the names that lead there.
        one, two = (self.crate(name, self.F, **{"shared/a.rt": "1", "shared/Impls.antt": text}) for name, text in (("one", "a = 1"), ("two", "a = 2")))
        self.assertEqual(c.files_of(one / "src"), c.files_of(two / "src"))
        for crate in (one, two):
            (crate / "src/deep").symlink_to("../shared")
        self.assertEqual({name for name, _ in set(c.files_of(one)) ^ set(c.files_of(two))}, {"shared/Impls.antt", "src/deep/Impls.antt"})
        self.assertIn("src/deep/a.rt", dict(c.files_of(one)))

    def test_what_belongs_to_a_function_moves_with_it(self):
        g = self.F.replace("fn f", "fn g")
        for mark in ("#[total]\n// It ends.\n#[inline]\n", "#[total] /* it ends */ #[inline] ", "# [total] ", "#[\n    total\n]\n\n#[doc = \"]\"]\n"):
            with self.subTest(mark=mark):   # the same marks in the same order, but on the other function
                found = self.compare(mark + self.F + g, self.F + mark + g, {**self.YES, **{("g", kind): True for kind in c.CHANGES}})
                self.assertEqual({name: e["change"] for name, e in found.items()}, {"f": "weaker", "g": "stronger"})

    def test_yes_needs_a_proof_and_no_an_example(self):
        other = self.F.replace("result ≡ x", "result ≤ x")
        example = {"inputs": {"x": 3}, "result": 4}
        for antt, change, parts in (
                (self.YES, "same", {"asks": "same", "promises": "same"}),
                ({**self.YES, ("f", "promises"): False, ("f", "promises-example"): True}, "weaker", {"promises": "less", "promises_example": example}),
                ({**self.YES, ("f", "promised"): False, ("f", "promised-example"): True}, "stronger", {"promises": "more", "promises_example": example}),
                ({**self.YES, ("f", "asks"): False, ("f", "asks-example"): True}, "weaker", {"asks": "more", "asks_example": {"inputs": {"x": 3}}}),
                ({**self.YES, ("f", "asked"): False, ("f", "asked-example"): True}, "stronger", {"asks": "less", "asks_example": {"inputs": {"x": 3}}}),
                ({**self.YES, ("f", "promised"): False}, "safe", {"promises": "no less"}),   # a proof one way, and nothing the other way
                ({**self.YES, ("f", "asked"): False}, "safe", {"asks": "no more"}),
                ({**self.YES, ("f", "promises"): False}, "unknown", {"promises": "unknown"}),
                ({}, "unknown", {"asks": "unknown", "promises": "unknown"}),
                ({**self.YES, "final": False}, "unknown", {"why": "the final build of the proofs failed"}),
                ({**self.YES, "canary": True}, "unknown", {"why": "the crate's proofs aren't checked (a deliberately wrong one passed)"})):
            with self.subTest(change=change, parts=parts):
                entry = self.compare(self.F, other, antt)["f"]
                self.assertEqual(entry["change"], change)
                self.assertLessEqual(parts.items(), entry.items())
        with self.assertRaisesRegex(c.CoupletError, "has a proof and an example against it"):
            self.compare(self.F, other, lambda name, label: label == "compare-3")

    def test_functions_that_are_not_in_both(self):
        g = "pub fn g(x: u8) -> u8 ensures { result ≡ x } { x }\n"
        self.assertEqual({k: e["change"] for k, e in self.compare(self.F, g).items()}, {"f": "gone", "g": "new"})
        # A macro may make it. Then it may well be there, and Couplet can't see it.
        hidden = "macro_rules! make { ($n:ident) => { pub fn $n() -> u8 { 1 } } }\nmake!(f);\n"
        entry = self.compare(self.F, g + hidden)["f"]
        self.assertEqual(entry["change"], "unknown")
        self.assertIn("it isn't among the functions that Couplet can read in the new version", entry["why"])

    def test_tests_are_not_for_callers(self):
        one = "pub fn f(x: u8) -> u8 ensures { true } { x }"
        found = self.compare(one + " #[test] pub fn t() { }", one + " #[test] #[unconfined] pub fn t() { } #[test] pub fn u() { }")
        self.assertEqual(list(found), ["f"])

    def test_another_signature_or_type(self):
        for old, new in ((self.F, self.F.replace("u8 r", "u16 r")), ("struct P(u8); " + self.F.replace("x: u8", "x: P"), "struct P(u16); " + self.F.replace("x: u8", "x: P"))):
            with self.subTest(new=new):
                self.assertEqual(self.compare(old, new)["f"]["change"], "retyped")
        # AnTT writes the fields of a case without their names. So AnTT sees no change when two of them swap places, and a caller does.
        shapes = "enum Shape { Dot, Pane { w: u8, h: u8 } } struct Two { s: Shape }\n"
        for ty in ("Shape", "Option<Shape>", "Vec<Shape>", "Two"):
            for new in (shapes.replace("w: u8, h: u8", "h: u8, w: u8"), shapes.replace("w: u8, h", "wide: u8, h"), shapes.replace("{ w: u8, h: u8 }", "(u8, u8)")):
                with self.subTest(ty=ty, new=new):
                    text = self.F.replace("x: u8", f"x: {ty}")
                    self.assertEqual(self.compare(shapes + text, new + text, self.YES)["f"]["change"], "retyped")
        # The names in it can lead to another type now. AnTT sees two types that are made alike, and a caller doesn't.
        apart = {f"src/{name}.rt": "#[derive(Drop)] pub struct P { pub n: u8 }" for name in ("a", "b")}
        lib = lambda name: f"pub mod {name}; use {name}::P;\n" + self.F.replace("x: u8", "x: P")
        for old, new, change in (("a", "b", "unknown"), ("a", "a", "same")):
            shutil.rmtree(self.root / "one", ignore_errors=True)
            shutil.rmtree(self.root / "two", ignore_errors=True)
            self.crate("one", lib(old), **{f"src/{old}.rt": apart[f"src/{old}.rt"]})
            entry = self.compare(lib(old), lib(new) + "// More.", self.YES, **{f"src/{new}.rt": apart[f"src/{new}.rt"]})["f"]
            self.assertEqual(entry["change"], change)
            self.assertIn("comes from another module" if change == "unknown" else "same", str(entry))
        # And the same with a type from another crate, or with one that was in this crate before.
        own = "#[derive(Clone, Copy)] pub struct P { pub n: u8 }\n"
        below = lambda name: {"Rattle.json": json.dumps({"crates": {"d": {"path": ".", "deps": [name]}, name: {"path": name}}}), f"{name}/src/lib.rt": own}
        for old, new, change in (("a", "b", "unknown"), ("a", "a", "same"), ("a", "", "unknown"), ("", "a", "unknown")):
            with self.subTest(old=old, new=new):
                shutil.rmtree(self.root / "one", ignore_errors=True)
                shutil.rmtree(self.root / "two", ignore_errors=True)
                was, now = ((f"use {name}::P;\n" if name else own) + self.F.replace("x: u8", "x: P") for name in (old, new))
                entry = self.compare(was, now + "// More.", self.YES, before=below(old) if old else {}, **(below(new) if new else {}))["f"]
                self.assertEqual(entry["change"], change)
                self.assertIn("another module or crate" if change == "unknown" else "same", str(entry))
        # Only the parameter's name is another one, and its callers don't use that.
        self.assertEqual(self.compare(self.F, self.F.replace("x", "n"), self.YES)["f"]["change"], "same")
        # In the lemmas, `old-` and `new-` stand in front of each type of the crate. A parameter's name can end like that too.
        text = "enum E { A, B(u8) }\npub fn f(old: Option<u8>, is_new: E) -> u8 ensures { result ≡ 1 } { 1 }\n"
        for new in (text + "// More.", text.replace("is_new", "n"), text.replace("old", "x_new")):
            with self.subTest(new=new):
                self.assertEqual(self.compare(text, new, self.YES)["f"]["change"], "same")

    def test_a_signature_without_a_contract(self):
        # Then nothing asks AnTT, so what the types are made of has to be read here.
        types = "pub struct P { pub a: u8 } pub struct Q { pub p: P } pub enum E { A, B } pub type N = u8; pub const K: usize = 3; pub const L: usize = 5;\n"
        bare = lambda head: f"pub fn {head} {{ loop {{}} }}"
        for head, old, new in (("f(x: Q) -> u8", "a: u8", "a: u16"), ("f() -> N", "= u8", "= u16"), ("f(x: [u8; K])", "= 3", "= 4"), ("f(x: &mut P)", "a: u8", "a: u8, b: u8"),
                               ("f(x: &[E])", "A, B", "A")):
            with self.subTest(head=head):
                self.assertEqual(self.compare(types + bare(head), types.replace(old, new) + bare(head))["f"]["change"], "retyped")
                self.assertEqual(self.compare(types + bare(head), types.replace("= 5", "= 6") + bare(head))["f"]["change"], "bare")
        # With a cfg in the crate, the real build may not have it.
        for old, new, change in ((bare("f(x: u8)"), "#[cfg(any())] " + bare("f(x: u8)"), "unknown"), ("#[cfg(any())] " + bare("f(x: &dyn T)"), bare("f(x: &dyn T)"), "unknown"),
                                 ("pub struct P; impl P { %s }" % bare("f()"), "pub struct P; #[cfg(any())] impl P { %s }" % bare("f()"), "retyped")):
            with self.subTest(new=new):
                self.assertEqual([e["change"] for e in self.compare(old, new).values()], [change])
        # The body of a const fn can be a part of a type, too.
        half = "pub const fn half(n: usize) -> usize { n / 2 }\n" + bare("f(x: [u8; half(4)])")
        self.assertEqual(self.compare(half, half.replace("n / 2", "n / 3"))["f"]["change"], "retyped")
        other = "const fn other() -> usize { 1 }\n"   # and this one is no part of it
        self.assertEqual(self.compare(half + other, half + other.replace("1", "2"))["f"]["change"], "bare")
        # A unit test isn't in the real build. Its words are no part of a type, and hide nothing that a `*` brings out.
        unit = "#[cfg(test)] mod tests { use super::*; #[test] fn t() { let q: Q = made(1); } }"
        self.assertEqual(self.compare(types + bare("f(x: Q)") + unit, types + bare("f(x: Q)") + unit.replace("1", "2"))["f"]["change"], "bare")
        self.assertEqual(self.compare(types + bare("f(x: Q)"), types + bare("f(x: Q)") + unit)["f"]["change"], "bare")
        self.assertEqual(self.compare(types + bare("f(x: Q)"), types + bare("f(x: Q)") + unit.replace("test", "any()", 1))["f"]["change"], "retyped")
        # A mark for the whole file is no part of the type below it, and another layout is no other type.
        for old, new, change in (("#![total]\n", "", "weaker"), ("", "#![never_panics]\n", "stronger"), ("", "#![allow(dead_code)]\n", "bare"), ("", "#![dialect(Rust)]\n", "unknown")):
            with self.subTest(old=old, new=new):
                self.assertEqual(self.compare(old + types + bare("f(x: P)"), new + types + bare("f(x: P)"))["f"]["change"], change)
        for new, change in (("pub struct P\n{\n    pub a : u8,\n}", "bare"), ("pub struct P { pub a: (u8,) }", "retyped")):
            with self.subTest(new=new):
                self.assertEqual(self.compare(types + bare("f(x: P)"), types.replace("pub struct P { pub a: u8 }", new) + bare("f(x: P)"))["f"]["change"], change)
        one = "pub type One = (u8);\n" + bare("f(x: One)")
        self.assertEqual(self.compare(one, one.replace("u8", "u8,"))["f"]["change"], "retyped")   # a tuple now
        # A constant with braces of its own, and a type that shares its name with a parameter.
        size = "pub const SIZE: usize = if true { 4 } else { 8 };\n" + bare("f(x: [u8; SIZE])")
        self.assertEqual(self.compare(size, size.replace("8", "9"))["f"]["change"], "retyped")
        point = "pub struct point { pub a: u8 }\n" + bare("f(point: point) -> u8")
        self.assertEqual(self.compare(point, point.replace("a: u8", "a: u16"))["f"]["change"], "retyped")
        # A type can have a rule of its own. If the rule may rest on a spec that changed, Couplet can't tell.
        even, spec = "#[derive(Drop)] pub struct Even { n: u8, ghost even: { specs.is_even n } }\n" + bare("f() -> Even"), "pub is_even : ℕ → Type 0\nis_even n = n ≡ "
        self.crate("one", even, **{"specs/Lib.antt": spec + "4"})
        for lib, more, change in ((even, "4", "bare"), (even, "5", "unknown"), (even.replace("n }", "(n) }"), "5", "retyped")):
            with self.subTest(lib=lib, more=more):
                entry = self.compare(even, lib, **{"specs/Lib.antt": spec + more})["f"]
                self.assertEqual(entry["change"], change)
        about = lambda crate: "ghost { from Rattle.%s.specs use ◌⊏◌ };\n" % crate + even   # that line has the words `ghost` and `specs` too
        self.assertEqual(self.compare(about("a"), about("b"), **{"specs/Lib.antt": spec + "5"})["f"]["change"], "unknown")
        self.assertIn("a type in its signature has a rule of its own", self.compare(even, even, **{"specs/Lib.antt": spec + "5"})["f"]["why"])
        (self.root / "one/specs/Lib.antt").write_text(spec + "4")
        self.assertEqual(self.compare(types + bare("f(x: Q)"), types + bare("f(x: Q)"), **{"specs/Lib.antt": spec + "5"})["f"]["change"], "bare")   # no rule here
        (self.root / "one/specs/Lib.antt").unlink()
        (self.root / "two/specs/Lib.antt").unlink()
        lib = "mod types; pub use types::*;\n" + bare("f(x: Q) -> u8")   # and when they stand in a file of their own, without functions
        self.crate("one", lib, **{"src/types.rt": types})
        for text, change in ((types + "// More.", "bare"), (types.replace("a: u8", "a: u16"), "retyped"), (types.replace("= 5", "= 6"), "bare")):
            with self.subTest(text=text):
                self.assertEqual(self.compare(lib, lib, **{"src/types.rt": text})["f"]["change"], change)
        method = "pub struct P { pub a: u8 } impl P { pub fn g(self) -> u8 { 1 } }"
        self.assertEqual(self.compare(method, method.replace("a: u8", "b: u8"))["P::g"]["change"], "retyped")
        # Not the names of its parameters or of its lifetimes, but which ones are the same.
        for old, new, change in (("f(x: f32) -> f32", "f(y: f32) -> f32", "bare"), ("f<T: Copy>(x: T) -> T", "f<T: Copy>(y: T) -> T", "bare"), ("f<T: Copy>(x: T)", "f<T: Clone>(x: T)", "retyped"),
                                 ("f(x: f32)", "f(x: f64)", "retyped"), ("f(t: &str)", "f(t: &'static str)", "retyped"), ("f<'a>(x: &'a u8) -> &'a u8", "f<'b>(x: &'b u8) -> &'b u8", "bare"),
                                 ("f<'a, 'b>(x: &'a u8, y: &'b u8) -> &'a u8", "f<'a>(x: &'a u8, y: &'a u8) -> &'a u8", "retyped"),
                                 ("f<'a>(x: &'a u8, y: &u8) -> &'a u8", "f<'a>(x: &u8, y: &'a u8) -> &'a u8", "retyped"),
                                 # What stands behind these can be another type now, with other promises.
                                 ("f() -> impl Fn(u8) -> u8", "f() -> impl Fn(u8) -> u8", "unknown"), ("f(x: ty!())", "f(x: ty![])", "retyped"), ("f(x: ty!())", "f(x: ty!())", "unknown"),
                                 ("f(x: u8) -> u8", "f(x: Q) -> u8", "retyped")):
            with self.subTest(old=old, new=new):
                self.assertEqual(self.compare(types + bare(old), types + bare(new) + "// More.")["f"]["change"], change)
        # The same with a contract, where AnTT doesn't see a lifetime.
        pick = "pub fn f<'a>(x: &'a u8, y: &u8) -> &'a u8 requires { x.now ≡ y.now } ensures { result.now ≡ x.now } { x }"
        self.assertEqual(self.compare(pick, pick.replace("x: &'a u8, y: &u8", "x: &u8, y: &'a u8"), self.YES)["f"]["change"], "retyped")
        self.assertEqual(self.compare(method, method.replace("self", "p: P"))["P::g"]["change"], "retyped")

    def test_nothing_to_compare_is_never_same(self):
        # What the text of a signature means can change in ways that Couplet doesn't follow. So without a contract it claims nothing.
        for old, new in (("pub trait Low { const N: u8; } pub fn f<T: Low>(x: &T) { }", "pub trait Low { const N: u16; } pub fn f<T: Low>(x: &T) { }"),
                         ("pub fn f() -> [u8; { 4 }] { loop {} }", "pub fn f() -> [u8; { 8 }] { loop {} }"), ("pub fn f() { }", "pub fn f() { }")):
            with self.subTest(new=new):
                self.assertIn(self.compare(old, new)["f"]["change"], ("bare", "retyped"))
        lib, files = "mod inner; pub use inner::g;", {"src/inner.rt": "pub fn g() {} pub fn h() {}"}   # a line that names the function itself is no type of its
        self.crate("one", lib, **files)
        self.assertEqual(self.compare(lib, lib + "pub use inner::h;", **files)["inner::g"]["change"], "bare")
        own = "pub enum Ordering { Less } pub struct String;\n"   # the crate's own, or the library's
        for old, new in (("f() -> Ordering", "f() -> std::cmp::Ordering"), ("f(t: String)", "f(t: std::string::String)"), ("f(t: Vec<String>)", "f(t: Vec<std::string::String>)")):
            with self.subTest(new=new):
                self.assertEqual(self.compare(*(f"{own}pub fn {head} {{ loop {{}} }}" for head in (old, new)))["f"]["change"], "retyped")
        # A clause that Couplet can't read hides the ones behind it. That's no function without a contract.
        ghost = "pub fn f(x: u8) -> u8 ghost limit: { ℕ } requires { x < 200 } ensures { result ≤ limit } { x }"
        entry = self.compare(ghost, ghost.replace("200", "100"))["f"]
        self.assertEqual((entry["change"], entry["why"]), ("unknown", "Couplet can't read one of its clauses"))
        self.assertEqual(self.compare(ghost, ghost)["f"], {"function": "f", "change": "same", "how": "no file outside proofs/ changed"})
        self.assertEqual(self.compare(ghost, ghost + "// More.")["f"]["change"], "unknown")
        self.assertEqual(self.compare(ghost, "pub fn f(x: u8) -> u8 { x }")["f"]["change"], "unknown")
        # A constant in braces is no body, so what follows is still there. AnTT gets the contract behind it, or nobody claims anything.
        for size in ("[u8; { 2 * 2 }]", "Grid<{ 2 * 2 }>", "([u8; { 4 }], u8)", "[[u8; { 2 }]; { 3 }]", "[u8; { 2 } as usize]"):
            with self.subTest(size=size):
                lib = f"pub struct Grid<const N: usize>([u8; N]); pub fn f(x: u8) -> {size} requires {{ x < 100 }} {{ loop {{}} }}\n" + self.F.replace("fn f", "fn after")
                found = self.compare(lib, lib.replace("100", "50"), {("after", kind): True for kind in c.CHANGES})
                self.assertEqual({name: e["change"] for name, e in found.items()}, {"f": "unknown", "after": "same"})
        # A module without a file. Rattle doesn't build that, so there's no telling what the crate promises.
        with self.assertRaisesRegex(c.CoupletError, r"can't read the new version \(there's no file for `mod deep;` in src/lib.rt\)"):
            self.compare(self.F, "pub mod deep;\n" + self.F)

    def test_a_pub_use_that_changed(self):
        g = {"src/inner.rt": "pub fn g(x: u8) -> u8 { x }\npub fn h(x: u8) -> u8 { x }\n"}
        self.crate("one", "", **g)
        for old, new, changed, found in (("pub use inner::g;", "pub use inner::g;", False, {"inner::g": "bare"}),
                                         ("pub use inner::g;", "pub use inner::{h, g};", False, {"inner::g": "bare", "inner::h": "new"}),   # g still leads to g
                                         ("pub use inner::{g, h};", "pub use inner::h;", True, {"inner::g": "gone", "inner::h": "bare"}),
                                         ("pub use inner::{g as a, h as b};", "pub use inner::{g as b, h as a};", True, {"inner::g": "bare", "inner::h": "bare"}),
                                         ("pub use inner::*;", "pub use inner::*; pub use std::mem::swap as g;", True, {"inner::g": "bare", "inner::h": "bare"})):
            with self.subTest(new=new):
                entries = self.compare(f"mod inner; {old}", f"mod inner; {new}", **g)
                self.assertEqual({name: e["change"] for name, e in entries.items()}, found)
                self.assertEqual(self.report.get("exports_changed", False), changed)
        lines = list(c.uses_in("pub use a::{b, c as d, e::{self, f}}; use x::y; pub(crate) use super::z; #[inline] pub use g :: *; mod m { pub use super::k; }", "", ("up",)))
        self.assertEqual([one[1] for one in lines if one[2]], ["a::b", "a::c as d", "a::e::self", "a::e::f", "g::*", "super::k"])
        self.assertEqual([one[4] for one in lines], [("up", "a", "b"), ("up", "a", "c"), ("up", "a", "e"), ("up", "a", "e", "f"), ("up", "x", "y"), ("z",), ("up", "g", "*"), ("up", "k")])
        self.assertEqual([one[3] + one[5] for one in lines[-2:]], [("up", "inline"), ("up", "m", "", "", "mod m {")])
        # Each of these is the same where it's written. But the name that callers use can lead to the other one now.
        two = {f"src/v{n}.rt": f"pub fn run(x: u8) -> u8 ensures {{ result ≡ {n} }} {{ {n} }}\npub fn low(x: u8) -> u8 ensures {{ result ≡ x }} {{ x }}\n" for n in (1, 2)}
        self.crate("one", "", **two)
        for old, new, found in (("pub use v1::{run, low};", "pub use v2::run; pub use v1::low;", {"v1::run": "unknown", "v1::low": "same"}),
                                ("pub use v1::{run as a, low as b};", "pub use v1::{run as b, low as a};", {"v1::run": "unknown", "v1::low": "unknown"}),
                                ("pub use v1::*;", "pub use v1::*; pub use v2::low as run;", {"v1::run": "unknown", "v1::low": "unknown"}),
                                ("pub use v1::{run, low};", "pub use v1::{run, low, low as other};", {"v1::run": "same", "v1::low": "same"}),
                                # A name of the file's own stands in front of the one from a `*`.
                                ("pub use v1::*;", "pub use v1::*; pub fn run() { }", {"v1::run": "unknown", "v1::low": "same"}),
                                ("pub use v1::*; pub fn run() { }", "pub use v1::*;", {"v1::run": "unknown", "v1::low": "same"}),
                                ("pub use v1::*;", "pub use v1::*; use v2::{low, run};", {"v1::run": "unknown", "v1::low": "unknown"}),
                                ("pub use v1::*;", "pub use v1::*; make! { low }", {"v1::run": "same", "v1::low": "unknown"}),
                                ("pub use v1::*;", "pub use v1::*; pub fn other(run: u8) { let low = run; }", {"v1::run": "same", "v1::low": "same"}),
                                ("pub use v1::run;", "pub use v1::run; pub fn low() { }", {"v1::run": "same"}),
                                ("pub use v1::*;", "pub use v1::*; #[cfg(test)] mod tests { use super::*; #[test] fn t() { run(1); } }", {"v1::run": "same", "v1::low": "same"}),
                                ("pub use v1::*;", "pub use v1::*; #[cfg(test)] fn run() { }", {"v1::run": "unknown", "v1::low": "unknown"}),   # the crate uses cfg on more than a module now
                                ("pub mod names { pub use crate::v1::*; } pub use names::*;", "pub mod names { pub use crate::v1::*; } pub use names::*; fn run() { }", {"v1::run": "unknown", "v1::low": "same"}),
                                ("pub mod names { pub use crate::v1::*; } pub use names::*;", "pub mod names { pub use crate::v1::*; }", {"v1::run": "unknown", "v1::low": "unknown"}),
                                # One line gives a name that the next one takes.
                                ("pub mod names { pub use crate::v1::run as go; } pub use names::go as other;", "pub mod names { pub use crate::v2::run as go; } pub use names::go as other;", {"v1::run": "unknown"}),
                                ("use v1::run as go; pub use v1::run as inner; pub use inner as other;", "use v1::run as go; pub use v1::run as inner; pub use v2::run as other;", {"v1::run": "unknown"}),
                                # So does a private line, for the names in its own module.
                                ("use v1 as m; pub use m::run;", "use v2 as m; pub use m::run;", {"v1::run": "unknown"}),
                                ("use v1 as m; pub use m::*;", "use v2 as m; pub use m::*;", {"v1::run": "unknown", "v2::run": "unknown"}),
                                ("use v1 as m; use m as n; pub use n::run;", "use v2 as m; use m as n; pub use n::run;", {"v1::run": "unknown"}),
                                ("use v1 as m; pub use m::*;", "use v1 as m; pub use m::*; struct More;", {"v1::run": "same", "v1::low": "same"}),
                                ("mod up { pub(crate) use crate::v1 as m; pub mod low { pub use super::m::run; } } pub use up::low::run;",
                                 "mod up { pub(crate) use crate::v2 as m; pub mod low { pub use super::m::run; } } pub use up::low::run;", {"v1::run": "unknown"}),
                                ("mod a { pub use crate::v1 as go; } mod b { pub use crate::v2 as go; } use a::*; pub use go::run;",
                                 "mod a { pub use crate::v1 as go; } mod b { pub use crate::v2 as go; } use b::*; pub use go::run;", {"v1::run": "unknown"}),
                                ("pub use v1::run; use v2::low; fn g() { use crate::v1; }", "pub use v1::run;", {"v1::run": "same"}),   # no `pub use` goes through these
                                # The line is the same, but nobody outside gets to it.
                                ("pub mod names { pub use crate::v1::run; }", "mod names { pub use crate::v1::run; }", {"v1::run": "unknown"}),
                                ("pub mod names { pub use crate::v1::run; }", "#[cfg(test)] pub mod names { pub use crate::v1::run; }", {"v1::run": "unknown"}),
                                ("pub mod r#type { pub use crate::v1::run; }", "mod r#type { pub use crate::v1::run; }", {"v1::run": "unknown"}),
                                ("use v1 as r#go; pub use go::run;", "use v2 as r#go; pub use go::run;", {"v1::run": "unknown"}),
                                ("pub mod r#type { pub use crate::v1::run; } pub use r#type::*;", "pub mod r#type { pub use crate::v1::run; }", {"v1::run": "unknown"}),
                                ("pub use v1::*;", "pub use v1::*; pub struct r#run;", {"v1::run": "unknown", "v1::low": "same"}),
                                ("fn one(x: &u8) -> impl Copy + use<'_> { x } pub use v1::run;", "fn one(x: &u8) -> impl Copy + use<'_> { x } pub use v2::run;", {"v1::run": "unknown"}),
                                # A line in a macro says what it brings out only where the macro is used.
                                ("macro_rules! out { ($m:ident) => { pub use $m::run; } } out!(v1);", "macro_rules! out { ($m:ident) => { pub use $m::run; } } out!(v2);", {"v1::run": "unknown"}),
                                ("macro_rules! out { () => { pub use v1::run; } } out!();", "macro_rules! out { () => { pub use v1::run; } }", {"v1::run": "unknown"}),
                                ("macro_rules! way { ($m:ident) => { use $m as go; } } way!(v1); pub use go::run;",
                                 "macro_rules! way { ($m:ident) => { use $m as go; } } way!(v2); pub use go::run;", {"v1::run": "unknown"})):
            with self.subTest(new=new):
                entries = self.compare(f"mod v1; mod v2; {old}", f"mod v1; mod v2; {new}", lambda name, label: name != "canary", **two)
                self.assertEqual({name: e["change"] for name, e in entries.items() if name in found}, found)

    def test_two_stars_that_bring_one_name(self):
        # Then the name leads to neither, and Rattle refuses it where a caller uses it.
        run, low = (f"pub fn {name}(x: u8) -> u8 ensures {{ result ≡ x }} {{ x }}\n" for name in ("run", "low"))
        both, one = "mod v1; mod v2; pub use v1::*; pub use v2::*;", "mod v1; mod v2; pub use v1::*;"
        for old, new, before, after, change in ((both, both, low, low + run, "unknown"), (both, both, low + run, low, "unknown"), (both, both, low + run[4:], low + run, "unknown"),
                                                (one, both, low + run, low + run, "unknown"), (both, both, low, low + "pub struct run;", "unknown"),
                                                (both, both, low, low + run[4:], "same"), (one, both, low, low, "same"), (one, one, low, low + run, "same"),
                                                (both, both, low + run, low + run.replace("{ x }", "{ (x) }"), "same")):
            with self.subTest(old=old, new=new, before=before, after=after):
                self.crate("one", old, **{"src/v1.rt": run, "src/v2.rt": before})
                entries = self.compare(old, new, lambda name, label: name != "canary", **{"src/v1.rt": run, "src/v2.rt": after})
                self.assertEqual(entries["v1::run"]["change"], change)

    def test_a_line_in_another_module_that_leads_on(self):
        files = {"src/deep.rt": self.F, "src/mid.rt": "pub use crate::deep::*;\n"}
        lib = "mod deep; pub mod mid; pub use mid::*;\n"
        for old, new, more, change in ((lib, lib + "// More.", {}, "same"), (lib, lib + "pub fn f() { }", {}, "unknown"), (lib, lib.replace("pub use mid::*;", ""), {}, "unknown"),
                                       (lib, lib, {"src/mid.rt": files["src/mid.rt"] + "pub fn f() { }"}, "unknown"),
                                       ("mod deep; pub mod mid;", "mod deep; mod mid;", {}, "unknown"), ("mod deep; pub mod mid;", "mod deep; #[cfg(test)] pub mod mid;", {}, "unknown")):
            with self.subTest(new=new, more=more):
                self.crate("one", old, **files)
                entries = self.compare(old, new, lambda name, label: name != "canary", **files | more)
                self.assertEqual(entries["deep::f"]["change"], change)
                self.assertEqual(self.report.get("exports_changed", False), change == "unknown")
        # Without a contract it stays BARE, and the report says that a name can lead elsewhere.
        g = {"src/deep.rt": "pub fn f(x: u8) -> u8 { x }"}
        self.crate("one", "mod deep; pub use deep::*;", **g)
        for new, change in (("mod deep; pub use deep::*; pub fn f(x: u8) -> u8 requires { x < 5 } { x }", "bare"), ("mod deep; #[cfg(test)] pub use deep::*;", "unknown")):
            self.assertEqual(self.compare("mod deep; pub use deep::*;", new, **g)["deep::f"]["change"], change)
            self.assertTrue(self.report["exports_changed"])

    def test_a_file_that_is_no_part_of_the_crate(self):
        self.assertEqual(self.compare(self.F, self.F, self.YES, **{"src/scratch.rt": "mod wip {"})["f"]["change"], "same")

    def test_functions_that_couplet_cannot_read(self):
        hidden = "pub mod deep { pub fn g(x: u8) -> u8 ensures { result ≡ x } { x } }\n"
        self.compare(self.F + hidden, self.F)
        self.assertEqual(self.report["unread_public"], 1)   # it's gone, and nothing else would say so
        self.compare(self.F + hidden, self.F + hidden)
        self.assertNotIn("unread_public", self.report)

    def test_a_private_module_has_no_callers(self):
        g = {"src/inner.rt": "pub fn g(x: u8) -> u8 ensures { result ≡ x } { x }\n"}
        for lib, found in (("mod inner;\n", ["f"]), ("pub mod inner;\n", ["f", "inner::g"]), ("mod inner; pub use inner::g;\n", ["f", "inner::g"]), ("mod inner; pub use inner::*;\n", ["f", "inner::g"]),
                           ("pub(crate) mod inner;\n", ["f"])):
            with self.subTest(lib=lib):
                self.assertEqual(sorted(c.Version("new", self.crate("two", lib + self.F, **g)).functions), found)

    def test_two_modules_with_one_name(self):
        files = {"src/a.rt": "pub mod util;", "src/b.rt": "pub mod util;", "src/a/util.rt": self.F, "src/b/util.rt": self.F}
        both = "pub mod a; pub mod b;"
        for old, new, more, change in ((both, both, {"src/a.rt": "mod util;"}, "gone"), (both, "mod a; pub mod b;", {}, "gone"), (both, both, {"src/b.rt": "mod util;"}, "same"),
                                       # A `pub use` may still bring it out, but nobody gets to a::util::f by that path now.
                                       (both + "pub use a::util::f;", "mod a; pub mod b; pub use a::util::f;", {}, "gone"), (both + "pub use b::util::f;", "mod a; pub mod b; pub use b::util::f;", {}, "gone"),
                                       ("mod a; pub mod b; pub use a::util::f;", both + "pub use a::util::f;", {}, "same")):
            with self.subTest(old=old, new=new, more=more):
                self.crate("one", old, **files)
                entry = self.compare(old, new, {("a::util::f", kind): True for kind in c.CHANGES}, **files | more)["a::util::f"]
                self.assertEqual(entry["change"], change)
                if change == "gone":
                    self.assertEqual(c.news_of(entry), "its module is private now, so its callers can't get to it by that path" if "pub use" in new else "its callers have nothing to call")

    def test_a_method_whose_module_became_private(self):
        method = "pub struct S;\nimpl S { pub fn get(x: u8) -> u8 ensures { result ≡ x } { x } }"
        for text, kept in ((method, "same"), (method.replace("ensures { result ≡ x } ", ""), "bare")):
            for old, new, change in (("pub mod bits;", "mod bits;", "unknown"), ("mod bits;", "mod bits; struct More;", kept), ("mod bits;", "pub mod bits;", kept)):
                with self.subTest(text=text, old=old, new=new):
                    self.crate("one", old, **{"src/bits.rt": text})
                    entry = self.compare(old, new, {("bits::S::get", kind): True for kind in c.CHANGES}, **{"src/bits.rt": text})["bits::S::get"]
                    self.assertEqual(entry["change"], change)
                    self.assertEqual("its module is private now" in c.news_of(entry), change == "unknown")

    def test_a_crate_below_that_changed(self):
        def pair(old, new, top=self.F, some=""):
            folders = []
            for name, below, more in (("one", old, ""), ("two", new, some)):
                folders.append(self.crate(name, "", **{"Rattle.json": '{"crates": {"d": {"path": "d", "deps": ["low"]}, "low": {"path": "low"%s}}}' % more, "d/src/lib.rt": top, "low/src/lib.rt": below}) / "d")
            return c.changed_below(*folders)

        low = "pub const N: u8 = 3; pub fn g(x: u8) -> u8 ensures { result ≡ x } { x }"
        self.assertIsNone(pair(low, low))
        for new in (low.replace("3", "4"), low.replace("{ x }", "{ 0 + x }"), low + "// More."):   # a macro of d's can bring any of it into a contract here
            self.assertEqual(pair(low, new), "low")
        self.assertEqual(pair(low, low, some=', "some": true'), "low")
        with self.assertRaisesRegex(c.CoupletError, "low, which this crate needs, changed too"):
            c.compare_crates(self.root / "one/d", self.root / "two/d")

    def test_a_crate_that_asks_for_its_own_name(self):
        # Couplet's copy calls the old version couplet_old_d, so there `module_path!()` is a longer text.
        lib = "pub const LONG: usize = module_path!().len();\n"
        for old, new, change in ((lib + self.F, lib + self.F + "// More.", "unknown"), (lib + self.F, self.F, "unknown"), (self.F, lib + self.F, "same"), (lib + self.F, lib + self.F, "same"),
                                 ("// No module_path! here.\n" + self.F, self.F, "same")):
            with self.subTest(old=old, new=new):
                self.assertEqual((entry := self.compare(old, new, self.YES)["f"])["change"], change)
                self.assertEqual("module_path" in entry.get("why", ""), change == "unknown")
        self.assertEqual(self.compare(lib + "pub fn f() { }", lib + "pub fn f() { } // More.")["f"]["change"], "bare")

    def test_a_version_from_git_that_does_not_build(self):
        crate = self.crate("one", self.F)
        with patch.object(c, "build", return_value=(False, "error: no such thing\n --> src/lib.rt:1:1\n", 1)):
            why = lambda: c.check_crate(crate, log=lambda _: None, among={"f"})["functions"][0]["why"]
            self.assertEqual(why(), "the crate doesn't build; see why with: cargo-rattle prove")
            with patch.dict(c.WORK_NAMES, {crate: "one__was"}):   # its folder is gone when the command ends, and the log stays
                self.assertEqual(why(), f"the crate doesn't build; see why with: tail {c.WORK / 'one__was/couplet-probe.log'}")

    def test_marks(self):
        def marks(text, crate=""):
            (self.root / "one").mkdir(exist_ok=True)
            version = c.Version("old", self.crate("one", crate + text))
            return version.marks(version.functions["f"])

        for attribute, crate, level in (("", "", 0), ("#[never_panics] ", "", 1), ("#[total] ", "", 2), ("", "#![total]\n", 2), ("#[partial] ", "#![total]\n", 0),
                                        ("", "#![never_panics]\n", 1), ("// #[total]\n", "", 0), ("#[inline] #[total] ", "", 2)):
            with self.subTest(attribute=attribute, crate=crate):
                self.assertEqual(marks(attribute + self.F, crate)[0], level)
        panics = lambda clause, head=self.F: head.replace("requires", f"panics_only_if {{ {clause} }} requires")
        # A clause that says when it panics can rest on anything in the crate, and Couplet doesn't ask AnTT about those.
        for text, crate in ((panics("x ≡ 3"), ""), (panics("x ≡ 3"), "#![total]\n"), (panics("small x"), ""), ("#[total] " + panics("x ≡ 3"), "")):
            self.assertEqual((marks(text, crate)[0], marks(text, crate)[2]), (0, c.files_of(self.root / "one") + [("Rattle.json", "d", [["alloc"], {}])]))
        self.assertEqual(self.compare(panics("x ≡ 3"), panics("x ≡ 3"), self.YES)["f"]["change"], "same")
        for new in (panics("x ≡ 4"), panics("x ≡ 3") + "// More.", self.F):
            self.assertEqual(self.compare(panics("x ≡ 3"), new, self.YES)["f"]["change"], "unknown")
        self.assertEqual(marks(self.F, "#![total(derives)]\n#![allow(dead_code)]\n"), (0, False, []))   # neither says anything about f
        a, b = (c.Version(word, self.crate(word, "pub mod up;\n", **{"src/up.rt": top + "pub mod f;\n", "src/up/f.rt": self.F})) for word, top in (("old", ""), ("new", "#![dialect(Rust)]\n")))
        self.assertNotEqual(a.marks(a.functions["up::f::f"]), b.marks(b.functions["up::f::f"]))   # the file above may set it for this one
        for old, new, change in ((self.F, "#[total] " + self.F, "stronger"), ("#[total] " + self.F, "#[never_panics] " + self.F, "weaker"),
                                 # A mark for the crate may stand behind its first item, but in a macro it's only text.
                                 ("#![total] " + self.F, self.F + " #![total]", "same"), ("#![total] " + self.F, self.F + "macro_rules! m { () => { #![total] }; }", "unknown"),
                                 (self.F, self.F + "macro_rules! m { () => { #![total] }; }", "unknown"),
                                 (self.F, "#[unconfined] " + self.F, "weaker"), (self.F, self.F.replace("requires", "panics_only_if { x ≡ 3 } requires"), "unknown")):
            with self.subTest(old=old, new=new):
                self.assertEqual(self.compare(old, new, self.YES)["f"]["change"], change)
        for old, new, why in (("", "#[never_panics] #[unconfined] ", "promises less: it may do any input and output now"), ("#[unconfined] ", "#[never_panics] ", "promises more: it never panics now"),
                              ("#[total] ", "#[unconfined] ", "promises less: it always returned before, and now it may panic or never return"),
                              ("#[unconfined] ", "", "promises more: it can't do just any input and output anymore")):
            with self.subTest(old=old, new=new):
                self.assertEqual(c.news_of(self.compare(old + self.F, new + self.F, self.YES)["f"]), why)
        # Rattle's table of what the functions of a module may do. Couplet doesn't read it, so a change there is never SAME.
        for text, change in ((self.F, "same"), ("pub fn f(x: u8) -> u8 { x }", "bare")):
            self.crate("one", text, **{"specs/Allows.antt": 'allowances = [("", no_more)]'})
            entry = self.compare(text, text, self.YES, **{"specs/Allows.antt": 'allowances = [("", unrestricted)]'})["f"]
            self.assertEqual(entry["change"], "unknown")
            self.assertIn("specs/Allows.antt", entry["why"])
            self.assertEqual(self.compare(text, text + "const N: u8 = 1;", self.YES, **{"specs/Allows.antt": 'allowances = [("", no_more)]'})["f"]["change"], change)
        for place in ("one", "two"):
            (self.root / place / "specs/Allows.antt").unlink()
        bare = "pub fn f(x: u8) -> u8 { x }"
        self.assertEqual(self.compare(bare, "const N: u8 = 1;" + bare)["f"], {"function": "f", "marks": "same", "change": "bare"})
        self.assertEqual(self.compare(bare, bare)["f"], {"function": "f", "change": "bare"})
        self.assertEqual(self.compare("#[total] " + bare, bare)["f"]["change"], "weaker")

    def test_both_versions_in_one_copy(self):
        own = {"proofs/Lib.antt": "pub mod X\nfrom Rattle.d.crate.needs use f-returns-goal\nfrom Rattle.db.x use Rattle.d"}
        old, new = (c.Version(word, self.crate(folder, "#![targets(\"x86_64-linux\")]\n" + self.F, **own)) for word, folder in (("old", "one"), ("new", "two")))
        copy, called = c.pair_copy(old, new)
        self.assertEqual(json.loads((copy / "Rattle.json").read_text())["crates"], {
            "couplet_both": {"path": ".", "deps": ["d", "couplet_old_d", "alloc"]},
            "d": {"path": "needs/d", "deps": ["alloc"]}, "couplet_old_d": {"path": "needs/couplet_old_d", "deps": ["alloc"]}})
        self.assertIn("from Rattle.couplet_old_d.crate.needs use f-returns-goal\nfrom Rattle.db.x use Rattle.d", (copy / "needs/couplet_old_d/proofs/Lib.antt").read_text())
        self.assertIn("from Rattle.d.crate.needs", (copy / "needs/d/proofs/Lib.antt").read_text())
        self.assertEqual((copy / "src/lib.rt").read_text(), '#![targets("x86_64-linux")]\n')

    def test_the_version_in_git(self):
        project = self.crate("project", "mod empty;", **{"a/Rattle.json": '{"crates": {"a": {"path": "."}}}', "a/src/lib.rt": self.F, "a/src/some file.rt": "", "other/b.rt": "pub fn b() { }"})
        git = lambda *words: subprocess.run(["git", "-c", "user.name=x", "-c", "user.email=x@example.com", *words], cwd=project, check=True, capture_output=True)
        git("init", "-q")
        (project / "a/src/link.rt").symlink_to("../../other/b.rt")
        (project / "elsewhere").symlink_to("/etc/hostname")
        (project / ".gitattributes").write_text("lib.rt export-ignore\n")   # `git archive` would leave it out
        git("add", ".")
        git("commit", "-qm", "one")
        self.crate("project/a", self.F.replace("≡", "≤"))
        self.crate("project/b", self.F)
        with c.version_at(project / "a", "HEAD") as was:
            self.assertEqual((was / "src/lib.rt").read_text(), self.F)
            self.assertEqual((was / "src/link.rt").read_text(), "pub fn b() { }")
            self.assertFalse((was / "src/link.rt").is_symlink())
            self.assertTrue((was / "src/some file.rt").exists())
            self.assertFalse((was / "../elsewhere").exists())
            self.assertEqual(c.work_name(was), c.work_name(project / "a") + "__was")
        self.assertFalse(was.exists())
        with c.version_at(project / "b", "HEAD") as was:
            self.assertIsNone(was)
        for k, (link, to) in enumerate((("out", "/etc/hostname"), ("lost", "nowhere"), ("round", "round"), ("folder", "../../other"), ("up", "../../../other"))):
            with self.subTest(link=link):   # then nobody can tell what the old version was
                (project / "a/src" / link).symlink_to(to)
                git("add", ".")
                git("commit", "-qm", link)
                with self.assertRaisesRegex(c.CoupletError, f"can't take src/{link} from HEAD|can't take a/src/{link} from HEAD"), c.version_at(project / "a", "HEAD"):
                    pass
                (project / "a/src" / link).unlink()
        (project / "a/src/two\nlines").write_text("")
        git("add", ".")
        git("commit", "-qm", "two lines")
        for ref, said in (("nosuch", "git doesn't know nosuch"), ("--output=x", "isn't a commit or a branch"), ("HEAD", "has a line break in its name")):
            with self.subTest(ref=ref), self.assertRaisesRegex(c.CoupletError, said), c.version_at(project / "a", ref):
                pass
        # Without a Rattle.json the crate goes by its folder's name, and its proofs use that.
        plain = self.root / "plain"
        (plain / "src").mkdir(parents=True)
        (plain / "src/lib.rt").write_text(self.F)
        project = plain
        git("init", "-q")
        git("add", ".")
        git("commit", "-qm", "one")
        with c.version_at(plain, "HEAD") as was:
            self.assertEqual((c.crate_target(was), c.files_of(was)), ("plain", c.files_of(plain)))

    def test_a_crate_below_in_a_checkout(self):
        build = 'load("//bazel:rules.bzl", "rattle_library")\nrattle_library(name = "%s", deps = [%s])\n'
        def write(path, text):
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        for path, text in {"bazel/rules.bzl": "", "work/x": "", "play/a/BUILD.bazel": build % ("a", '"//play/b", "//library/alloc"'), "play/a/src/lib.rt": self.F,
                           "play/b/BUILD.bazel": build % ("b", '"//play/c"'), "play/b/src/lib.rt": "pub struct B { x: u8 }\n",
                           "play/c/BUILD.bazel": build % ("c", ""), "play/c/src/lib.rt": "", "play/c/specs/Lib.antt": "same r x = r ≡ x\n"}.items():
            write(path, text)
        git = lambda *words: subprocess.run(["git", "-c", "user.name=x", "-c", "user.email=x@example.com", *words], cwd=self.root, check=True, capture_output=True)
        git("init", "-q")
        git("add", "bazel", "play")
        git("commit", "-qm", "one")
        a = self.root / "play/a"
        with patch.object(c, "ROOT", self.root), c.version_at(a, "HEAD") as was:
            self.assertEqual([label for label, _ in c.crates_below(was)], ["//play/b", "//play/c"])
            self.assertIsNone(c.changed_below(was, a, "HEAD"))
            write("play/b/proofs/Lib.antt", "a = 1\n")   # nothing that a contract could rest on
            self.assertIsNone(c.changed_below(was, a, "HEAD"))
            write("play/c/specs/Lib.antt", "same r x = ⊤\n")   # two crates down, and `f` itself is the same
            with self.assertRaisesRegex(c.CoupletError, "//play/c, which this crate needs, changed too"):
                c.compare_crates(was, a, "HEAD")
            self.assertIsNone(c.changed_below(was, a))   # without --since, both versions stand on the crates that are there
            write("play/d/BUILD.bazel", build % ("d", ""))
            write("play/d/src/lib.rt", self.F)
            with c.version_at(self.root / "play/d", "HEAD") as none:
                self.assertIsNone(none)
            quiet = '"//play/c"], tags = ["manual"], const_eval = True, visibility = ["//visibility:public"'
            for needs in ("NEEDS", '"//play/c"], logic = ":logic"', '"//play/c"], logic = "//play/logic"', '"//play/c"], logic = LOGIC + ["x"'):
                write("play/b/BUILD.bazel", build % ("b", needs))
                with self.subTest(needs=needs), self.assertRaisesRegex(c.CoupletError, "can't tell what //play/b is made of"):
                    list(c.crates_below(a))
            write("play/b/BUILD.bazel", build % ("b", quiet))
            self.assertEqual(len(list(c.crates_below(a))), 2)

    def test_an_input_that_couplet_cant_read_back(self):
        pair, seen = c.Pair.__new__(c.Pair), []
        pair.g, = c.read_functions("pub fn g(x: Vec<bool>) -> usize ensures { true } { 0 }")
        pair.new, pair.said = SimpleNamespace(use=lambda: seen.append(1)), ("", "")
        for kind in ("asks", "promises"):
            rows = pair.examples(kind, [({"x": None}, 0), ({"x": ["true"]}, 0)], True)
            self.assertIn(["true"], [at["x"] for at, _ in rows])
            self.assertNotIn(None, [at["x"] for at, _ in rows])

    def test_the_words_of_the_report(self):
        example = {"inputs": {"x": 3, "p": {"lo": 1}}, "result": ["Some", 4]}
        for entry, said in (
                ({"change": "weaker", "promises": "less", "promises_example": example}, "promises less: at x = 3, p = {lo: 1} it may now return Some(4), and before it couldn't"),
                ({"change": "weaker", "asks": "more", "asks_example": example}, "asks for more: x = 3, p = {lo: 1} was allowed, and now it isn't"),
                ({"change": "stronger", "asks": "less", "asks_example": {"inputs": {"x": 9}}}, "asks for less: x = 9 is allowed now, and before it wasn't"),
                ({"change": "weaker", "promises": "less", "changes": ["x"], "promises_example": {"inputs": {"x": 3}, "result": {"x": 4, "result": "false"}}},
                 "promises less: at x = 3 it may now leave 4 in x and return false, and before it couldn't"),
                ({"change": "weaker", "promises": "less", "promises_example": {"inputs": {}, "result": 4}}, "promises less: at any call it may now return 4, and before it couldn't"),
                ({"change": "safe", "asks": "same", "promises": "no less"}, "asks for no more than before, and promises no less"),
                ({"change": "gone"}, "its callers have nothing to call")):
            with self.subTest(said=said):
                self.assertEqual(c.news_of(entry), said)


class SignedAndText(unittest.TestCase):
    """Signed numbers, u128, chars and text. A clause sees -5 as `negsuc 4`, 'a' as 97 and "ab" as 97 ∷ 98 ∷ []."""

    def read(self, signature):
        f, = c.read_functions(f"pub struct P {{ x: i32, c: char }} pub fn {signature} ensures {{ true }} {{ }}")
        return f

    def test_types_that_couplet_reads(self):
        for ty in ("i8", "i16", "i32", "i64", "i128", "isize", "u128", "char", "&str", "String", "Option<i32>", "&[i16]", "Vec<i64>", "(char, &str)", "P", "[char; 2]"):
            with self.subTest(ty=ty):
                f = self.read(f"f(x: {ty}) -> {ty}")
                self.assertEqual((f.skip, f.params, f.ret), (None, [("x", ty)], ty))
        self.assertEqual(self.read("f(x: & str) -> std::string::String").ret, "String")
        f, = c.read_functions("struct String { a: u8 } pub fn f(x: String) -> u8 ensures { true } { 0 }")
        self.assertIsNotNone(f.skip)
        c.read_functions("struct Ai8 { a: u8, b: u8 } pub fn f(x: Ai8) -> Ai8 ensures { true } { x }")
        self.assertIsNone(c.Ty("Ai8").bound)   # "<i8" is Couplet's word for a part of a number, and this is only a name

    def test_a_signed_number_has_two_cases(self):
        ty = c.Ty("i8")
        for value, number, text in ((["pos", 5], 5, "pos (5)"), (["negsuc", 0], -1, "negsuc (0)"), (["negsuc", 127], -128, "negsuc (127)")):
            with self.subTest(number=number):
                self.assertEqual((ty.literal(value), ty.rust_literal(value), c.shown("i8", value)), (text, str(number), number))
                self.assertEqual((c.typed_value(str(number), "i8"), c.read_value(f"{value[0]} {value[1]}", "i8")), (value, value))
                self.assertTrue(c.fits("i8", value))
        self.assertFalse(c.fits("i8", ["pos", 128]) or c.fits("i8", ["negsuc", 128]))
        self.assertEqual(sorted(c.shown("i8", v) for v in ty.samples()), [-128, -1, 0, 1, 127])
        self.assertEqual(ty.real_ranges(["negsuc", 127]), ["127 < 128"])
        self.assertEqual(ty.ranges("x"), ["elim x [ pos v0-0 ↦ (v0-0 < 128) | negsuc v0-0 ↦ (v0-0 < 128) ]"])
        self.assertEqual(c.typed_value("-0", "i8"), ["pos", 0])
        self.assertIsNone(c.typed_value("- 5", "i8"))
        self.assertFalse(c.is_value("i8", -5))   # a saved attempt takes no signed values yet

    def test_an_isize_has_32_or_64_bits(self):
        self.assertEqual(c.Ty("isize").real_ranges(["pos", 5]), [f"5 < {2 ** 31}"])
        self.assertEqual(c.Ty("isize").real_ranges(["pos", 5], 64), [f"5 < {2 ** 63}"])
        self.assertIn("2 * v0-0 < 2 ^ usize_bits", c.Ty("isize").ranges("x", "2 ^ usize_bits")[0])
        self.assertEqual(max(c.shown("isize", v) for v in c.Ty("isize").samples()), 2 ** 31 - 1)
        f = self.read("f(x: isize) -> u8")
        self.assertNotIn({"x": ["negsuc", 2 ** 63 - 1]}, c.sample_inputs(f))
        f.usize_bits = 64
        self.assertIn({"x": ["negsuc", 2 ** 63 - 1]}, c.sample_inputs(f))

    def test_a_number_in_requires_can_stand_for_a_negative_one(self):
        f = self.read("f(x: i32) -> i32")
        found = [at["x"] for at in c.allowed_inputs(f, "Path ℤ in_x (negsuc 70)", [])]
        self.assertIn(["negsuc", 70], found)
        self.assertIn(["pos", 70], found)
        long = 2 ** 127 + 12345   # a u128 has up to 39 digits
        f = self.read("f(x: u128) -> u128")
        f.clauses_text = f"ensures {{ x ≡ {long} → result ≡ 0 }}"
        self.assertIn({"x": long}, c.allowed_inputs(f, "Unit", [], small=()))

    def test_the_size_of_signed_numbers_and_text(self):
        # An enum with two cases in AnTT, but one number to Rust. So a list of i32 is as long as one of u32.
        self.assertEqual([c.bytes_of(ty) for ty in ("i32", "i128", "u128", "char", "isize")], [(4, 4), (16, 16), (16, 16), (4, 4), (4, 8)])
        text = lambda f: c.every_lemmas(f, c.contract_cases(f, {}), "a")["every"]
        self.assertIn(" → 8 * length in_x < 2 ^ usize_bits → ", text(self.read("f(x: Vec<i32>) -> u8")))
        self.assertIn(" → 2 * length in_x.now < 2 ^ usize_bits → ", text(self.read("f(x: &str) -> u8")))

    def test_not_every_number_is_a_char(self):
        self.assertEqual([c.fits("char", n) for n in (0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000)], [True, False, False, True, True, False])
        self.assertEqual(c.Ty("char").real_ranges(0xD800), ["57343 < 55296", "55296 < 1114112"])   # AnTT refuses that
        f = self.read("f(x: u8) -> char")
        kinds = c.every_lemmas(f, c.contract_cases(f, {}), "a")
        for kind in ("every", "every-direct"):
            self.assertIn("(res_r < 55296) ⊎ ((57343 < res_r) × (res_r < 1114112))", kinds[kind])
        self.assertIn("⊎", c.some_lemma(f, {"x": 1}, "a"))

    def test_strengthen_only_tries_a_real_char(self):
        f = self.read("f(x: u32) -> char")
        tried = [c.proposal_lemmas("f", f, "x ≤ result", {"inputs": {"x": x}, "r": 1, "s": 0}, "Unit", "Lift")[1] for x in (55300, 97)]
        # A list that's too long to write down isn't written down here either.
        g, = c.read_functions("pub fn g(x: &[u8]) -> u8 ensures { ⊤ } { 0 }")
        for x, inside, tactic in (([0], True, "grind"), (c.Long(0, 1001), False, "grind (length-replicate)")):
            trial, values = c.proposal_lemmas("g", g, "result ≡ 0", {"inputs": {"x": x}, "r": 1, "s": 0}, "Unit", "?")
            live = trial.texts["live", "g", 0]
            self.assertEqual(("unfolding replicate" in live, live.endswith(f" = ({tactic}, {tactic})"), "length-replicate" in trial.text.split("abbrev")[0]), (inside, True, not inside))
        self.assertEqual(tried, [[1, 0], [1, 0, 97]])

    def test_not_every_list_of_bytes_is_a_text(self):
        # A result that passes has to be a real text, so its bytes stay below 128. That nothing passes has to hold for every text.
        for ty, name in (("String", "res_r"), ("&'static str", "res_r.now")):
            f = self.read(f"f(x: u8) -> {ty}")
            every = c.every_lemmas(f, c.contract_cases(f, {}), "a")["every"]
            self.assertIn(f"EachItem {{0, 0}} (ℕ) (λ item. (item < 128)) {name}", every)
            nothing = c.impossible_lemma(f, {"x": 1}, "Unit", "a", grind=True)
            self.assertIn(f"ItemsEnded {{0}} (ℕ) (λ item. (item < 256)) {name}", nothing)
            self.assertIn(f"ItemsEnded {{0}} (ℕ) (λ item. (item < 128)) {name}", c.spelled_lemma(f, {"x": 1}, "record { lower = refl }", "a"))
            self.assertEqual((c.fits(f.ret, [97]), c.fits(f.ret, [200])), (True, False))
        f = self.read("f(t: &str) -> usize")   # an input can be any text
        self.assertIn("(λ item. (item < 256)) in_t.now", c.every_lemmas(f, c.contract_cases(f, {}), "a")["every"])

    def test_how_chars_and_text_are_written(self):
        for ty, value, text, rust in (("char", 97, "'a'", "'a'"), ("char", 39, r"'\''", r"'\''"), ("char", 0, r"'\u{0}'", r"'\u{0}'"), ("&str", [97, 34], r'"a\""', r'"a\""'),
                                      ("String", [97, 98], '"ab"', 'std::string::String::from("ab")'), ("String", [], '""', 'std::string::String::from("")')):
            with self.subTest(text=text):
                self.assertEqual((c.shown(ty, value), c.Ty(ty).rust_literal(value), c.typed_value(text, ty)), (text, rust, value))
        for ty, text in (("&str", "ab"), ("char", "'ab'"), ("&str", '"a"b"'), ("&str", r'"\q"'), ("char", "'''"), ("&str", '"')):
            with self.subTest(text=text):
                self.assertIsNone(c.typed_value(text, ty))
        self.assertEqual(c.typed_value(r'"\x41\n\u{42}"', "&str"), [65, 10, 66])
        self.assertFalse(c.fits("char", c.typed_value(r"'\u{110000}'", "char")))
        # A comma, a bracket or a colon inside quotes is only text.
        for ty, value in (("Vec<String>", [[40], [41]]), ("Vec<String>", [[34, 44, 32, 34], [93]]), ("Option<&str>", ["Some", [97, 44, 98]]),
                          ("(char, String)", {"0": 39, "1": [92, 34]}), ("Vec<char>", [34, 44, 34])):
            with self.subTest(ty=ty, value=value):
                self.assertEqual(c.typed_value(c.show_value(c.shown(ty, value)), ty), value)
        for ty, text in (("Vec<u8>", "[1,,2]"), ("Vec<u8>", "[,]"), ("Vec<u8>", "[,1]"), ("Option<u8>", "Some(,3)"), ("(u8, u8)", "(1,,2)")):   # one is missing
            with self.subTest(ty=ty, text=text):
                self.assertIsNone(c.typed_value(text, ty))
        for ty, text in (("Vec<u8>", "[(]"), ("Vec<u8>", "[1)]"), ("Vec<u8>", "[1, (2]"), ("Vec<u8>", "[1), 2, (3]"), ("Option<u8>", "Some(()"),
                         ("Option<u8>", "None(()"), ("(u8, u8)", "((1, 2)"), ("()", "(()")):   # a bracket too many
            with self.subTest(ty=ty, text=text):
                self.assertIsNone(c.typed_value(text, ty))
        self.assertEqual(c.typed_value("[1, 2,]", "Vec<u8>"), [1, 2])
        self.assertEqual(c.show_value(["Some", '"ab"']), 'Some("ab")')
        self.assertEqual(c.show_value(["'a'", "'b'"]), "['a', 'b']")   # a list of chars, not a case called 'a'
        self.assertEqual(json.loads(c.as_json({"r": ["'a'", "'b'"]})), {"r": ["'a'", "'b'"]})

    def test_the_report_has_plain_numbers(self):
        f = self.read("f(x: &mut i32, p: P) -> Option<char>")
        entry = {"verdict": "loose", "counterexample": {"inputs": {"x": ["negsuc", 4], "p": {"x": ["pos", 1], "c": 98}},
                                                        "r": {"0": ["pos", 0], "1": ["Some", 97]}, "s": {"0": ["negsuc", 0], "1": ["None"]}}}
        c.for_report(f, entry)
        self.assertEqual(entry["counterexample"], {"inputs": {"x": -5, "p": {"x": 1, "c": "'b'"}}, "r": {"x": 0, "result": ["Some", "'a'"]},
                                                   "s": {"x": -1, "result": ["None"]}})
        self.assertEqual(c.detail_of(entry), "x=-5 p={x: 1, c: 'b'} → after the call both x=0 result=Some('a') and x=-1 result=None pass")
        entry = {"verdict": "loose", "counterexample": {"inputs": {"x": ["negsuc", 4]}, "r": 97, "s": 98}}   # and without a `&mut`
        c.for_report(self.read("f(x: i32) -> char"), entry)
        self.assertEqual(entry["counterexample"], {"inputs": {"x": -5}, "r": "'a'", "s": "'b'"})

    def test_what_couplet_writes_into_the_crate(self):
        self.assertEqual(c.type_check_line("i32"), "fn couplet_is_i32() -> i32 { 0i32 }")
        self.assertEqual(c.type_check_line("&str"), 'fn couplet_is_str() -> &\'static str { "" }')
        # The leading `::` leads past a module of the crate that is called `std` or `core`, too.
        self.assertEqual(c.type_check_line("String"), "fn couplet_is_String(v: String) -> ::std::string::String { v }")
        both = "::core::result::Result<&'a str, &'a str>"   # Rust doesn't take two `&` without a name here
        self.assertEqual(c.type_check_line("Result<&str, &str>", 3), f"fn couplet_is_Result__str___str__3<'a>(v: {both.removeprefix('::core::result::')}) -> {both} {{ v }}")
        self.assertIn("use pos, negsuc", c.Lemmas("crate", [self.read("f(x: Option<i8>) -> u8")]).text)
        self.assertNotIn("negsuc", c.Lemmas("crate", [self.read("f(x: Option<u8>) -> u8")]).text)
        self.read("f(x: &mut [i16])")
        self.assertEqual(c.leave_behind("x", "[i16]", [["pos", 1], ["pos", 2]], [["pos", 1], ["negsuc", 2]]), "x[1] = -3;")


class NoRoom(unittest.TestCase):
    """`[u8; 0]` and `()` take no room, so a list of them can be as long as a usize counts, and a computer holds it."""

    def read(self, signature):
        f, = c.read_functions(f"pub enum Dir {{ Up, Down }} pub enum One {{ Only }} pub fn {signature} ensures {{ true }} {{ loop {{}} }}")
        self.assertIsNone(f.skip)
        return f

    def test_what_a_lemma_assumes_is_true_of_some_length(self):
        # AnTT proves anything from a statement that is never true. For `[u8; 0]` it once said that no number is large enough.
        for ty in ("[u8; 0]", "[[u16; 0]; 5]", "[Vec<u8>; 0]", "()", "(u8, ())", "Dir", "One", "Option<()>", "[Dir; 3]", "Option<[u64; 30]>", "usize", "Vec<u8>"):
            for bits in (32, 64):
                with self.subTest(item=ty, bits=bits):
                    f = self.read(f"f(v: Vec<{ty}>) -> Vec<{ty}>")
                    f.usize_bits = bits
                    text = c.every_lemmas(f, c.contract_cases(f, {}), "a")["every"].split("\n")[0].replace("2 ^ usize_bits", "TOP").replace(str(2 ** 64), "TOP")
                    said = re.findall(r"(\d+) \* most-0 < TOP → TOP ≤ (\d+) \* most-0 \+ (\d+) → ", text)
                    self.assertEqual(len(said), "(most-0 : ℕ)" in text)
                    self.assertTrue(said or re.search(r"(?<! 0 \* )length \S+ < TOP", text))
                    for least, most, more in said:
                        for top in {2 ** bits, 2 ** 64}:
                            self.assertLessEqual(top, int(most) * ((top - 1) // int(least)) + int(more))

    def test_the_longest_list_may_be_a_real_one(self):
        for signature, grows in (("f(v: Vec<u8>) -> Vec<u8>", True), ("f(v: &mut Vec<u8>)", True), ("f(v: Vec<Dir>) -> Option<Vec<Dir>>", True), ("f(v: Vec<u8>) -> u8", False),
                                 ("f(v: Vec<[u8; 0]>) -> Vec<[u8; 0]>", False), ("f(v: Vec<()>) -> Vec<u8>", False), ("f(v: &mut Vec<One>)", False)):
            with self.subTest(signature=signature):
                self.assertEqual(c.may_grow(self.read(signature)), grows)
        self.assertEqual([c.bytes_of(ty)[0] for ty in ("[u8; 0]", "()", "One", "Dir", "Option<()>", "[Dir; 3]")], [0, 0, 0, 1, 1, 3])

    def test_a_mark_is_no_proof_there(self):
        # Nothing fits behind the longest list of those. A body can still push to it: it runs out of memory, and Rattle takes that for `#[total]`.
        for signature, found in (("f(v: Vec<()>) -> u8", "Vec<()>"), ("f(v: u8) -> Option<Vec<One>>", "Vec<One>"), ("f(v: &[[u8; 0]]) -> u8", "&[[u8; 0]]"), ("f(v: Vec<Dir>) -> Vec<u8>", None),
                                 ("f(v: [(); 3]) -> u8", None)):
            with self.subTest(signature=signature):
                self.assertEqual(c.roomless(self.read(signature)), found)
        more = "#[total] pub fn {0}(v: Vec<{1}>) -> Vec<{1}> ensures {{ result ≡ v ++ v }} {{ loop {{}} }}\n"
        entries, _ = Hidden.checked(self, more.format("empty", "()") + more.format("full", "u8"), "vacuous", "impossible", "some", "every", "direct")
        self.assertEqual((entries["full"]["verdict"], entries["empty"]["verdict"], entries["empty"]["reason"]), ("tight", "unknown", "no_answer"))
        self.assertIn("Rattle's proof of #[total] doesn't count here: the items of a Vec<()> take no room, so it can be as long as Rust allows", entries["empty"]["why"])

    def test_an_empty_array_has_one_value(self):
        # Two equal results are no pair. Couplet once took them for one, and stopped with a Python error.
        self.assertEqual([c.Ty(ty).samples() for ty in ("[u8; 0]", "[[u8; 0]; 2]")], [[[]], [[[], []]]])
        for ret, pairs in (("(bool, [u8; 0])", True), ("Option<[[u8; 0]; 3]>", True), ("[u8; 0]", False), ("([u8; 0], ())", False)):
            with self.subTest(ret=ret):
                found = c.plain_pairs(self.read(f"f(x: u8) -> {ret}"), "Unit", [])
                self.assertEqual(bool(found), pairs)
                self.assertTrue(all(c.Ty(ret).differ(cex["r"], cex["s"]) for cex in found))


class LedgerText(unittest.TestCase):
    """A ledger is a file someone may hand you. Its text can't add a row to the table, or move the cursor over one."""
    FAKE = "fine\n  c::g  ONE-LINER       proved by omega\x1b[1A\x7f\x9b2K\u202e\u2028"
    HASH = "full2-0123456789abcdef"

    def printed(self, call, *args):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            call(*args)
        text = out.getvalue()
        for line in text.splitlines():
            self.assertTrue(line.isprintable(), ascii(line))
        return text

    def report(self, item, checks=None):
        pair = {"inputs": {"x": 0}, "r": 0, "s": 1}
        report = {"crate": "c", "functions": [{"function": "f", "verdict": "loose", "hash": self.HASH, "counterexample": pair}]}
        if checks:
            report["_keep_checks"] = {"c:f": checks}
        c.apply_ledger(report, {"c:f": dict({"hash": self.HASH, "reason": self.FAKE}, **item)})
        return report

    def test_ledger_text_stays_on_its_own_row(self):
        for item, checks in (({}, None), ({"hash": "full2-0000000000000000"}, None),
                             ({"keep": self.FAKE}, {"ok": True, "keep": self.FAKE}),
                             ({"keep": self.FAKE}, {"ok": False, "why": self.FAKE})):
            with self.subTest(item=item, checks=checks):
                text = self.printed(c.show, [self.report(item, checks)], {"plain": False, "colors": {}})
                row, = [line for line in text.splitlines() if "ONE-LINER" in line]
                self.assertTrue(row.startswith("  c::f  "), row)
                self.assertIn(r"fine\n  c::g", row)
                self.assertIn(r"\x1b[1A\x7f\x9b2K\u202e\u2028", row)

    def test_a_crate_cannot_add_a_row_with_a_name(self):
        row = {"function": "f", "verdict": "tight", "strategy": "omega"}
        for report, lines in (({"crate": "a/b", "functions": [], "error": f"src/{self.FAKE} uses #[path]"}, 2),
                              ({"crate": self.FAKE, "functions": [], "skipped": "not started"}, 2),
                              ({"crate": self.FAKE, "functions": []}, 2),
                              ({"crate": self.FAKE, "functions": [row], "unread_public": 1}, 6)):
            with self.subTest(report=report):
                text = self.printed(c.show, [report], {"plain": False, "colors": {}})
                self.assertEqual(len(text.splitlines()), lines, text)

    def test_json_holds_the_same_text_without_raw_codes(self):
        report = self.report({})
        text = self.printed(c.print_json, [report], 0)
        self.assertEqual(json.loads(text)["crates"][0]["functions"][0]["why"], self.FAKE)

    def test_accept_prints_one_line_and_saves_the_reason_as_it_is(self):
        with tempfile.TemporaryDirectory() as folder:
            last, ledger = Path(folder) / "last_run.json", Path(folder) / "ledger.json"
            last.write_text(json.dumps([{"crate": "c", "functions": [
                {"function": "f", "verdict": "loose", "hash": self.HASH, "contract": "x"}]}]))
            with patch.object(c, "LAST_RUN", last), patch.object(c, "LEDGER", ledger):
                text = self.printed(c.accept, "f", self.FAKE)
            self.assertEqual(len(text.splitlines()), 1)
            self.assertEqual(json.loads(ledger.read_text())["c:f"]["reason"], self.FAKE)


class WorkFolder(unittest.TestCase):
    """Two runs in one folder could build each other's file, and one would trust the other's answer."""

    def test_a_second_run_stops_while_the_first_one_has_the_folder(self):
        source = "pub fn id(x: u8) -> u8 ensures { result ≡ x } { x }\n"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            crates = [root / "a/b_c", root / "a_b/c", root / "other"]   # the first two get the same folder in work/
            for crate in crates:
                (crate / "src").mkdir(parents=True)
                (crate / "BUILD.bazel").write_text(build_file("rattle_library", "demo"))
                (crate / "src/lib.rt").write_text(source)
            answers = []

            def second_run(copy, target, timeout):
                (copy / "ours").write_text("")
                with patch.object(c, "build", lambda *_: (False, "crash", 0)):
                    for crate in crates:
                        try:
                            answers.append(c.check_crate(crate, log=lambda _: None)["functions"][0]["reason"])
                        except c.CoupletError as error:
                            answers.append(str(error))
                self.assertTrue((copy / "ours").exists(), "the second run made the folder again")
                raise KeyboardInterrupt   # and stop the first run halfway

            with patch.object(c, "ROOT", root), patch.object(c, "WORK", root / "work"):
                with patch.object(c, "build", second_run), self.assertRaises(KeyboardInterrupt):
                    c.check_crate(crates[0], log=lambda _: None)
                for message in answers[:2]:
                    self.assertRegex(message, "^couplet: another run [^\\n]*work/a_b_c[^\\n]*$")
                self.assertEqual(answers[2], "build")
                # The first run is over, so its folder is free again.
                with patch.object(c, "build", lambda *_: (False, "crash", 0)):
                    self.assertEqual(c.check_crate(crates[1], log=lambda _: None)["functions"][0]["reason"], "build")


class ShortNames(unittest.TestCase):
    """`[u8; KEY_LEN]` and `type Key = [u8; KEY_LEN];`. Couplet writes such a name out before it reads a type."""

    FILES = {"lib.rt": "pub mod deep; use deep::Key as K; use deep::*;\n"
                       "pub const LEN: usize = 32; const TWICE: usize = 2 * LEN; const SMALL: u8 = 4; const ROUND: usize = ROUND; const OPEN: usize = count();\n"
                       "const TWO: usize = 1; const TWO: usize = 2; const HALF: usize = PAIR + PAIR; const PAIR: usize = HALF + HALF; const BLOCK: usize = { let _ = 0; 4 };\n"
                       "type Row = [u8; LEN]; type Rows = [Row; 2]; type Pair<T> = (T, T); type Loop = Loop; type Word = u16; type Maybe = Option<Row>;\n"
                       "pub struct Box1 { pub row: Row, size: Word } pub enum Shape { Dot, Row(Row), Both { a: Word, b: deep::Key } } mod in_line { pub const DEEP: usize = 9; }\n",
             "deep.rt": "pub const DEEP: usize = 3; pub const UP: usize = super::LEN + 1; pub type Key = [u8; DEEP]; pub type Far = crate::Word;"}

    def read(self, ty):
        with tempfile.TemporaryDirectory() as folder:
            (src := Path(folder) / "src").mkdir()
            for name, text in self.FILES.items():
                (src / name).parent.mkdir(exist_ok=True)
                (src / name).write_text(text)
            (src / "lib.rt").write_text(self.FILES["lib.rt"] + f"pub fn f(x: {ty}) -> u8 ensures {{ ⊤ }} {{ 0 }}")
            f, = c.read_crate(Path(folder), src / "lib.rt")
        return f

    def test_a_length_with_a_name(self):
        for said, n in (("LEN", 32), ("{ LEN }", 32), ("LEN + 1", 33), ("(LEN + 1) * 2", 66), ("1 << 3", 8), ("0x10", 16), ("1_0", 10), ("8usize", 8), ("crate::LEN", 32),
                        ("self::LEN", 32), ("deep::DEEP", 3), ("deep::UP", 33), ("DEEP", 3), ("LEN / 5 % 4", 2), ("TWICE", 64), ("LEN - 32", 0)):
            with self.subTest(said=said):
                f = self.read(f"[u8; {said}]")
                self.assertEqual((f.skip, f.params), (None, [("x", f"[u8; {n}]")]))

    def test_a_length_that_couplet_cannot_follow(self):
        # Rust refuses the ones that come out below 0 or don't fit. The others could mean something else than Couplet thinks.
        for said in ("MISSING", "LEN - 33", "LEN / 0", "1 << 64", "HALF", "SMALL", "ROUND", "OPEN", "count()", "LEN as usize", "-LEN", "LEN +", "in_line::DEEP", "super::LEN", "1.5", "'a'", "LEN; LEN", "BLOCK", "_", "_1"):
            with self.subTest(said=said):
                self.assertIn("is unsupported", self.read(f"[u8; {said}]").skip)

    def test_a_type_with_a_name(self):
        row = "[u8; 32]"
        for said, ty in (("Row", row), ("Rows", f"[{row}; 2]"), ("Option<Row>", f"Option<{row}>"), ("Maybe", f"Option<{row}>"), ("&[Row]", f"&[{row}]"), ("Vec<Word>", "Vec<u16>"),
                         ("(Word, deep::Far)", "(u16, u16)"), ("K", "[u8; 3]"), ("deep::Key", "[u8; 3]"), ("Box1", "Box1"), ("Shape", "Shape")):
            with self.subTest(said=said):
                f = self.read(said)
                self.assertEqual((f.skip, f.params), (None, [("x", ty)]))
        self.assertEqual(self.read("&Row").params, [("x", row)])
        self.assertEqual((c.STRUCTS["Box1"], c.ENUMS["Shape"]), ([("row", row), ("size", "u16")], [("Dot", []), ("Row", [("field-0", row)]), ("Both", [("a", "u16"), ("b", "[u8; 3]")])]))
        for said in ("Pair<u8>", "Loop", "deep::Row", "Missing"):
            with self.subTest(said=said):
                self.assertIn("is unsupported", self.read(said).skip)

    def test_names_that_grow(self):
        names = "".join(f"type T{n} = (T{n + 1}, T{n + 1}, T{n + 1}); const N{n}: usize = N{n + 1} + N{n + 1} + N{n + 1};" for n in range(40)) + "type T40 = u8; const N40: usize = 0;"
        with patch.dict(self.FILES, {"lib.rt": "pub mod deep; " + names}):
            started = time.monotonic()
            self.assertIn("is unsupported", self.read("T0").skip)
            self.assertIn("is unsupported", self.read("[u8; N0]").skip)
            self.assertEqual(self.read("([u8; N25], T38)").params, [("x", "([u8; 0], ((u8, u8, u8), (u8, u8, u8), (u8, u8, u8)))")])
            self.assertLess(time.monotonic() - started, 5)

    def test_many_stars(self):
        """With twelve modules that all bring in each other's names, there are more ways from one to the next than anyone can try."""
        places, find = [f"m{n}" for n in range(12)], c.Names.find

        def counted(*args, **how):
            self.assertLess(next(calls), 5000)
            return find(*args, **how)

        for front in ("crate::", ""):   # without it, `m3` is a name that another star brings
            stars = "use super::*; " + "".join(f"use {front}{place}::*; " for place in places)
            files = {"lib.rt": "".join(f"pub mod {place}; " for place in places) + stars.replace("use super::*; ", ""), **{f"{place}.rt": stars for place in places}}
            files["m7.rt"] += "pub const SEVEN: usize = 7; pub type Row = [u8; SEVEN];"
            for said in ("Row", "Missing", "missing::Row", "[u8; NONE]", "m2::m3::m4::Missing"):
                calls = itertools.count()
                with self.subTest(front=front, said=said), patch.dict(self.FILES, files, clear=True), patch.object(c.Names, "find", counted):
                    f = self.read(said)
                    self.assertEqual(f.params, [("x", "[u8; 7]")]) if said == "Row" else self.assertIn("is unsupported", f.skip)
        # A module of this crate goes before what a star brings, and what isn't in it isn't anywhere.
        with patch.dict(self.FILES, {"lib.rt": "pub mod deep; mod up; use up::*; ", "up.rt": "pub mod deep; pub mod side; ", "up/deep.rt": "pub type Low = u8;", "up/side.rt": "pub type Side = u8;"}):
            self.assertEqual(self.read("deep::Key").params, [("x", "[u8; 3]")])
            self.assertIn("is unsupported", self.read("deep::Low").skip)
            self.assertEqual(self.read("side::Side").params, [("x", "u8")])

    def test_a_type_in_a_shut_module(self):
        """Nobody outside `deep` can name `inner`. So code in another file has to take the way that a `pub use` opens."""
        dot = "pub struct Dot { pub x: u8 } pub struct Own { pub x: u8 }"
        with patch.dict(self.FILES, {"lib.rt": "pub mod deep; ", "deep.rt": "mod inner; pub use inner::Dot as Point; use inner::Own; pub struct Line { pub x: u8 }", "deep/inner.rt": dot}):
            f = self.read("deep::Line")
            self.assertEqual((f.skip, c.WAYS), (None, {"Dot": "crate::deep::Point", "Line": "crate::deep::Line"}))
            body = "return Dot { x: 1 }; Own { x: 2 }; Line { x: 3 }"
            self.assertEqual(c.seen_from(Path("lib.rt"), body), "return crate::deep::Point { x: 1 }; crate::deep::inner::Own { x: 2 }; crate::deep::Line { x: 3 }")
            self.assertEqual(c.seen_from(Path("deep/inner.rt"), body), "return Dot { x: 1 }; Own { x: 2 }; crate::deep::Line { x: 3 }")

    def test_structs_without_fields(self):
        source = "#[derive(Clone, Copy)] pub struct Full; pub struct Empty {} pub struct Round(); pub fn f(x: Full, y: &Empty) -> Result<Round, Full> ensures { ⊤ } { loop {} }"
        f, = c.read_functions(source)
        self.assertEqual((f.skip, c.STRUCTS), (None, {"Full": [], "Empty": [], "Round": []}))
        self.assertEqual(c.Ty("Full").samples(), [{}])
        self.assertEqual((c.Ty("Full").literal({}), c.Ty("Full").rust_literal({}), c.shown("Full", {}), c.typed_value("Full", "Full")), ("record {}", "Full {}", "Full", {}))
        self.assertEqual((c.read_value("record {}", "Full"), c.read_value("Err record {}", f.ret)), ({}, ["Err", {}]))
        self.assertEqual(c.changes("Full", {}), [])
        self.assertIn(": (v : Full) → v ≡ record {}\n", c.fields_lemma("Full"))
        self.assertEqual(c.sample_inputs(f), [{"x": {}, "y": {}}])
        self.assertIn("Err(Full {})", c.witness_body(f, {"inputs": {"x": {}, "y": {}}, "r": ["Err", {}], "s": ["Ok", {}]}, "r"))

    def test_a_list_of_things_in_words(self):
        # The first item of a list like that isn't the name of an enum's case.
        source = "pub struct Full; pub enum Side { Full, Half(Full) } pub fn f(x: [Full; 2], y: Side, z: Side, t: [[u8; 128]; 2]) -> u8 ensures { ⊤ } { loop {} }"
        f, = c.read_functions(source)
        self.assertIsNone(f.skip)
        for ty, value, text, data in (("[Full; 2]", [{}, {}], "[Full, Full]", ["Full", "Full"]), ("[Full; 1]", [{}], "[Full]", ["Full"]),
                                      ("Side", ["Full"], "Full", {"Full": []}), ("Side", ["Half", {}], "Half(Full)", {"Half": ["Full"]}),
                                      ("Vec<Side>", [["Half", {}], ["Full"]], "[Half(Full), Full]", [{"Half": ["Full"]}, {"Full": []}]),
                                      ("[Vec<u8>; 2]", [c.Long(0, 2 ** 40)] * 2, "[[0; 1099511627776], [0; 1099511627776]]", ["[0; 1099511627776]"] * 2)):
            with self.subTest(ty=ty, value=text):
                value = c.shown(ty, value)
                self.assertEqual((c.show_value(value), json.loads(c.as_json({"r": value}))), (text, {"r": data}))


class Hidden(unittest.TestCase):
    """Types that keep their insides to themselves: a contract sees what the model shows, and nobody can write such a value down."""

    CLOCK = "#[derive(Clone, Copy)] pub struct Clock { minutes: u16 } impl std::marker::Model for Clock { ghost Value = { ℕ }; ghost Clock = { λ minutes. minutes / 60 }; }\n"
    GAUGE = "#[derive(Clone, Copy)] pub struct Gauge { level: u8, ghost low: { level < 101 }, } pub struct Two { pub ghost both: { (a ≤ b) × (b < 9) }, a: u8, pub b: u8 }\n"

    def read(self, signature, before=None):
        f, = c.read_functions((self.CLOCK + self.GAUGE if before is None else before) + f"pub fn {signature} ensures {{ ⊤ }} {{ loop {{}} }}")
        return f

    def checked(self, source, *no, **how):
        """What a check says about each function of this crate when AnTT refuses every lemma that begins like one of `no`, and takes the others. And the
        lemmas of each build."""
        builds, starts = [], tuple(f"pub couplet-{word}" for word in no)

        def build(copy, target, timeout):
            text = (copy / "proofs/Couplet.antt").read_text()
            builds.append(text)
            if len(builds) == 1:
                refusal = "computed as far as they go, the two types are `⊥` (expected) and `Unit` (found)"
                return False, errors(text, "couplet-probe").replace("refused", refusal), 0
            return (False, errors(text, starts), 0) if any(line.startswith(starts) for line in text.splitlines()) else (True, "", 0)

        with tempfile.TemporaryDirectory() as folder, patch.object(c, "WORK", Path(folder) / "work"), patch.object(c, "ROOT", Path(folder)), patch.object(c, "build", build):
            (src := Path(folder) / "demo/src").mkdir(parents=True)
            (src.parent / "BUILD.bazel").write_text(build_file("rattle_library", "demo"))
            (src / "lib.rt").write_text(source)
            report = c.check_crate(src.parent, **{"witness": False, "log": lambda _: None, **how})
        return {e["function"]: e for e in report["functions"]}, builds

    def test_what_couplet_knows_of_them(self):
        f = self.read("f(x: Clock, y: &Gauge) -> Two")
        self.assertIsNone(f.skip)
        self.assertEqual((c.HIDDEN, c.GHOSTS, c.PRIVATE), ({"Clock": []}, {"Gauge", "Two"}, {"Gauge", "Two"}))
        self.assertEqual(c.STRUCTS, {"Clock": None, "Gauge": [("level", "u8")], "Two": [("a", "u8"), ("b", "u8")]})
        for field in ("level: u8, ghost low: ℕ", "ghost low: { level < 101 }, level: f32"):   # what isn't a claim stays unread
            self.assertIn("is unsupported", self.read("f(x: Odd) -> u8", f"pub struct Odd {{ {field} }} ").skip)

    def test_a_hidden_input_is_a_name(self):
        f = self.read("f(x: Clock, n: u8) -> u8")
        self.assertEqual(c.candidate_inputs(f, 2), [{"x": "in_x", "n": 0}, {"x": "in_x", "n": 1}])
        self.assertEqual([c.fits("Clock", value) for value in ("in_x", "in_self", "7", 7, {}, "in_x + 1")], [True, True, False, False, False, False])
        self.assertEqual((c.ctx_at(f), c.given_at(f)), ("(ct : Trivial {𝓁}) (cc : ThisCall) (in_x : Clock)", "ct cc in_x"))
        # A lemma about one input holds for every value that this one can have, and a report says so.
        text = c.confirm_lemma(f, {"inputs": {"x": "in_x", "n": 0}, "r": 0, "s": 1}, "Unit", "?", 0)
        self.assertIn("(cc : ThisCall) (in_x : Clock) → ", text)
        self.assertIn("f-ensures ct cc (in_x) (0) (1)", text)
        self.assertEqual(c.shown_at(f, {"x": "in_x", "n": 0}), {"x": "any Clock", "n": 0})
        # The body asks nothing about it either.
        self.assertIn("if n == 0 { return 1; }", c.witness_body(f, {"inputs": {"x": "in_x", "n": 0}, "r": 0, "s": 1}, "s"))
        self.assertEqual(c.candidate_inputs(self.read("f(x: Option<Clock>) -> u8"), 9), [{"x": ["None"]}])   # inside another type it has no name
        self.assertEqual(c.candidate_inputs(self.read("f(x: (Clock, u8)) -> u8"), 9), [])

    def test_a_result_that_nobody_can_write_down(self):
        f = self.read("f(x: Clock) -> Clock")
        self.assertEqual((c.Ty("Clock").samples(), c.changes("Clock", "in_x")), ([], []))
        self.assertEqual((c.read_value("in_x", "Clock"), c.read_value("(in_x)", "Clock"), c.read_value("7", "Clock")), ("in_x", "in_x", None))
        self.assertEqual(c.Ty("Clock").same("res_r", "res_s"), [("res_r ≡ res_s", "Clock")])
        self.assertEqual(c.modeled_in(f), ["Clock"])
        with patch.object(c, "STRUCT_NAMES", {"Clock": "Clock-Value"}):
            self.assertEqual(c.lone_lemma("Clock"), "pub couplet-lone-Clock-Value : (v w : Clock-Value) → v ≡ w\ncouplet-lone-Clock-Value v w = grind")

    def test_a_model_that_shows_nothing(self):
        """If a contract sees only one value of a type, any two results are the same to it. So a yes about that proves nothing."""
        pin = "#[derive(Clone, Copy)] pub struct Pin { n: u8 } impl std::marker::Model for Pin { ghost Value = { Unit }; ghost Pin = { λ n. tt }; }\n"
        for alike in (True, False):
            entries, builds = self.checked(pin + "#[total] pub fn f(x: u8) -> Pin ensures { ⊤ } { Pin { n: x } }\n",
                                           "impossible", "some", "every", "direct", "value", *["lone"] * (not alike))   # nobody can write a Pin down
            entry = entries["f"]
            self.assertIn("pub couplet-lone-Pin-Value : (v w : Pin-Value) → v ≡ w", builds[1])
            if alike:
                self.assertEqual((entry["verdict"], entry["reason"]), ("unknown", "unsupported"))
                self.assertEqual(entry["why"], "to a contract every Pin looks the same, so it can't say which one comes back")
                self.assertNotIn("equality", entry)
            else:
                self.assertEqual((entry["verdict"], entry["as_modeled"]), ("tight", ["Pin"]))
                self.assertEqual(entry["equality"], "model")

    def test_when_rattles_own_proof_is_enough(self):
        """A hidden type can be what keeps AnTT from telling whether a result exists. Then it's enough that Rattle proved `#[total]`. But a body may run out
        of memory, so it isn't enough where a list in the answer could be too long for any computer."""
        near, far = {"clock": "in_clock", "n": 1}, {"clock": "in_clock", "n": 2 ** 32 - 1}
        for signature, ensures, enough in (("f(clock: &Clock, n: usize) -> u16", "result ≤ clock.now", (True, True)), ("f(clock: &Clock, n: usize) -> u16", "result ≡ 0", (False, False)),
                                           ("f(clock: &Clock, n: usize) -> u16", "result ≡ a-clock", (False, False)), ("f(clock: &Clock, n: usize) -> Vec<u8>", "result ≡ replicate n clock.now", (True, False)),
                                           ("f(clock: Clock, n: usize) -> (u8, Clock)", "result.1 ≡ clock", (True, False)), ("f(n: usize) -> Clock", "result ≡ n", (True, False)),
                                           ("f(n: usize) -> usize", "result ≡ n", (False, False))):
            with self.subTest(signature=signature, ensures=ensures):
                f, = c.read_functions(self.CLOCK + f"pub fn {signature} ensures {{ {ensures} }} {{ loop {{}} }}")
                f.gives_result = True
                self.assertEqual((c.rattle_knows(f, near), c.rattle_knows(f, far)), enough)
                f.gives_result = False
                self.assertEqual((c.rattle_knows(f, near), c.rattle_knows(f, far)), (False, False))
        self.assertEqual([c.biggest(value) for value in (7, "false", "in_clock", [], [0] * 40, [1, [300], {"x": 5}], ["Some", 3], {"n": ["pos", 2 ** 40]}, c.Long(0, 2 ** 38), [c.Long(9, 2)])],
                         [7, 0, 0, 0, 40, 300, 3, 2 ** 40, 2 ** 38, 9])
        # AnTT finds no result anywhere here. The clock explains that for the first two, up to the million.
        source = self.CLOCK + ("#[total] pub fn hour(clock: &Clock) -> u16 ensures { result ≡ clock.now } { clock.minutes / 60 }\n"
                               "#[total] pub fn hours(clock: &Clock, n: u8) -> Vec<u8> ensures { result ≡ replicate n clock.now } { loop {} }\n"
                               "#[total] pub fn more(clock: &Clock, n: usize) -> Vec<u8> ensures { result ≡ replicate n clock.now } { loop {} }\n"
                               "#[total] pub fn zeros(clock: &Clock, n: u8) -> Vec<u8> ensures { result ≡ replicate n 0 } { loop {} }\n")
        entries, _ = self.checked(source, "vacuous", "impossible", "some", "every", "direct", "answer", "value", "spelled")
        for name in ("hour", "hours"):
            self.assertEqual((entries[name]["verdict"], entries[name]["existence"]), ("tight", "total and verified; a result exists for every allowed input unless the code runs out of room, by Rattle's proof of #[total]"))
        for name, at in (("more", "clock=any Clock n=4294967295" + c.TOO_LONG), ("zeros", "clock=any Clock n=0")):
            self.assertEqual((entries[name]["verdict"], entries[name]["reason"]), ("unknown", "no_answer"))
            self.assertEqual("at most one result passes, but Couplet found no result that does at " + at, entries[name]["why"])

    def test_what_may_be_inside_a_type(self):
        """A list of things that take no room can be as long as Rust allows. If a hidden type has one in it, no contract says how long that is. Couplet goes by
        the names in the source, and what it doesn't know may be anything."""
        both = {"list", "empty"}
        for source, found in (("struct T { n: u8, on: Option<(u8, bool)> }", set()), ("struct T(pub u8, char, f32, Box<u8>);", set()), ("struct T;", {"empty"}), ("struct T { }", {"empty"}),
                              ("struct T { n: Vec<u8> }", {"list"}), ("struct T { n: String }", {"list"}), ("struct T { n: &'static [u8] }", {"list"}), ("struct T<'a> { n: &'a str }", {"list"}),
                              ("struct T { n: Vec<()> }", both), ("struct T { n: Vec<( )>, }", both), ("struct T { n: [u8; 0] }", {"empty"}), ("struct T { n: Vec<[u8; 0]> }", both), ("struct T { n: Vec<[u8; 4]> }", {"list"}),
                              # Which number a name stands for, if that's plain to see.
                              ("const N: usize = 4; struct T { n: [u8; N] }", set()), ("const N: usize = 0; struct T { n: [u8; N] }", {"empty"}), ("const N: usize = M; const M: usize = 3; struct T { n: [u8; N] }", set()),
                              ("const N: usize = N; struct T { n: [u8; N] }", {"empty"}), ("const N: usize = 2 - 2; struct T { n: [u8; N] }", {"empty"}), ("struct T { n: [u8; other::N] }", {"empty"}),
                              ("mod a { const N: usize = 0; } const N: usize = 4; struct T { n: [u8; N] }", {"empty"}), ("mod a { type Size = usize; const N: Size = 0; } const N: usize = 4; struct T { n: [u8; N] }", {"empty"}),
                              # Nobody knows how many things stand behind a pointer.
                              ("struct T { at: *mut u8, n: usize }", {"list"}), ("struct T { at: *const u8, n: usize }", {"list"}), ("struct T { at: *mut Full, n: usize } struct Full;", both), ("struct T { n: [u8; 2 * N] } const N: usize = 4;", {"empty"}),
                              ("enum T { Only }", {"empty"}), ("enum T { A, B }", set()), ("enum T { None, Some(Vec<u8>) }", {"list"}), ("enum T { Full, B { at: u8 } } struct Full;", set()), ("union T { n: u8, m: Vec<Full> } struct Full;", both),
                              ("type T = Vec<()>;", both), ("type T = [Vec<u8>; { 2 }];", both), ("type Row = Vec<u8>; struct T { n: Row }", {"list"}),
                              # A type from somewhere else could have anything in it. A generic one has what it's given.
                              ("struct T { n: Stranger }", both), ("struct T { n: PhantomPinned }", both), ("struct T<X> { n: Vec<X> }", {"list"}), ("struct Row<X> { n: Vec<X> } struct T { n: Row<()> }", both), ("struct Row<X: Copy, const N: usize> { n: X } struct T { n: Row<u8, 4> }", set()),
                              ("struct A { n: Vec<B> } struct B; struct T { a: A }", both), ("struct A { b: Vec<T> } struct T { a: A }", {"list"}),
                              ("struct Row<X = ()> { n: Vec<X> } struct T { n: Row }", both), ("struct Row<X = u8> { n: Vec<X> } struct T { n: Row }", {"list"}), ("const N: usize = 4; struct Row<const N: usize> { n: [u8; N] } struct T { n: Vec<Row<0>> }", both),
                              ("struct T where u8: Copy { n: u8 }", both),
                              # A case's own name and number say nothing. So with one case and nothing in it, there's nothing at all.
                              ("enum T { Only {} }", {"empty"}), ("enum T { Only = 1 }", {"empty"}), ("enum T { r#Only }", {"empty"}), ("enum T { A = 1, B = 2 }", set()), ("struct T { n: Vec<Option<!>> }", both),
                              # A crate can have a Box of its own, or another name for Vec, or take a type from Rattle's library that has the name of one of its own.
                              ("struct Box { n: Vec<()> } struct T { n: Box }", both), ("use std::vec::Vec as Row; struct T { n: Row<()> }", both), ("use std::vec::{self, Vec as Row}; struct T { n: Row<u8> }", {"list"}),
                              ("struct Iter { n: u8 } struct T { n: std::slice::Iter<'static, u8> }", both), ("mod a { struct Iter { n: u8 } } use core::{fmt, slice::Iter}; struct T { n: Iter<'static, u8> }", both),
                              ("struct T { n: u8 } impl core::marker::Model for T { }", set()), ("struct Iter { n: u8 } struct T { n: Iter }", set()),
                              # So can a macro that gets the name from whoever calls it.
                              ("macro_rules! row { ($n:ident) => { struct $n(Vec<()>); } } row!(Row); mod a { struct Row; } struct T { n: Row }", both),
                              ("macro_rules! row { ($n:ident) => { fn $n() {} } } row!(Row); struct Row { n: u8 } struct T { n: Row }", set()),
                              ("macro_rules! size { ($n:ident) => { const $n: usize = 0; } } size!(N); mod a { const N: usize = 4; } struct T { n: [u8; N] }", {"empty"}),
                              ("const N: usize = 0; mod a { const M: usize = 4; } use crate::N as M; struct T { n: [u8; M] }", {"empty"}), ("const N: usize = 3; use crate::N as M; struct T { n: [u8; M] }", set()),
                              # What a ghost field says is no part of the value, and neither is an attribute.
                              ("struct T { n: u8, ghost low: { rows ≡ [] }, }", set()), ("#[repr(C)] struct T { #[doc(hidden)] n: u8 }", set()), ("pub(crate) struct T { pub(crate) n: u8 }", set())):
            with self.subTest(source=source):
                self.assertEqual({{c.LIST: "list", c.EMPTY: "empty"}[one] for one in c.what_is_inside([source])["T"]}, found)
        self.assertEqual(c.what_is_inside(["struct T { n: Vec<u8> }", "struct T;"])["T"], {c.LIST, c.EMPTY})   # two crates can each have a T

    def test_whose_type_a_name_means(self):
        """`std::fmt::Error` takes no room, and most crates have an Error of their own that does. So Couplet reads which of them a name can lead to."""
        own, both = "pub enum Error { Missing, Damaged }", {"list", "empty"}
        for texts, found in (((own, "use std::fmt; struct T { n: Vec<fmt::Error> }"), both), ((own, "use std::fmt::*; struct T { n: Vec<Error> }"), both), ((own, "use std::fmt; use fmt::Error; struct T { n: Vec<Error> }"), both),
                             ((own, "use std::{fmt::{self as text, Display}, vec::Vec}; struct T { n: Vec<text::Error> }"), both), ((own, "struct T { n: Vec<::std::fmt::Error> }"), both),
                             ((own, "use std::fmt::{self, Display}; struct T { n: Vec<fmt::Error> }"), both),
                             # Also by way of another file, or of a module that shows it to others.
                             ((own, "pub use std::fmt::Error as Failure;", "use crate::a::Failure as Bad; struct T { n: Vec<Bad> }"), both), ((own, "pub use std::fmt::*;", "use crate::a::*; struct T { n: Vec<Error> }"), both),
                             ((own, "pub use std::fmt;", "struct T { n: Vec<crate::a::fmt::Error> }"), both), ((own, "pub use ::std;", "use crate::a::std::fmt::Error; struct T { n: Vec<Error> }"), both),
                             # One that only a module inside or a function has isn't the one out here.
                             (("use std::fmt::*; mod a { pub enum Error { Missing, Damaged } } struct T { n: Vec<Error> }",), both), (("use std::fmt::*; fn f() { enum Error { Missing, Damaged } } struct T { n: Vec<Error> }",), both),
                             (("use std::fmt::*; " + own + " struct T { n: Vec<Error> }",), {"list"}), (("mod a { " + own + " struct T { n: Vec<Error> } }", "use std::fmt::*;"), {"list"}),
                             ((own + " mod a { use std::fmt::Error; struct T { n: Vec<Error> } }",), both),
                             # A trait that has its name, or a module called core, says nothing about the crate's own.
                             ((own + " impl std::error::Error for Error {} struct T { n: Vec<u8>, at: Error }",), {"list"}), ((own + " use std::error::Error as StdError; impl StdError for Error {} struct T { n: Vec<Error> }",), {"list"}),
                             ((own + " struct T { n: Vec<Error> }", "use std::error::Error; fn f() {}"), {"list"}), ((own, "use crate::a::Error; struct T { n: Vec<Error> }"), {"list"}),
                             (("pub struct Square(u8);", "use crate::core::Square; struct T { n: Vec<Square> }"), {"list"}), (("pub struct Square(u8);", "struct T { n: Vec<crate::core::Square> }"), {"list"}),
                             # With everything from one of the library's modules at hand, only a name from right here is clear.
                             (("use core::simd::prelude::*; struct Keys { n: [u32; 4] } struct T { n: Vec<Keys> }",), {"list"}), (("use core::simd::prelude::*; use crate::a::Keys; struct T { n: Vec<Keys> }", "pub struct Keys(u8);"), {"list"}),
                             (("use core::simd::prelude::*; use crate::a::*; struct T { n: Vec<Keys> }", "pub struct Keys(u8);"), both), (("use core::simd::prelude::*; struct T { n: Vec<Swizzle> }",), both),
                             (("use core::simd::prelude::*; mod a; struct T { n: Vec<a::Keys>, m: Vec<crate::a::Keys> }", "pub struct Keys(u8);"), {"list"}), ((own, "use std::*; struct T { n: Vec<fmt::Error> }"), both),
                             (("use crate::a::*; struct T { n: Vec<Keys> }", "pub struct Keys(u8);"), {"list"}),
                             # A way through a type or a parameter can lead anywhere. `::<` and the module behind `pub(in ..)` are no part of a type's name.
                             (("pub struct Item(u8);", "struct T<I: Iterator> { n: Vec<I::Item> }"), both), (("pub struct Item(u8);", "struct T<I: Iterator> { n: Vec<<I as Iterator>::Item> }"), both), (("struct Item(u8); struct T { n: Vec<Self::Item> }",), both),
                             (("struct Item(u8); struct Holds(u8);", "use other::Holds; struct T<X: Holds> { n: Vec<<X as Holds>::Item> }"), both),
                             (("struct T { n: Vec::<()> }",), both), (("struct T { n: Vec::<u8> }",), {"list"}), (("struct Dot(u8); struct T { pub(in crate::shapes) n: Vec<Dot> }",), {"list"}),
                             (("struct T { n: Vec<[u8; [1, 2][0] - 1]> }",), both), (("pub struct Row(u8);", "use crate::a::Row as Line; struct T { n: Vec<Line> }"), {"list"}), (("pub struct Row;", "use crate::a::Row as Line; struct T { n: Vec<Line> }"), both)):
            with self.subTest(texts=texts):
                self.assertEqual({{c.LIST: "list", c.EMPTY: "empty"}[one] for one in c.what_is_inside(list(texts))["T"]}, found)

    def test_what_the_library_calls_its_own(self):
        """Couplet knows what's in some of its types, unless something here has that name, too."""
        tag, both = "macro_rules! tag { ($n:ident) => { pub struct $n; } } ", {"list", "empty"}
        for texts, found in ((("use core::simd::prelude::*; struct T { low: u32x8, on: mask32x8 }",), set()), (("use core::simd::f32x4; struct T(f32x4, core::simd::usizex2);",), set()), (("use core::simd::prelude::*; struct T { n: Vec<u8x16> }",), {"list"}),
                             (("use std::sync::Arc; struct T { n: Arc<[u8; 4]> }",), set()), (("use std::rc::Rc; struct T { n: Vec<Rc<()>> }",), both), (("struct T { n: std::net::Ipv4Addr }",), set()), (("use std::sync::Arc as Shared; struct T { n: Shared<u8> }",), set()),
                             (("use std::collections::{HashMap, VecDeque}; struct T { n: VecDeque<u8>, m: HashMap<u8, char> }",), {"list"}), (("use std::collections::VecDeque; struct T { n: VecDeque<()> }",), both),
                             (("use std::algebra::Element; struct Sums; struct T { n: Element<Sums> }",), {"empty"}), (("use std::marker::PhantomData; struct T { n: Vec<u8>, m: PhantomData<u8> }",), both),
                             (("use std::algebra::Element; struct T { n: Element }", "pub struct Element(Vec<u8>);"), both),
                             (("use core::simd::prelude::*; struct T { n: u32x8 }", "pub struct u32x8;"), both), (("use std::sync::Arc; struct T { n: Arc<u8> }", "pub struct Arc<X>(X);"), both), (("use std::sync::Arc; struct T { n: Arc<u8> }", tag + "tag!(Arc);"), both),
                             (("use crate::a::Row as Arc; struct T { n: Vec<Arc> }", "pub struct Row;"), both), (("use std::fmt::Error as Arc; struct T { n: Vec<Arc> }", "pub enum Error { Missing, Damaged }"), both)):
            with self.subTest(texts=texts):
                self.assertEqual({{c.LIST: "list", c.EMPTY: "empty"}[one] for one in c.what_is_inside(list(texts))["T"]}, found)

    def test_a_type_that_a_macro_wrote(self):
        """Whoever calls the macro says its name. A type of the same name may be another one, and only the calls of such a macro count."""
        tag, own, both = "macro_rules! tag { ($n:ident) => { pub struct $n; } } ", "struct Row(u8); struct T { n: Vec<Row> }", {"list", "empty"}
        for texts, found in (((tag + "tag!(Row);", own), both), ((tag + "tag!{ Row }", own), both), ((tag + "tag!(Other); fn f(r: Row) -> bool { matches!(r, Row(1)) }", own), {"list"}), ((tag + "tag!(Row); struct T { n: Vec<Row> }",), both),
                             # By way of another macro, under another name, or given to one.
                             ((tag + "macro_rules! two { ($a:ident) => { tag!($a); } } two!(Row);", own), both), ((tag + "pub(crate) use tag as make;", "use crate::a::make; make!(Row);", own), both),
                             ((tag + "tag!(Row);", "struct Row(u8);", "use crate::a::Row as Line; struct T { n: Vec<Line> }"), both),
                             ((tag + "macro_rules! with { ($m:ident) => { $m!(Row); } } with!(tag);", own), both), (("macro_rules! tag { ($($n:ident),*) => { $(pub struct $n;)* } } tag!(Other, Row);", own), both),
                             # `Vec` stays what it is.
                             (("macro_rules! tag { ($n:ident, $t:ty) => { struct $n($t); } } tag!(Other, Vec<u8>); use std::vec::Vec as Row; struct T { n: Row<u8> }",), {"list"}),
                             # A file with a call that never ends isn't in the build, so it stops nothing.
                             ((tag + "fn f() -> Vec<u32> { vec![1, 2,", own), {"list"}), ((tag + "tag!(Row", own), both)):
            with self.subTest(texts=texts):
                self.assertEqual({{c.LIST: "list", c.EMPTY: "empty"}[one] for one in c.what_is_inside(list(texts))["T"]}, found)

    def test_a_list_of_nothing_inside_a_type(self):
        """Then Rattle's proof doesn't say that a result exists: at the longest such list, one more doesn't fit, and a computer has room for it."""
        for held, passes in (("Vec<u8>", True), ("Vec<()>", False), ("Vec<Tile>", False), ("Vec<[Tile; 2]>", False), ("Vec<Option<()>>", False)):   # the last one does take room, but Couplet doesn't look that closely
            source = f"pub struct Tile; pub struct Wall {{ n: {held} }} impl Model for Wall {{ ghost Value = {{ ℕ }}; ghost Wall = {{ λ n. length n }}; }}\n" \
                     "#[total] pub fn more(wall: Wall) -> Wall ensures { result ≡ wall + 1 } { loop {} }\n#[total] pub fn size(wall: &Wall) -> usize ensures { result ≡ wall } { 0 }"
            with self.subTest(held=held):
                entries, _ = self.checked(source, "vacuous", "impossible", "some", "every", "direct", "lone")   # so AnTT finds a result where Couplet looks, and has no proof for the rest
                for name in ("more", "size"):
                    self.assertEqual(entries[name]["verdict"], "tight" if passes else "unknown")
                    self.assertEqual("the items of a list in a Wall may take no room, so it can be as long as Rust allows" in entries[name].get("why", ""), not passes)
                entries, _ = self.checked(source, "vacuous", "impossible", "some", "every", "direct", "lone", "answer", "value", "spelled")   # and here it finds none
                self.assertEqual(entries["size"]["verdict"], "tight" if passes else "unknown")
                if not passes:
                    self.assertEqual(entries["size"]["why"], "at most one result passes, but Couplet found no result that does at wall=any Wall. Rattle's proof of #[total] doesn't count here: "
                                                             "the items of a list in a Wall may take no room, so it can be as long as Rust allows")
        f = self.read("f(x: Clock) -> u8")
        for inside, odd in (({"Clock": {c.LIST}}, None), ({"Clock": {c.EMPTY}}, None), ({"Clock": set()}, None), ({"Clock": {c.LIST, c.EMPTY}}, "Clock"), ({}, "Clock")):
            with patch.object(c, "INSIDE", inside):
                self.assertEqual(c.roomless(f), odd)

    def test_what_a_ghost_field_says_is_a_fact(self):
        f = self.read("f(x: Gauge, y: Two) -> Gauge")
        self.assertEqual(c.Ty("Gauge").ranges("in_x"), ["Gauge-invariant {0} in_x", "in_x.level < 256"])
        self.assertIn("(Gauge-invariant {0} (record { level = 3 })) × (3 < 256)", c.allowed_lemma(f, {"x": {"level": 3}, "y": {"a": 0, "b": 0}}, "Unit", 0))
        self.assertIn("(Gauge-invariant {0} (record { level = 200 })) × ", c.impossible_lemma(f, {"x": {"level": 200}, "y": {"a": 0, "b": 0}}, "Unit", 0))
        self.assertIn(" → Gauge-invariant {0} in_x → ", c.unique_omega(f, "Unit"))
        self.assertIn(" → Gauge-invariant {0} res_r → ", c.unique_omega(f, "Unit"))
        with patch.object(c, "SKIM", True):   # asked from next door, where Rattle doesn't tell
            self.assertEqual(c.Ty("Gauge").ranges("in_x"), ["in_x.level < 256"])
        self.assertFalse(c.Ty("Gauge").flat())
        # Where it doesn't hold, there is no input. So nothing has to pass there.
        self.assertEqual([c.guarded(self.read(f"f(x: {ty}) -> Two")) for ty in ("Gauge", "Option<&[Two]>", "Clock", "u8")], [True, True, False, False])
        f, at, claim = self.read("f(x: Gauge) -> u8"), {"x": {"level": 200}}, "Gauge-invariant {0} (record { level = 200 })"
        for lemma in (c.some_lemma(f, at, 0), c.some_lemma(f, at, 0, ruled_out=True), c.spelled_lemma(f, at, "refl", 0)):
            self.assertIn(f"(cc : ThisCall) → {claim} → f-requires ct cc ", lemma)
        self.assertIn("couplet-some0-f ct cc hc0 hq = absurd (grind (hc0, hq))", c.some_lemma(f, at, 0, ruled_out=True))
        self.assertIn("couplet-spelled0-f ct cc _ hq = (_, refl", c.spelled_lemma(f, at, "refl", 0))

    def test_a_ghost_field_can_rule_out_an_input(self):
        """The same as with `requires`: with no input left, a contract promises nothing."""
        big, take, rest = "#[derive(Clone, Copy)] pub struct Big { pub n: u8, ghost big: { 100 ≤ n } }\n", "pub fn f(b: &Big) -> u8 {}ensures {{ result ≡ b.now.n }} {{ b.n }}\n", ("impossible", "every")
        for requires, none, no_input in (("", "the ghost fields rule out all of them", "the ghost fields allow"),
                                         ("requires { b.now.n < 9 } ", "requires and the ghost fields rule out all of them", "requires and the ghost fields allow")):
            source = big + take.format(requires)
            entry = self.checked(source, *rest)[0]["f"]
            self.assertEqual((entry["verdict"], entry["why"]), ("impossible", "no input is allowed: " + none))
            entry = self.checked(source, *rest, "vacuous", "allowed")[0]["f"]
            self.assertEqual((entry["verdict"], entry["reason"], entry["why"]), ("unknown", "no_input", "at most one result passes, but Couplet found no input that " + no_input))
            self.assertIsNone(entry["allowed_input"])
            entries, builds = self.checked(source, *rest, "vacuous", "allowed-f-0", "allowed0")
            self.assertEqual(entries["f"]["verdict"], "tight")
            self.assertIn("allowed_input", entries["f"])
            self.assertIn("Big-invariant {0} (record { n = ", builds[-1])

    def test_the_lines_that_rattle_checks(self):
        self.read("f(x: Clock, y: &Gauge) -> Two")
        # The way to the type that Couplet read, and its name as the signature has it. Those can be two types.
        self.assertIn("(v: crate::Clock) -> Clock { return v; let _f: fn() = couplet_has_model::<Clock>; }", c.type_check_line("Clock"))
        self.assertIn("(v: crate::Gauge) -> (u8, ) {", c.type_check_line("Gauge"))
        self.assertIn("(v: crate::Two) -> (u8, u8, ) {", c.type_check_line("Two"))
        # `impl Model for Clock` can also be about another Clock, in a module or made by a macro. Then this one has no model, and Rattle says so.
        line = "fn couplet_has_model<CoupletT: ::core::marker::Model>() {}"
        for signature, asked in (("f(x: Clock, y: &Clock) -> u8", 1), ("f(x: Gauge) -> u8", 0)):
            f, f.file = self.read(signature), Path("lib.rt")
            with tempfile.TemporaryDirectory() as folder:
                (Path(folder) / "src").mkdir()
                (Path(folder) / "src/lib.rt").write_text(self.CLOCK + self.GAUGE)
                info = c.write_type_checks(Path(folder), [f], {})
                self.assertEqual((Path(folder) / "src/lib.rt").read_text().count(line), asked)
        source = self.CLOCK + "pub fn f(x: Clock) -> u8 ensures { ⊤ } { 0 }"
        with patch.object(c, "type_check_failures", lambda output, info, lemmas: ({(rel, "Clock") for rel, data in info.items() if "Clock" in data["types"]}, set())):
            self.assertEqual(self.checked(source)[0]["f"]["why"], "not checked: Rattle says Clock isn't the struct Couplet read")

    def test_a_type_that_holds_one(self):
        """To a contract a shelf with a clock on it is `Shelf-Value`, and its enums keep the plain name in front of their cases."""
        with tempfile.TemporaryDirectory() as folder, patch.dict(c.STRUCT_NAMES), patch.dict(c.CASES):
            (src := Path(folder) / "src").mkdir()
            (src / "lib.rt").write_text(self.CLOCK + "pub mod dials; pub struct Shelf { pub clock: Clock, pub n: u8 } pub enum Task { Wind(Shelf), Idle } pub enum Plain { Idle, Go } "
                                                     "pub struct Low { pub shelf: Shelf, ghost low: { shelf.n < 9 } } pub fn f(x: Shelf, y: Low, z: dials::Turn) -> Task ensures { ⊤ } { loop {} }")
            (src / "dials.rt").write_text("pub enum Turn { Turn(crate::Clock), Both { a: crate::Task } }")
            f, = c.read_crate(Path(folder), src / "lib.rt")
            self.assertIsNone(f.skip)
            self.assertEqual(c.STRUCT_NAMES, {"Clock": "Clock-Value", "Shelf": "Shelf-Value", "Task": "Task-Value", "Plain": "Plain", "Low": "Low-Value", "Turn": "dials-Turn-Value"})
            self.assertEqual(c.CASES, {"Task": "Task", "Turn": "dials-Turn"})
            self.assertEqual([c.Ty(ty).before for ty in ("Task", "Plain", "Turn")], ["Task.", "Plain.", "dials-Turn."])
            self.assertEqual(c.Ty("Low").claim, "Low-invariant")
            self.assertEqual(c.own_imports("demo", {"Shelf", "Task", "Turn", "Low", "Plain"}), [
                "from Rattle.demo.contracts use Low-Value, Low-invariant, Shelf-Value, Task-Value, dials-Turn-Value", "from Rattle.demo.types use Plain, Task, dials-Turn"])

    def test_every_way_to_give_a_model(self):
        for way in ("Model", "marker::Model", "std::marker::Model", "::core::marker::Model"):
            with self.subTest(way=way):
                self.assertEqual(c.with_model(f"impl {way} for Clock {{ }} impl {way} for crate::dials::Dial {{ }} impl Clone for Other {{ }}"), {"Clock", "Dial"})

    def test_a_list_of_them(self):
        with tempfile.TemporaryDirectory() as folder:
            (src := Path(folder) / "src").mkdir()
            (src / "lib.rt").write_text(self.CLOCK + self.GAUGE + "pub fn a(x: &[Clock]) -> u8 ensures { ⊤ } { 0 } pub fn b(x: Vec<Gauge>) -> u8 ensures { ⊤ } { 0 } "
                                                                 "pub fn c(x: (Clock, u8)) -> [Option<Clock>; 2] ensures { ⊤ } { loop {} }")
            functions = {f.name: f for f in c.read_crate(Path(folder), src / "lib.rt")}
            self.assertEqual(c.STRUCT_NAMES, {"Clock": "Clock-Value", "Gauge": "Gauge", "Two": "Two"})
            self.assertEqual(c.own_imports("demo", {"Clock", "Gauge", "u8"}), ["from Rattle.demo.contracts use Clock-Value, Gauge-invariant", "from Rattle.demo.types use Gauge"])
        self.assertEqual({name: f.skip for name, f in functions.items()}, {
            "a": "a &[Clock] is a list of something that hides its insides", "b": None, "c": "a [Option<Clock>; 2] is a list of something that hides its insides"})

    def test_in_a_file_of_its_own(self):
        with tempfile.TemporaryDirectory() as folder, patch.dict(c.STRUCT_NAMES):
            (src := Path(folder) / "src").mkdir()
            (src / "lib.rt").write_text("pub mod dials; pub use dials::{Clock, Gauge}; pub fn a(x: &Clock, y: Gauge) -> Gauge ensures { ⊤ } { y }")
            (src / "dials.rt").write_text(self.CLOCK + self.GAUGE)
            f, = c.read_crate(Path(folder), src / "lib.rt")
            self.assertEqual(c.STRUCT_NAMES, {"Clock": "dials-Clock-Value", "Gauge": "dials-Gauge", "Two": "dials-Two"})
            self.assertEqual(c.own_imports("demo", {"Clock", "Gauge"}), [
                "from Rattle.demo.contracts use dials-Clock-Value, dials-Gauge-invariant", "from Rattle.demo.types use dials-Gauge"])
            self.assertEqual(c.Ty("Gauge").ranges("in_y"), ["dials-Gauge-invariant {0} in_y", "in_y.level < 256"])

    def test_who_has_to_make_one(self):
        """`hunt` runs the code, and `compare` tries inputs of its own. Both would have to write such a value down."""
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "ROOT", Path(folder)):
            (src := Path(folder) / "demo_shut/src").mkdir(parents=True)
            (src.parent / "BUILD.bazel").write_text(build_file("rattle_library", "demo_shut"))
            (src / "lib.rt").write_text(self.CLOCK + self.GAUGE + "pub fn a(x: Clock) -> u8 ensures { ⊤ } { 0 } pub fn b(x: Option<Gauge>) -> u8 ensures { ⊤ } { 0 }")
            for among in (True, ["a", "b"]):
                report = c.check_crate(src.parent, among=among, log=lambda _: None)
                self.assertEqual({e["function"]: e["why"] for e in report["functions"]}, {
                    "a": "not checked: Couplet can't make a Clock to try things with: it hides its insides",
                    "b": "not checked: Couplet can't make a Gauge to try things with: its ghost field wants a proof"})

    def test_read_says_first_what_it_cannot_take(self):
        source = self.CLOCK + self.GAUGE + "pub fn a(x: Clock) -> u8 ensures { ⊤ } { 0 } pub fn b(x: Gauge) -> u8 ensures { ⊤ } { 0 }"
        for name, why in (("a", "a Clock yet: it hides its insides"), ("b", "a Gauge yet: it has a ghost field")):
            for wanted in ({}, {"at": ["x=7"]}, {"result": ["1"]}):   # and not that 7 isn't a clock
                entries, builds = self.checked(source, only=name, wanted=wanted)
                self.assertEqual((entries[name]["why"], builds), (f"not checked: `couplet read` can't take {why}", []))

    def test_what_a_report_says(self):
        tight = {"verdict": "tight", "strategy": "omega", "as_modeled": ["Clock"]}
        self.assertEqual(c.detail_of(tight), "model equality proved by omega; what counts of a Clock is what its model shows")
        loose = {"verdict": "loose", "counterexample": {"inputs": {"x": {"low": 3}}, "r": 1, "s": 0}, "made_inside": ["Opener", "Two"]}
        self.assertEqual(c.detail_of(loose), "x={low: 3} → both 1 and 0 pass; only this crate's own code can make such an Opener or a Two")
        self.assertEqual([c.an(name) for name in ("i8", "u8", "Option<u8>", "Unit", "&str")], ["an i8", "a u8", "an Option<u8>", "a Unit", "a &str"])


class LongLists(unittest.TestCase):
    """Lists that are too long to write down, like the 2^38 bytes that a cipher takes at most."""

    LIMIT = 2 ** 38 + 1

    def test_in_every_language(self):
        long = c.Long(0, self.LIMIT)
        self.assertEqual((c.size(long), list(long), long == c.Long(0, self.LIMIT), long == c.Long(1, self.LIMIT), long == [0]), (self.LIMIT, [0], True, False, False))
        self.assertEqual([c.begins(*lists) for lists in ((long, [0, 0]), (long, long), (long, [1]), (long, []), ([0], long), ([1, 2], [1]), ([1], [1, 2]))],
                         [True, True, False, True, False, True, False])
        for ty, antt, rust in ((c.SLICE, f"record {{ now = replicate {{A = ℕ}} {self.LIMIT} 0 }}", f"&[0; {self.LIMIT}]"), ("Vec<u8>", f"replicate {{A = ℕ}} {self.LIMIT} 0", None),
                               ("[u8]", f"replicate {{A = ℕ}} {self.LIMIT} 0", f"[0; {self.LIMIT}]")):
            with self.subTest(ty=ty):
                self.assertEqual(c.Ty(ty).literal(long), antt)
                self.assertEqual(c.Ty(ty).rust_literal(long), rust or c.BUILT_IN["Vec"].removesuffix("Vec") + f"from_array([0; {self.LIMIT}])")
                self.assertEqual(c.shown(ty, long), f"[0; {self.LIMIT}]")
        self.assertEqual(c.Ty("&[bool]").literal(c.Long("false", 200)), "record { now = replicate {A = Bool} 200 (false) }")
        self.assertEqual(c.Ty("&str").rust_literal(c.Long(97, 200)), '&"a".repeat(200)')

    def test_only_who_asks_for_one_gets_one(self):
        f = c.Function("f", [("s", c.SLICE)], "u8", "", True, False, 0)
        said = [f"`length in_s.now` = `{self.LIMIT}`"]
        for bits, long, found in ((64, True, c.Long(0, self.LIMIT)), (64, False, None), (32, True, None)):
            with self.subTest(bits=bits, long=long):
                f.usize_bits = bits
                self.assertEqual({"s": found} in c.allowed_inputs(f, "Unit", said, long=long), found is not None)
        self.assertEqual([c.fits(c.SLICE, c.Long(0, n), 64, long=True) for n in (97, 2 ** 63 - 1, 2 ** 63)], [True, True, False])   # Rust's own limit
        self.assertEqual([c.fits("&[u64]", c.Long(0, n), 64, long=True) for n in (2 ** 60 - 1, 2 ** 60)], [True, False])
        self.assertFalse(c.fits("[u8; 200]", c.Long(0, 201), 64, long=True))

    def test_a_proof_about_one(self):
        # Told to unfold `replicate`, AnTT would write the list out. It needs to hear how long the list is instead.
        f = c.Function("f", [("s", c.SLICE), ("n", "u8")], "u8", "", True, False, 0)
        f.usize_bits = 64
        at = {"s": c.Long(0, self.LIMIT), "n": 0}
        text = c.confirm_lemma(f, {"inputs": at, "r": 0, "s": 1}, "Unit", "?", 0, "replicate A.b")
        self.assertIn(f"({2 * self.LIMIT} < {2 ** 64})", text)
        self.assertIn("\nunfolding A.b\n", text)
        self.assertTrue(text.endswith("tt, grind (length-replicate), grind (length-replicate))"), text)
        self.assertIn("\nunfolding replicate A.b\n", c.confirm_lemma(f, {"inputs": dict(at, s=[0]), "r": 0, "s": 1}, "Unit", "?", 0, "A.b"))
        self.assertEqual((c.grind_with(at, ["append-nil"]), c.grind_with(dict(at, s=[]))), ("grind (append-nil, length-replicate)", "grind"))
        self.assertEqual(c.changes(c.SLICE, at["s"]), [[], [0], [1]])
        body = c.witness_body(f, {"inputs": at, "r": 0, "s": 1}, "s")
        self.assertIn(f"if s.len() == {self.LIMIT} {{", body)

    def test_a_buffer_that_long(self):
        # The whole way for `fn fill(out: &mut [u8]) -> Result<(), Why>`: the search, the check of what it found, and both bodies.
        f, = c.read_functions("pub enum Why { Long, Short } pub fn fill(out: &mut [u8]) -> Result<(), Why> ensures { 2 ^ 38 < length out.old → is_ok result ≡ false } { loop {} }")
        f.usize_bits = 64
        at = c.edge_inputs(f, f.clauses_text)[0]
        self.assertEqual((at, c.shown_at(f, at)), ({"out": c.Long(0, self.LIMIT)}, {"out": f"[0; {self.LIMIT}]"}))
        self.assertTrue(c.fits_input(f, at, {"0": at["out"], "1": ["Ok", {}]}, long=True))
        self.assertFalse(c.fits_input(f, at, {"0": [], "1": ["Ok", {}]}, long=True))

        def ask(lemmas, label):
            keys = [key for _, _, key in lemmas.ranges]
            return {key: ["the goal does not follow. `length v` = `7`, `v` = `Ok tt`"] for key in keys if key[0] == "part" or label == "edge" and "Err" not in lemmas.texts[key]}, None
        found, imports = c.nearby_pairs([f], {"fill": [at]}, {"fill": ("Unit", "?", None)}, {"fill": []}, {"fill": []}, lambda more: c.Lemmas("demo", [f], more), ask,
                                        labels=("edges", "edge"), only_result=True)
        pair = found["fill"][0]
        self.assertEqual(pair, {"inputs": at, "r": {"0": at["out"], "1": ["Err", ["Long"]]}, "s": {"0": at["out"], "1": ["Err", ["Short"]]}})
        self.assertEqual(imports, ["from native.List use length-replicate"])
        self.assertEqual(c.witness_body(f, pair, "s"), f" if (&*out).len() == {self.LIMIT} {{ return Err(Why::Short); }}")
        self.assertIn("grind (length-replicate)", found["fill"][1])
        self.assertEqual(c.named_answers({("fill", 0): (f, at)}, {"fill": [0]}, lambda: c.Lemmas("demo", [f]), ask, "x", {"fill": ""})[0][("fill", 0)][0]["1"], ["Ok", {}])

    def test_how_a_long_list_is_shown(self):
        for value, shown in (([0] * 24, f"[{', '.join('0' * 24)}]"), ([0] * 25, "[0; 25]"), ([1] + [0] * 24, "[1, 0 (24 times)]"), ([7, 7] + [0] * 30 + [1, 2], "[7, 7, 0 (30 times), 1, 2]"),
                             ([[0] * 40, [0] * 3], "[[0; 40], [0, 0, 0]]"), (list(range(30)), str(list(range(30)))), ([], "[]"), ({"key": [0] * 32, "n": 1}, "{key: [0; 32], n: 1}")):
            self.assertEqual(c.show_value(value), shown)
        # And what's shown can be typed in again.
        for value, rust in (([0] * 25, "&[u8]"), ([7, 7] + [0] * 30 + [1, 2], "[u16; 34]"), ([["Some", 3]] * 30 + [["None"]], "&[Option<u8>]"), ([[0] * 40] * 26, "&[[u8; 40]]"),
                            ([[1] + [0] * 39, [2] * 40], "&[[u8; 40]]")):
            self.assertEqual(c.typed_value(c.show_value(value), rust), value)
        self.assertEqual([c.typed_value(text, "[u8; 3]") for text in ("[5; 3]", "[1, 5 (2 times)]", "[5; 4]", "[x; 3]", "[; 3]", "[5; -3]", "[5; 99999]")], [[5, 5, 5], [1, 5, 5], None, None, None, None, None])

    def test_a_value_on_a_line_of_its_own(self):
        said = "Take `in_x` = `5`, `v` =\n        `7 ∷ 8 ∷ []`, `length in_s.now` =\n   `274877906881`, `res_r` = `Ok\n (1)`"
        self.assertEqual(c.printed_values(said), {"in_x": "5", "v": "7 ∷ 8 ∷ []", "length in_s.now": "274877906881", "res_r": "Ok\n (1)"})


class Beside(unittest.TestCase):
    """The search for a second answer right beside one that grind names, and at the numbers in a contract."""

    TYPES = "#[derive(Clone, Copy)] pub enum Why { Long, Short, Shut } #[derive(Clone, Copy)] pub struct Door { key: u8, open: bool } pub enum Kind { A, B(u8), C }\n"

    def function(self, signature, says="⊤"):
        f, = c.read_functions(self.TYPES + f"pub fn {signature} ensures {{ {says} }} {{ loop {{}} }}")
        self.assertIsNone(f.skip)
        f.usize_bits = 64
        return f

    def search(self, f, inputs, passes, names=lambda part, at: "", tried=(), heard=(), says="?", unfolds="", **more):
        """Runs the search with a stand-in for AnTT. `passes(at, answer)` says which answers meet the contract, `names(part, at)` is what grind says
        about one part, None for a yes. With `unfolds`, no proof goes through before it may look inside that."""
        self.asked, self.labels = [], []

        def ask(lemmas, label):
            refused = {}
            self.labels.append(label)
            for _, _, key in lemmas.ranges:
                text = lemmas.texts[key]
                if key[0] == "part":
                    at, part = inputs[key[2][0]], re.search(r"→ v ≡ (res_r\S*) →", text)[1]
                    said = names(part, at)
                elif unfolds and f"unfolding {unfolds}\n" not in text:
                    said = f"an `unfolding` line may name them: `{unfolds}`"
                elif label.endswith("-pair"):
                    said = None
                else:
                    self.asked.append(text)
                    said = None if text in self.fine else "no"
                if said is not None:
                    refused[key] = [said]
            return refused, None

        real = c.answer_lemma

        def answer_lemma(f, at, answer, *rest):
            text = real(f, at, answer, *rest)
            if passes(at, answer):
                self.fine.add(c.MARKS_NEEDED.sub(r"«\g<0>»", text))
            return text
        self.fine = set()
        with patch.object(c, "answer_lemma", answer_lemma):
            found, imports = c.nearby_pairs([f], {f.name: inputs}, {f.name: ("Unit", says, None)}, {f.name: list(heard)}, {f.name: list(tried)},
                                            lambda more: c.Lemmas("demo", [f], more), ask, **more)
        self.imports = imports
        return found[f.name][0] if found else None

    def test_two_answers_that_pass(self):
        f = self.function("f(x: u8) -> (u8, bool)")
        # grind names 7 for the first part. The contract leaves the second one open.
        pair = self.search(f, [{"x": 7}], lambda at, answer: answer["0"] == 7, lambda part, at: "the goal does not follow. Take `v` = `7`" if part == "res_r.0" else "no")
        self.assertEqual(pair, {"inputs": {"x": 7}, "r": {"0": 7, "1": "false"}, "s": {"0": 7, "1": "true"}})
        self.assertEqual(self.labels, ["parts", "nearby", "nearby-pair"])
        # One answer that passes is no pair, and then there's no third question.
        self.assertIsNone(self.search(f, [{"x": 7}], lambda at, answer: answer == {"0": 7, "1": "false"}, lambda part, at: "does not follow. Take `v` = `7`"))
        self.assertEqual(self.labels, ["parts", "nearby"])   # those beside it have all been asked
        self.assertIsNone(self.search(f, [{"x": 7}], lambda at, answer: False))
        self.assertEqual(self.labels, ["parts", "nearby"])

    def test_a_part_without_another_value(self):
        # A yes says that every answer has the plainest value there. If that goes for each part, there's nothing to look for.
        f = self.function("f(x: u8) -> (u8, bool)")
        self.assertIsNone(self.search(f, [{"x": 7}], lambda at, answer: True, lambda part, at: None))
        self.assertEqual((self.labels, self.asked), (["parts"], []))

    def test_a_value_that_grind_is_not_sure_of(self):
        f = self.function("f(x: u8) -> (u8, bool)")
        unsure = lambda part, at: "`grind` found no proof. It did not look into `room x`, at `v` = `9`" if part == "res_r.0" else "no"
        for right in (0, 9):   # it can be right, and the plainest value can be right
            self.assertEqual(self.search(f, [{"x": 7}], lambda at, answer: answer["0"] == right, unsure)["r"]["0"], right)

    def test_a_flag_that_goes_with_the_answer(self):
        # After an error the door is shut, so neither change alone passes. An answer that changes nothing else comes first.
        f = self.function("f(d: &mut Door, n: u8) -> Result<u8, Why>")
        at = {"d": {"key": 3, "open": "false"}, "n": 0}
        shut = lambda at, answer: answer["0"]["open"] == "true" and answer["1"][0] == "Err"
        pair = self.search(f, [at], shut, lambda part, at: "`grind` stopped at its own limit of 4000000 steps")
        self.assertEqual(pair, {"inputs": at, "r": {"0": {"key": 3, "open": "true"}, "1": ["Err", ["Long"]]}, "s": {"0": {"key": 3, "open": "true"}, "1": ["Err", ["Short"]]}})
        # Two results are easier to read than two values of something inside. And one answer that passes is enough to start from.
        once = lambda at, answer: answer in ({"0": {"key": 3, "open": "true"}, "1": ["Err", ["Long"]]}, {"0": {"key": 3, "open": "true"}, "1": ["Err", ["Shut"]]},
                                             {"0": {"key": 2, "open": "true"}, "1": ["Err", ["Long"]]})
        pair = self.search(f, [at] * 1, once, lambda part, at: "`grind` stopped at its own limit of 4000000 steps")
        self.assertEqual((pair["r"]["1"], pair["s"]["1"], self.labels), (["Err", ["Long"]], ["Err", ["Shut"]], ["parts", "nearby", "nearby-beside", "nearby-pair"]))
        # For the inputs at the edges, only the result changes.
        self.assertIsNone(self.search(f, [at], shut, lambda part, at: "no", only_result=True))
        self.assertFalse([text for text in self.asked if "new = (record { key = 3; open = true })" in text])

    def test_a_proof_that_has_to_look_inside(self):
        f = self.function("f(x: u8) -> u8")
        pair = self.search(f, [{"x": 7}], lambda at, answer: True, lambda part, at: "no", unfolds="Rattle.demo.specs.low")
        self.assertEqual((pair["r"], pair["s"], self.labels), (0, 1, ["parts", "nearby", "nearby-inside", "nearby-pair"]))
        self.search(f, [{"x": 7}], lambda at, answer: True, lambda part, at: "no", heard=["an `unfolding` line may name them: `Rattle.demo.specs.low`"], unfolds="Rattle.demo.specs.low")
        self.assertEqual(self.labels, ["parts", "nearby", "nearby-pair"])   # an earlier refusal said it already
        # Then the pairs from before get another chance.
        tried = [{"inputs": {"x": 9}, "r": 40, "s": 50}]
        pair = self.search(f, [{"x": 7}], lambda at, answer: at == {"x": 9}, lambda part, at: "no", tried=tried, unfolds="A.b", heard=["an `unfolding` line may name them: `A.b`"])
        self.assertEqual(pair, tried[0])

    def test_what_grind_has_to_hear(self):
        f = self.function("f(v: &mut Vec<u8>, s: &[u8])", "v.new ≡ v.old ++ s.now")
        self.search(f, [{"v": [], "s": []}], lambda at, answer: False, lambda part, at: "no", says="Path (List ℕ) res_r (in_v.old ++ in_s.now)")
        self.assertEqual(self.imports, ["from std.List use append-nil"])
        self.assertTrue(all(text.endswith("grind (append-nil))") for text in self.asked), self.asked[0])
        f = self.function("f(s: &[u8]) -> u8")
        self.search(f, [{"s": c.Long(0, 1000)}], lambda at, answer: False, lambda part, at: "no")
        self.assertEqual(self.imports, ["from native.List use length-replicate"])

    def test_a_list_that_antt_cuts_off(self):
        # AnTT prints about 200 characters of a list. What it printed goes in front, and then it's asked for the rest.
        f = self.function("f(x: u8) -> (Vec<u8>, bool)")
        asked, said = [], ["Take `v` = `251 ∷ 243 ∷\n   7 …`, `length res_r.0` = `5`", "Take `v` =\n `77 ∷ 1 ∷ 1 …`", "Take `v` = `12 ∷ []`"]

        def ask(lemmas, label):
            asked.append((label, [lemmas.texts[key] for _, _, key in lemmas.ranges]))
            return {("part", "f", (0, i)): ["the goal does not follow. " + said[len(asked) - 1]] for _, _, (_, _, (_, i)) in lemmas.ranges if i == 0}, None
        place, new_file = ("f", 0), lambda: c.Lemmas("demo", [f])
        found, only, broken = c.named_answers({place: (f, {"x": 3})}, {"f": [0, 1]}, new_file, ask, "parts", {"f": ""})
        self.assertEqual((found, only, broken), ({place: [{"0": [251, 243, 77, 1, 12], "1": "false"}] * 2}, set(), None))
        self.assertEqual([(label, len(texts)) for label, texts in asked], [("parts", 2), ("parts-2", 1), ("parts-3", 1)])
        self.assertIn(" → (v : List (ℕ)) → ".replace(" → (v", " (v"), asked[1][1][0])
        self.assertIn(" → ((251) ∷ (243) ∷ v) ≡ res_r.0 → v ≡ ([])\n", asked[1][1][0])
        self.assertIn(" → ((251) ∷ (243) ∷ (77) ∷ (1) ∷ v) ≡ res_r.0 → v ≡ ([])\n", asked[2][1][0])
        # It stops at some point, and a build that breaks off later doesn't spoil what the first one said.
        for stop, times in ((lambda *_: ({("part", "f", (0, 0)): ["does not follow. `v` = `1 ∷ 2 ∷ 3 …`"]}, None), 5), (None, 2)):
            asked.clear()

            def ask_again(lemmas, label):
                asked.append(label)
                return stop(lemmas, label) if stop else ({("part", "f", (0, 0)): ["does not follow. `v` = `1 ∷ 2 …`"]}, None) if len(asked) == 1 else ({}, "timeout")
            found, only, broken = c.named_answers({place: (f, {"x": 3})}, {"f": [0, 1]}, new_file, ask_again, "parts", {"f": ""})
            self.assertEqual((found, broken, len(asked)), ({place: [{"0": [], "1": "false"}] * 2}, None, times))
        for text, rust, items in (("`v` = `(record {a = 1; b = true}) ∷ record {a = 2; b", "Vec<(u8, bool)>", []), ("`v` = `Some 1 ∷ None ∷ So…`", "Vec<Option<u8>>", [["Some", 1], ["None"]]),
                                  ("`v` = `(1 ∷ 2 ∷ []) ∷ (3 ∷ 4 …`", "Vec<[u8; 2]>", [[1, 2]]), ("`v` = `1 ∷ []`", "Vec<u8>", []), ("`w` = `1 ∷ 2 …`", "Vec<u8>", []), ("`v` = `x ∷ 2 …`", "Vec<u8>", [])):
            self.assertEqual(c.cut_off(text, rust), items)

    def test_the_last_look_for_an_answer(self):
        # Everywhere else AnTT cuts off what a cipher gives for a long input, and so nothing else finds an answer there.
        f = self.function("f(x: u8) -> Vec<u8>")
        f.gives_result = f.total = True
        right, labels = list(range(100, 165)), []

        def ask(lemmas, label):
            labels.append(label)
            refused = {}
            for _, _, key in lemmas.ranges:
                text = lemmas.texts[key]
                if key[0] == "part":
                    front = text.count(") ∷ ")
                    rest = right[front:]
                    refused[key] = ["does not follow. Take `v` = `" + " ∷ ".join(map(str, rest[:40])) + (" …`" if len(rest) > 40 else " ∷ []`")]
                elif c.Ty("Vec<u8>").literal(right) not in text:
                    refused[key] = ["no"]
            return refused, None
        shapes = {"f": ("Unit", "res_r ≡ cipher in_x", None)}
        place = ("f", 0)
        found, broken, every, *_ = c.settle_inputs({place: (f, {"x": 3}, True)}, {"f": ""}, {place: []}, shapes, lambda: c.Lemmas("demo", [f]), ask, ask=ask)
        self.assertEqual((broken, found[place]["result"], labels[-3:]), (None, right, ["answer-h", "answer-h-2", "answer-i"]))
        self.assertEqual(found[place]["key"][0], "answer")
        # Without the time for it, the rest stays as it was.
        busy = lambda lemmas, label: ({}, "timeout")
        found, broken, *_, late = c.settle_inputs({place: (f, {"x": 3}, True)}, {"f": ""}, {place: []}, shapes, lambda: c.Lemmas("demo", [f]), ask, ask=busy)
        self.assertEqual((found, broken, late), ({}, None, {"f"}))   # and the report says why
        fails = lambda lemmas, label: ({}, "build")
        *_, late = c.settle_inputs({place: (f, {"x": 3}, True)}, {"f": ""}, {place: []}, shapes, lambda: c.Lemmas("demo", [f]), ask, ask=fails)
        self.assertEqual(late, set())   # there the time wasn't up

    def test_the_last_look_at_many_inputs(self):
        # Twelve inputs at a time. An answer that's found is tried at the others first, and one input without any ends it.
        f = self.function("f(x: u8) -> Vec<u8>")
        shapes, right = {"f": ("Unit", "res_r ≡ cipher in_x", None)}, lambda x: [9, 9] if x % 7 else [x, 8]

        def look(has_answer):
            labels = []

            def ask(lemmas, label):
                refused = {}
                labels.append((label, len(lemmas.ranges)))
                for _, _, key in lemmas.ranges:
                    text = lemmas.texts[key]
                    x = int(re.search(r"f-ensures ct cc \(?(\d+)", text)[1])
                    if key[0] == "part":
                        refused[key] = ["does not follow. Take `v` = `" + " ∷ ".join(map(str, right(x))) + " ∷ []`"] if has_answer(x) else ["no"]
                    elif not has_answer(x) or c.Ty("Vec<u8>").literal(right(x)) not in text:
                        refused[key] = ["no"]
                return refused, None
            places = {("f", x): (f, {"x": x}, x == 0) for x in range(30)}
            found, broken, *_, late = c.settle_inputs(places, {"f": ""}, {place: [] for place in places}, shapes, lambda: c.Lemmas("demo", [f]),
                                                  lambda lemmas, label: ({key: ["no"] for _, _, key in lemmas.ranges}, None), ask=ask)
            self.assertEqual((broken, late), (None, set()))
            return places, found, labels
        places, found, labels = look(lambda x: True)
        self.assertEqual({place: found[place]["result"] for place in places}, {place: right(at["x"]) for place, (_, at, _) in places.items()})
        names = {re.search(r"^pub (\S+)", a["lemma"], re.M)[1] for a in found.values()}
        self.assertEqual(len(names), len(places))   # they all end up in one file
        self.assertEqual([label for label, _ in labels], ["answer-h", "answer-i", "answer-j", "answer-h2", "answer-i2"])
        self.assertEqual(labels[2][1], (len(places) - 12) * 3)   # 0, 7 and the rest have three answers
        self.assertEqual(labels[3][1], 3)   # only 14, 21 and 28 are left
        _, found, labels = look(lambda x: x != 5)
        self.assertEqual(([label for label, _ in labels], len(found)), (["answer-h", "answer-i"], 11))

    def test_the_edges_of_a_contract(self):
        f = self.function("f(k: Kind, pad: usize, data: &[u8], on: bool) -> u8", "2 ^ 14 + 1 < length data.now + 1 + pad → result ≡ 0")
        found = c.edge_inputs(f, f.clauses_text)
        plain = {"k": ["A"], "pad": 0, "data": [], "on": "false"}
        self.assertEqual(found[:2], [dict(plain, pad=16385), dict(plain, pad=16384)])
        for more in (dict(pad=16385), dict(data=c.Long(0, 16385)), dict(k=["C"], pad=16385), dict(k=["B", 0], data=c.Long(0, 16385)), dict(on="true", pad=16385)):
            self.assertIn(dict(plain, **more), found)
        self.assertLessEqual(len(found), 48)
        self.assertEqual(c.edge_inputs(self.function("f(x: u8) -> u8", "300 < x"), "300 < x"), [])   # no u8 is that big
        self.assertEqual(c.edge_inputs(self.function("f(x: &[u8; 4]) -> u8", "90 < 2"), "90 < 2"), [])
        text = c.edge_inputs(self.function("f(x: &str) -> u8", "length x.now < 5"), "length x.now < 5")
        self.assertEqual(text, [{"x": [97] * 6}, {"x": [97] * 5}])
        inside = c.edge_inputs(self.function("f(x: Option<&[u8]>) -> u8", "length w.now ≤ 1000"), "length w.now ≤ 1000")
        self.assertEqual(inside, [{"x": ["Some", c.Long(0, 1001)]}, {"x": ["Some", c.Long(0, 1000)]}])
        below = c.edge_inputs(self.function("f(x: i32) -> u8", "x < 1000"), "x < 1000")
        self.assertEqual(below, [{"x": ["pos", 1001]}, {"x": ["pos", 1000]}])

    def test_no_computer_has_room(self):
        f = self.function("f(x: &[u8], y: Option<&[u64]>) -> u8")
        for ty, value, big in (("&[u8]", c.Long(0, 2 ** 56), False), ("&[u8]", c.Long(0, 2 ** 56 + 1), True), ("&[u64]", c.Long(0, 2 ** 53 + 1), True),
                               ("&[()]", c.Long([], 2 ** 62), False), ("Option<&[u8]>", ["Some", c.Long(0, 2 ** 61)], True), ("Option<&[u8]>", ["None"], False),
                               ("(u8, &[u8])", {"0": 1, "1": c.Long(0, 2 ** 61)}, True), ("&[[u8; 128]]", c.Long([0] * 128, 2 ** 49 + 1), True), ("&[u8]", [0] * 90, False)):
            with self.subTest(ty=ty, value=c.shown(ty, value)):
                self.assertEqual(c.too_big(ty, value, 64), big)
        said = {"verdict": "loose", "counterexample": {"inputs": {"x": "[0; 2305843009213693952]"}, "r": 1, "s": 0}, "too_big": True}
        self.assertEqual(c.detail_of(said), "x=[0; 2305843009213693952] → both 1 and 0 pass; no computer has room for that input")

    def test_changes_take_turns(self):
        self.function("f(d: Door) -> u8")
        self.assertEqual(c.changes("Door", {"key": 3, "open": "false"}), [{"key": 4, "open": "false"}, {"key": 3, "open": "true"}, {"key": 2, "open": "false"}])
        parts = [(["key"], "u8"), (["open"], "bool")]
        self.assertEqual(c.close_answers({"key": 0, "open": "false"}, parts), [
            {"key": 0, "open": "false"}, {"key": 0, "open": "true"}, {"key": 1, "open": "false"}, {"key": 0, "open": "true"}])
        # Another case first, then two of them at once, then all the rest.
        parts, answer = [(["n"], "u8"), (["on"], "bool"), (["said"], "Result<u8, Why>"), (["next"], "Option<u8>")], {"n": 0, "on": "false", "said": ["Ok", 5], "next": ["None"]}
        found = c.close_answers(answer, parts)
        on, err, some = {"on": "true"}, {"said": ["Err", ["Long"]]}, {"next": ["Some", 0]}
        self.assertEqual(found[:8], [answer, *(dict(answer, **more) for more in (on, err, some, dict(on, **err), dict(on, **some), dict(err, **some), {"n": 1}))])
        for more in ({"said": ["Ok", 6]}, {"said": ["Err", ["Short"]]}, {"said": ["Err", ["Shut"]]}, {"next": ["Some", 1]}):
            self.assertIn(dict(answer, **more), found)

    def test_large_kit_rounds_check_each_lemma_and_stop_on_timeout(self):
        seen = []
        def build(copy, target, timeout):
            text = (copy / "proofs/Couplet.antt").read_text()
            seen.append(re.findall(r"^pub trial(\d+)", text, re.M))
            if len(seen) == 2 and stop:
                return False, "TIMEOUT", 1
            return False, errors(text, "pub trial"), 1

        lemmas = c.Lemmas("demo", [])
        for i in range(220):
            lemmas.add(("impossible", "f", i), f"pub trial{i} : ⊥")
        for stop in (False, True):
            seen.clear()
            with tempfile.TemporaryDirectory() as folder, patch.object(c, "build", build), patch.object(c, "KIT_COPIES", {Path(folder)}):
                (Path(folder) / "proofs").mkdir()
                _, collect = c.asker(Path(folder), "demo", lambda _: None)
                failed, broken = collect(lemmas, "check")
            if stop:
                self.assertEqual((broken, len(seen)), ("timeout", 2))
            else:
                self.assertIsNone(broken)
                self.assertEqual(set(failed), set(lemmas.texts))
                self.assertEqual([len(batch) for batch in seen], [74, 74, 72])
                self.assertEqual([int(n) for batch in seen for n in batch], list(range(220)))

    def test_a_bonus_leaves_time_for_the_rest(self):
        clock, builds = [1000.0], []

        def build(copy, target, timeout):
            builds.append(timeout)
            clock[0] += 50
            return False, " --> Couplet.antt:1:1\n", 50
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "build", build), patch.object(c.time, "time", lambda: clock[0]):
            (Path(folder) / "proofs").mkdir()
            run, collect = c.asker(Path(folder), "demo", lambda text: None)
            lemmas = SimpleNamespace(text="", ranges=[1], key_at=lambda line: None)
            for _ in range(2):
                self.assertEqual(collect(lemmas, "check"), ({}, "build"))
            clock[0] += 1
            self.assertEqual(collect(lemmas, "parts", bonus=10), ({}, "timeout"))   # 499 s are left, and a build usually takes 50
            self.assertEqual((len(builds), builds[0], builds[1]), (2, c.CRATE_LIMIT, c.CRATE_LIMIT - 50))
            self.assertEqual(collect(lemmas, "answer-h", bonus=4), ({}, "build"))   # near the end, less has to follow
            self.assertAlmostEqual(builds[2], 0.3 * (c.CRATE_LIMIT - 101))
            clock[0] = 1000 + c.CRATE_LIMIT - 201
            self.assertEqual(collect(lemmas, "answer-h", bonus=4), ({}, "build"))
            self.assertEqual(collect(lemmas, "answer-h", bonus=4), ({}, "timeout"))

    def test_one_slow_retry_does_not_cancel_the_search(self):
        times = [45, 36, 89, 28, 15, 15, 14]
        clock = [0]
        def build(copy, target, timeout):
            seconds = times.pop(0) if times else 15
            clock[0] += seconds
            return True, "", seconds

        with tempfile.TemporaryDirectory() as folder, patch.object(c, "build", build), patch.object(c.time, "time", lambda: clock[0]):
            (Path(folder) / "proofs").mkdir()
            _, collect = c.asker(Path(folder), "demo", lambda _: None)
            lemmas = c.Lemmas("demo", [])
            while times:
                collect(lemmas, "check")
            # 343 seconds remain after parts. Ten median builds need 280, ten average builds need 346.
            collect(lemmas, "parts", bonus=10)
            self.assertEqual(collect(lemmas, "nearby", bonus=10), ({}, None))
            clock[0] = c.CRATE_LIMIT - 279
            self.assertEqual(collect(lemmas, "edge", bonus=10), ({}, "timeout"))

    def test_quick_questions_do_not_count_as_usual(self):
        clock, took = [1000.0], [80, 5, 5, 5, 5]

        def build(copy, target, timeout):
            secs = took.pop(0)
            clock[0] += secs
            return False, " --> Couplet.antt:1:1\n", secs
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "build", build), patch.object(c.time, "time", lambda: clock[0]):
            (Path(folder) / "proofs").mkdir()
            run, collect = c.asker(Path(folder), "demo", lambda text: None)
            lemmas = SimpleNamespace(text="", ranges=[1], key_at=lambda line: None)
            collect(lemmas, "check")
            for _ in range(4):
                collect(lemmas, "parts", bonus=6)
            self.assertEqual(took, [])   # 500 s left at the last one
            clock[0] = 1000 + c.CRATE_LIMIT - 479
            self.assertEqual(collect(lemmas, "parts", bonus=6), ({}, "timeout"))   # 6 * 80, not 6 * 20


class TimeIsUp(unittest.TestCase):
    """When the time for a crate is up, the functions that are done keep their verdicts. Only the others become DRAFT."""

    SOURCE = "".join(f"pub fn {name}(x: u8) -> u8 ensures {{ {says} }} {{ x }}\n" for name, says in (
        ("never", "result < 0"), ("loose", "result ≤ x"), ("same", "result ≡ x"), ("deep", "result ≡ specs.small x"), ("slow", "result ≡ x")))

    def check(self, limit, broken=None, stuck=None, **more):
        """A crate where every build takes 100 seconds. `never` is done after the second build, `loose` after the third, `same` after the
        fourth, `deep` after the fifth and `slow` after the eighth. The build that begins at `broken` finds the crate's own proofs wrong,
        and AnTT can't settle `stuck` at all. Gives the report's entries, and when each build began."""
        clock, begun = [0], []

        def refusal(kind, name):
            if kind.startswith(("vacuous", "confirm", "impossible", "unique")):
                return None if name != stuck and kind.rstrip("0123456789") == {"never": "impossible", "loose": "confirm"}.get(name, "unique") else "refused"
            if name == "deep" and re.fullmatch(r"(every|direct|formula|alone\d+)a", kind):   # AnTT has to look inside a spec to tell
                return "write the line `unfolding specs.small` under the signature"
            return "refused" if kind.startswith("refused") or name == "slow" and not re.fullmatch(r"answer[de]\d+", kind) else None

        def build(copy, target, timeout=None):
            text = (copy / "proofs/Couplet.antt").read_text()
            if timeout is None:   # one of the two bodies of `loose`
                return True, "", 100
            begun.append(clock[0])
            clock[0] += min(timeout, 100)
            if timeout < 100:
                return False, f"TIMEOUT after {timeout} s\n", timeout
            if "couplet-probe" in text:
                return False, errors(text, "couplet-probe").replace("refused", "computed as far as they go, the two types are `⊥` (expected) and `Unit` (found)"), 100
            if begun[-1] == broken:
                return False, "error: refused\n --> Lib.antt:1:1\nfound 1 error", 100
            said = [f"error: {why}\n --> Couplet.antt:{n}:1\n" for n, line in enumerate(text.splitlines(), 1)
                    if (lemma := re.match(r"pub couplet-(\S+)-(\w+)", line)) and (why := refusal(*lemma.groups()))]
            return not said, "".join(said) + f"found {len(said)} errors" * bool(said), 100

        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            (root / "demo/src").mkdir(parents=True)
            (root / "demo/BUILD.bazel").write_text(build_file("rattle_library", "demo"))
            (root / "demo/src/lib.rt").write_text(self.SOURCE)
            with patch.object(c, "ROOT", root), patch.object(c, "WORK", root / "work"), patch.object(c, "EVIDENCE", root / "evidence"), \
                    patch.object(c, "build", build), patch.object(c, "CRATE_LIMIT", limit), patch.object(c.time, "time", lambda: clock[0]):
                self.report = c.check_crate(root / "demo", log=lambda _: None, **more)
                c.apply_ledger(self.report, more.get("ledger", {}))
        return {entry["function"]: entry for entry in self.report["functions"]}, begun

    def test_what_is_done_keeps_its_verdict(self):
        full, begun = self.check(10000)
        self.assertEqual({name: entry["verdict"] for name, entry in full.items()},
                         {"never": "impossible", "loose": "loose", "same": "tight", "deep": "tight", "slow": "tight"})
        self.assertEqual(len(begun), 9)   # the last one confirms all five
        done_after = {"never": 200, "loose": 300, "same": 400, "deep": 500, "slow": 800}
        for limit in range(50, 1000, 50):
            with self.subTest(limit=limit):
                entries, begun = self.check(limit)
                for name, entry in entries.items():
                    if limit >= done_after[name]:
                        self.assertEqual(entry, full[name])
                    else:   # `deep` has a result at every input tried by then. But AnTT hasn't said yet whether the others have one
                        self.assertEqual([entry.get(key) for key in ("verdict", "reason", "why")],
                                         ["unknown", "timeout", f"over the {limit // 60} minute limit for one crate"])
                late = [begin for begin in begun if begin >= limit]
                self.assertLessEqual(len(late), limit >= 200, late)   # no question starts after that, only the build that confirms what's done

    def test_a_broken_build_leaves_its_questions_open(self):
        full, _ = self.check(10000)
        entries, begun = self.check(10000, broken=400)   # there AnTT would say whether every input of `deep` has a result
        self.assertEqual(len(begun), 6)
        for name in ("never", "loose", "same"):
            self.assertEqual(entries[name], full[name])
        for name in ("deep", "slow"):
            self.assertEqual([entries[name].get(key) for key in ("verdict", "reason", "why")],
                             ["unknown", "build", "the build that looks for a result that passes failed"])

    def test_what_needs_no_more_answers_is_done(self):
        functions = c.read_functions("".join(f"pub fn {name}(x: u8) -> u8 ensures {{ result ≡ x }} {{ x }}\n" for name in ("shown", "proved", "open")))
        names = [f.name for f in functions]
        places = {(f.name, k): (f, {"x": k}, k == 0) for f in functions for k in (0, 1)}

        def run_all(lemmas, label):
            """AnTT proves that `shown` and `proved` have a result for every input. It names one at x = 0 only for `shown`. Then a build breaks."""
            if label == "answer-b":
                return {}, "build"
            return {key: ["no"] for _, _, key in lemmas.ranges if key[1] == "open" or key[:2] == ("answer", "proved")
                    or key[1] == "shown" and "ct cc (1)" in lemmas.texts[key]}, None
        found, broken, every, _, late = c.settle_inputs(places, dict.fromkeys(names, ""), {place: [] for place in places},
                                                        dict.fromkeys(names, ("Unit", "res_r ≡ specs.small in_x", None)),
                                                        lambda: c.Lemmas("demo", functions), run_all)
        self.assertEqual((broken, sorted(every), ("shown", 0) in found, ("shown", 1) in found), ("build", ["proved", "shown"], True, False))
        self.assertEqual(late, {"open"})

    def test_a_last_look_without_time_takes_no_verdict(self):
        full, real = self.check(10000)[0], c.settle_inputs
        with patch.object(c, "settle_inputs", lambda *args, **more: (*real(*args, **more)[:4], {"same"})):   # no build broke
            self.assertEqual(self.check(10000)[0]["same"], full["same"])

    def test_no_time_for_a_longer_look_is_said_only_then(self):
        pairs = c.plain_pairs
        with patch.object(c, "plain_pairs", lambda f, *more: [] if f.name == "slow" else pairs(f, *more)), \
                patch.object(c, "searched_counterexamples", return_value=[]), patch.object(c, "nearby_pairs", return_value=({}, [])):
            for limit, says in ((10000, False), (250, True)):   # at 250 the build that confirms `loose` is cut off
                entry = self.check(limit, stuck="slow")[0]["slow"]
                self.assertEqual((entry["reason"], entry["why"].endswith("; no time was left for a longer look")), ("undecided", says), entry)

    def test_what_confirms_a_verdict_may_come_after_the_limit(self):
        full, _ = self.check(10000)
        ledger = {"demo:loose": {"reason": "on purpose", "hash": full["loose"]["hash"], "keep": "min result x"}}
        for limit, verdict, why in ((10000, "accepted", None), (400, "accepted", None), (300, "loose", "over the 5 minute limit for one crate")):
            with self.subTest(limit=limit):   # its kept part takes three builds after the one that confirms all verdicts
                entry = self.check(limit, ledger=ledger)[0]["loose"]
                self.assertEqual((entry["verdict"], entry.get("keep_error")), (verdict, why))
        for limit, uniqueness, why in ((10000, "proved", None), (500, "proved", None), (450, "unknown", "over the 7 minute limit for one crate")):
            with self.subTest(limit=limit):   # one build asks about the clause, and one confirms the answer
                self.check(limit, only="loose", clause="result ≡ x")
                self.assertEqual((self.report["proposal"]["uniqueness"], self.report["proposal"].get("why")), (uniqueness, why))
        for limit, why in ((10000, None), (600, None), (550, "over the 9 minute limit for one crate")):
            with self.subTest(limit=limit):   # `couplet read` asks twice, and one build confirms what its card says
                reading = self.check(limit, only="loose", wanted={})[0]["loose"]["reading"]
                self.assertEqual((reading.get("why"), bool(reading["inputs"])), (why, not why))
        with patch.object(c, "probe_is_full", return_value=False):   # AnTT cut every contract short, so one more build reads them in full
            self.assertEqual([begin for begin in self.check(500)[1] if begin >= 500], [500, 600])

    def test_only_the_last_builds_come_on_top(self):
        clock, given, said = [0], [], []

        def build(copy, target, timeout):
            given.append(timeout)
            clock[0] += min(timeout, 70)
            return timeout >= 70, "" if timeout >= 70 else "TIMEOUT", min(timeout, 70)
        with tempfile.TemporaryDirectory() as folder, patch.object(c, "build", build), patch.object(c.time, "time", lambda: clock[0]), \
                patch.object(c, "CRATE_LIMIT", 100):
            (Path(folder) / "proofs").mkdir()
            run, collect = c.asker(Path(folder), "demo", said.append)
            lemmas = c.Lemmas("demo", [])
            self.assertEqual([collect(lemmas, label) for label in ("check", "confirm", "answer-a")], [({}, None), ({}, "timeout"), ({}, "timeout")])
            self.assertFalse(run(lemmas, "probe")[0])
            self.assertEqual(given, [100, 30])   # the third and the fourth never start
            self.assertEqual((run(lemmas, "final", last=True)[0], collect(lemmas, "full", last=True)), (True, ({}, "timeout")))
            self.assertEqual(given[2:], [100, 30])   # together they get as much time again
            self.assertEqual(said, ["  check: ok in 70 s", "  confirm: cut off after 30 s", "  answer-a: no time left", "  probe: no time left", "  final: ok in 70 s", "  full: cut off after 30 s"])
            self.assertTrue((Path(folder) / "couplet-answer-a.log").read_text().startswith("TIMEOUT"))


class SecondBody(unittest.TestCase):
    """The other way to show both answers in Rust: a second function with the same contract, for crates with proofs of their own."""

    SOURCE = ("struct T { n: u8 }\nimpl T {\n    /// It adds.\n    #[total]\n    #[no_mangle]\n    #[inline]\n    pub fn add(&mut self, x: &[u8]) -> u8\n        ensures { self.new.n ≡ self.old.n }\n"
              "    { helper(); 7 }\n    fn next(self) {}\n}\n")
    CEX = {"inputs": {"self": {"n": 2}, "x": [1]}, "r": {"0": {"n": 2}, "1": 7}, "s": {"0": {"n": 2}, "1": 8}}

    def setUp(self):
        self.f = c.read_functions(self.SOURCE)[0]
        self.f.file = Path("lib.rt")

    def test_the_second_function(self):
        text, name = c.second_function(self.SOURCE, self.f, self.CEX, "s")
        self.assertEqual(name, "impl-T-add".replace("add", "couplet_add") if self.f.cname == "impl-T-add" else self.f.cname.replace("add", "couplet_add"))
        self.assertIn("{ helper(); 7 }\n", text)   # the first one stays as it is
        second = text[text.index("{ helper(); 7 }"):]
        self.assertIn("#[total]", second)
        self.assertNotIn("no_mangle", second)   # two functions can't share that name
        self.assertIn("pub fn couplet_add(&mut self, x: &[u8]) -> u8\n        ensures { self.new.n ≡ self.old.n }", second)
        self.assertIn("return 8;", second)
        self.assertIn(" Self::add(self, x) }\n", second)
        self.assertTrue(text.endswith("\n    fn next(self) {}\n}\n"))
        self.assertEqual(c.second_function(self.SOURCE, self.f, self.CEX, "s", "couplet__")[1], name.replace("couplet_", "couplet__"))
        for odd in ({"unnamed": ["_"]}, {"levels": 1}):
            with patch.multiple(self.f, **odd):
                self.assertEqual(c.second_function(self.SOURCE, self.f, self.CEX, "s"), (self.SOURCE, None))

    def test_no_name_hides_another(self):
        # A pattern's name hides a parameter with the same name. Then the body would ask one list to be two different ones, and never return the answer.
        source = "pub fn shadow(couplet_0: Vec<u8>, v: Option<Vec<u8>>, shadow: u8) -> u8 ensures { ⊤ } { 0 }"
        f, = c.read_functions(source)
        f.file, start = Path("lib.rt"), c.unused_start(source)
        cex = {"inputs": {"couplet_0": [0], "v": ["Some", []], "shadow": 0}, "r": 0, "s": 1}
        self.assertEqual((start, c.unused_start("fn f() {}"), c.unused_start("fn couplet_f(couplet__0: u8)")), ("couplet__", "couplet_", "couplet___"))
        self.assertIn("if let Some(couplet__0) = &v { if let [] = couplet__0.as_slice() { if let [0] = (&couplet_0).as_slice()", c.witness_body(f, cex, "s", start))
        text, name = c.second_function(source, f, cex, "s", start)
        self.assertEqual(name, "couplet__shadow")
        self.assertIn(" self::shadow(couplet_0, v, shadow) }", text)

    def test_what_it_still_has_to_prove(self):
        said = "\n".join(f"from Rattle.demo.crate.needs use {name}-goal" for name in ("T-couplet_add-ensures-1", "T-couplet_add-ensures-1", "T-add-ensures-1", "T-couplet_add-panic"))
        plain, told = c.second_proofs(said, "demo", "T-couplet_add", self.f, self.CEX, "Rattle.demo.specs.low")
        for proof in (plain, told):
            self.assertEqual(re.findall(r"^pub (\S+)", proof, re.M), ["T-couplet_add-ensures-1", "T-couplet_add-panic"])
            self.assertIn("\nunfolding replicate Rattle.demo.specs.low\n", proof)
        self.assertIn(" known = first_of (grind_qf, grind (append-nil))\n", plain)
        # Rattle takes no `let` inside `first_of`, so it has to stand in front.
        self.assertIn(" known = let l0 : known.args.x.now ≡ (1 ∷ []) = grind in first_of (grind_qf, grind (append-nil, l0))\n", told)
        long = dict(self.CEX, inputs={"self": {"n": 2}, "x": c.Long(0, 1000)})
        self.assertIn("let l0 : length known.args.x.now ≡ (1000) = grind in ", c.second_proofs(said, "demo", "T-couplet_add", self.f, long)[1])
        self.assertEqual(c.second_proofs("no goals", "demo", "T-couplet_add", self.f, self.CEX), [])

    def test_every_goal_that_is_open(self):
        # Rattle lists each goal, but it writes a ready answer only for the first one.
        said = """error: `couplet_f` has goals that proofs/ doesn't answer
  --> src/lib.rt:26:1
      if-x-eq0 : { is : args.x ≡ 0; }
    goal returns-then-x-eq0, line 28 : ⟦x ≤ result⟧ where x = args.x, result = 1
      f : { result : ℕ; ensures : { value : ⟦x ≤ result⟧ where x = args.x, result = f.result; }; }
    goal returns, line 28 : ⟦x ≤ result⟧ where x = args.x, result = f.result
      from Rattle.demo.crate.needs use couplet_f-returns-then-x-eq0-goal
      pub couplet_f-returns-then-x-eq0 {𝓁} : couplet_f-returns-then-x-eq0-goal {𝓁}

error: `f` has goals that its tactic doesn't prove
    goal returns-clause-two, line 9 : ⟦x ≤ result⟧ where x = args.x, result = 1
      from Rattle.demo.crate.needs use f-returns-clause-two-goal
"""
        self.assertEqual(c.open_goals(said, "couplet_f"), ["couplet_f-returns", "couplet_f-returns-then-x-eq0"])
        self.assertEqual(c.open_goals(said, "f"), ["f-returns-clause-two"])
        self.assertEqual(c.open_goals(said, "x"), [])
        for proof in c.second_proofs(said, "demo", "couplet_f", self.f, self.CEX):
            self.assertEqual(re.findall(r"^pub (\S+)", proof, re.M), ["couplet_f-returns", "couplet_f-returns-then-x-eq0"])
            self.assertLess(proof.rindex("\nfrom "), proof.index("\npub "))

    def test_which_way_goes_first(self):
        crate = c.HERE / "cases/bigger_weak"
        f, = c.read_crate(crate, crate / "src/lib.rt")
        cex = {"inputs": {"x": 0, "y": 0}, "r": 0, "s": 1}
        for by_hand, accepted, ways in ((False, "return", ["return", "return"]), (False, "second", ["return", "second", "second"]), (True, "second", ["second", "second"]),
                                        (True, "return", ["second", "return", "return"]), (False, "none", ["return", "second", "return", "second"])):
            with self.subTest(by_hand=by_hand, accepted=accepted), tempfile.TemporaryDirectory() as folder:
                tries = []

                def make_copy(crate_dir, suffix=""):
                    copy = Path(folder) / f"copy{suffix}"
                    shutil.copytree(crate_dir, copy)
                    (copy / "proofs").mkdir(exist_ok=True)
                    (copy / "proofs/Lib.antt").write_text("pub bigger-ensures-1 = grind\n" if by_hand else "")
                    return copy

                def build(copy, target, timeout=0):
                    tries.append("second" if "fn couplet_bigger" in (copy / "src/lib.rt").read_text() else "return")
                    return tries[-1] == accepted, "refused", 1
                with patch.object(c, "make_copy", make_copy), patch.object(c, "build", build), patch.object(c, "EVIDENCE", Path(folder) / "evidence"):
                    bodies = c.build_witness(crate, "bigger_weak", crate / "src/lib.rt", f, cex, lambda text: None)
                self.assertEqual((tries, set(bodies.values())), (ways, {"refused" if accepted == "none" else "accepted"}))

    def test_the_next_proof_if_one_is_refused(self):
        crate = c.HERE / "cases/own_proofs"
        f, = (f for f in c.read_crate(crate, crate / "src/lib.rt") if f.name == "same")
        cex, open_goal = {"inputs": {"a": [0, 0], "b": [0, 0]}, "r": "true", "s": "false"}, "error: `couplet_same` has goals that proofs/ doesn't answer\n    goal returns, line 30 : ⊤\n"
        for needs, builds in (("", 1), ("first_of", 2), ("let l0", 3), ("never", 3)):
            with self.subTest(needs=needs), tempfile.TemporaryDirectory() as folder:
                proofs = []

                def make_copy(crate_dir, suffix=""):
                    return Path(shutil.copytree(crate_dir, Path(folder) / f"copy{suffix}"))

                def build(copy, target, timeout=0):
                    proofs.append((copy / "proofs/Couplet.antt").read_text())
                    return needs in proofs[-1], open_goal, 1
                with patch.object(c, "make_copy", make_copy), patch.object(c, "build", build), patch.object(c, "EVIDENCE", Path(folder) / "evidence"):
                    bodies = c.build_witness(crate, "own_proofs", crate / "src/lib.rt", f, cex, lambda text: None)
                    kept = sorted(p.name for p in c.EVIDENCE.glob("*.antt"))
                self.assertEqual(bodies, dict.fromkeys(["true", "false"], "refused" if needs == "never" else "accepted"))
                # It starts with no proof of its own, and what it tells Rattle about the lists comes last.
                self.assertEqual([("first_of" in p, "let l0" in p) for p in proofs[:builds]], [(False, False), (True, False), (True, True)][:builds])
                self.assertEqual(len(kept), 2 if needs in ("first_of", "let l0") else 0)
