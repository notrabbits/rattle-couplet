#!/bin/bash
# Runs every case and example, then the CLI tests. Fails if any verdict differs from tests/expected.txt.
# Run from anywhere: tests/run.sh
set -u
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
export COUPLET_LEDGER=$tmp/ledger.json   # an empty ledger, so nothing is FREE VERSE by accident
crates=$(grep -v '^#' tests/expected.txt | cut -d' ' -f1 | sort -u)
echo "Checking $(echo "$crates" | wc -l) crates..."
./couplet check --json --no-fail $crates 2> $tmp/log > $tmp/out.json || { echo "FAIL  couplet check stopped:"; tail -3 $tmp/log; exit 1; }
python3 - "$tmp/out.json" <<'PY'
import json, sys
from pathlib import Path
here = Path.cwd().resolve()                        # Couplet's folder
prefix = str(here.relative_to(here.parent.parent)) + "/"   # e.g. playground/couplet/
got = {}
report = json.load(open(sys.argv[1]))
assert report["schema_version"] == 1 and report["version"]
assert report["exit_code"] == 0   # --no-fail
assert report["crates"] == json.loads(Path("work/last_run.json").read_text())
for r in report["crates"]:
    crate = r["crate"].removeprefix(prefix)        # playground/couplet/cases/x -> cases/x
    for e in r["functions"]:
        verdict = e["verdict"]
        got[(crate, e["function"])] = verdict
        assert e["name"], e
        if verdict == "unknown":
            if (crate, e["function"]) in [("cases/slices", "long_prefix"), ("cases/always_true", "sealed"), ("cases/always_true", "unseen")]:
                assert r["final_build"] == "passed" and e["reason"] == "undecided" and e["why"], e
            elif crate == "cases/no_input":
                assert r["final_build"] == "passed" and e["reason"] == "no_input" and e["allowed_input"] is None, e
            elif crate in ("cases/no_answer", "cases/sometimes", "cases/both_widths", "cases/needs_unfolding"):
                at = {"shut": {"x": 0}, "sealed": {"x": 0}, "under": {"x": 255}, "jump": {"x": 1}, "eightfold": {"index": 4294967295}}
                assert r["final_build"] == "passed" and e["reason"] == "no_answer" and e["example"] == at[e["function"]], e
            else:
                assert e["reason"] == "unsupported" and e["why"], e
            continue
        assert r["final_build"] == "passed" and e["strategy"], e
        assert e["contract"] and e["hash"].startswith("full2-") and len(e["hash"]) == 38 and e["strategies"], e
        if verdict == "loose":
            c = e["counterexample"]
            assert "inputs" in c and c["r"] != c["s"] and e["existence"].endswith("not refuted at sample inputs"), e
            if e["function"] == "prefix_size":
                assert c["inputs"]["bytes"] == [0] and {c["r"], c["s"]} == {0, 1}, e
            if e["function"] == "shorter":
                assert c == {"inputs": {"bytes": [0]}, "r": [], "s": [0]}, e
            if e["function"] == "up_to_three":
                assert c == {"inputs": {"s": [0, 0, 0]}, "r": [], "s": [0]}, e
            if e["function"] == "less_than_two":
                assert len(c["inputs"]["s"]) >= 2 and c["s"] == c["inputs"]["s"][:1], e
            if e["function"] == "marker_size":
                assert c["inputs"]["s"][:2] == [1, 0], e
            if crate == "cases/always_true":   # omega can't read these contracts, so it names no pair
                assert e["strategy"] == "sample inputs, confirmed by grind", e
            if e["function"] in ("middle", "middle_answer"):
                assert 5 <= c["inputs"]["x"] <= 10, e
            if crate == "cases/sort2_weak":
                assert set(c["r"]) == set(c["s"]) == {"lo", "hi"}, e
            assert sorted(e["witness"].values()) == ["accepted", "accepted"], e
        if crate == "cases/no_input" and verdict == "tight":
            at = e["allowed_input"]
            assert at == {"five": {"x": 5}, "square_nine": {"x": 3}}.get(e["function"], at) and at, e
            assert e["answer"]["result"] == 7, e
        if crate == "cases/no_answer" and verdict == "tight":
            assert e["answer"]["result"] == e["answer"]["inputs"]["x"], e
        if verdict == "tight":
            assert e["answer"] and "a result confirmed at every allowed input tried" in e["existence"], e
        if verdict == "impossible":
            assert e["why"], e
want = {}
for line in open("tests/expected.txt"):
    if line.strip() and not line.startswith("#"):
        crate, fn, verdict = line.split()
        want[(crate, fn)] = verdict
bad = 0
for key in sorted(want):
    if got.get(key) != want[key]:
        print(f"FAIL  {key[0]}::{key[1]}: expected {want[key]}, got {got.get(key, 'nothing')}")
        bad += 1
for key in sorted(set(got) - set(want)):
    print(f"FAIL  {key[0]}::{key[1]}: not in tests/expected.txt")
    bad += 1
ok = sum(1 for key in want if got.get(key) == want[key])
print(f"{ok} of {len(want)} verdicts as expected")
sys.exit(1 if bad else 0)
PY
verdicts=$?
python3 -m unittest discover -s tests
units=$?
echo
tests/test_cli.sh
cli=$?
rm -rf "$tmp"
[ $verdicts -eq 0 ] && [ $units -eq 0 ] && [ $cli -eq 0 ] && echo "All passed." || { echo "Something failed."; exit 1; }
