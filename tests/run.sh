#!/bin/bash
# Runs every case and example, then the CLI tests. Fails if any verdict differs from tests/expected.txt.
# Run from anywhere: tests/run.sh
set -u
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
export COUPLET_LEDGER=$tmp/ledger.json   # an empty ledger, so nothing is FREE VERSE by accident
crates=$(grep -v '^#' tests/expected.txt | cut -d' ' -f1 | sort -u)
echo "Checking $(echo "$crates" | wc -l) crates..."
# 20 crates at a time: after 25 minutes, a run of Couplet starts no new crate.
echo "$crates" | split -l 20 - $tmp/some.
for some in $tmp/some.??; do
  ./couplet check --json --no-fail $(cat $some) 2> $tmp/log > $some.json || { echo "FAIL  couplet check stopped:"; tail -3 $tmp/log; exit 1; }
done
python3 - $tmp/some.*.json <<'PY'
import json, sys
from pathlib import Path
here = Path.cwd().resolve()                        # Couplet's folder
prefix = str(here.relative_to(here.parent.parent)) + "/"   # e.g. playground/couplet/
got = {}
reports = [json.load(open(file)) for file in sys.argv[1:]]
for report in reports:
    assert report["schema_version"] == 1 and report["version"]
    assert report["exit_code"] == 0   # --no-fail
assert reports[-1]["crates"] == json.loads(Path("work/last_run.json").read_text())
for r in [r for report in reports for r in report["crates"]]:
    crate = r["crate"].removeprefix(prefix)        # playground/couplet/cases/x -> cases/x
    for e in r["functions"]:
        verdict = e["verdict"]
        got[(crate, e["function"])] = verdict
        assert e["name"], e
        # Each contract in these two has an input where no result passes. WRITER'S BLOCK is fine if Couplet learns to find it.
        assert crate not in ("cases/load_holes", "cases/out_of_reach") or verdict != "tight", f"{e['function']} must never be a ONE-LINER"
        if verdict == "unknown":
            if (crate, e["function"]) in [("cases/always_true", "unseen"), ("cases/with_model", "mode"),
                                          ("cases/lists_traps", "only_rows"), ("cases/lists_traps", "no_such_row"),
                                          ("cases/shut_types", "Clock::drift"), ("cases/shut_types", "dials::light_weak")]:
                assert r["final_build"] == "passed" and e["reason"] == "undecided" and e["why"], e
            elif (crate, e["function"]) in [("cases/shut_types", "Clock::never"), ("cases/next_door/shop", "sealed"),   # not total, and Couplet can't make such an answer
                                            ("cases/total_on_top", "by_day"), ("cases/total_on_top", "by_night"), ("cases/foreign_end", "at"), ("cases/sum_ends", "next")]:
                assert r["final_build"] == "passed" and e["reason"] == "no_answer" and not e.get("example") and "it can't make a" in e["why"], e
            elif (crate, e["function"]) == ("cases/with_model", "number"):   # AnTT can't work out an answer without knowing which `Mode` it is
                assert r["final_build"] == "passed" and e["reason"] == "no_answer" and e["example"] == {"mode": "any Mode"}, e
            elif crate == "cases/no_input":
                assert r["final_build"] == "passed" and e["reason"] == "no_input" and e["allowed_input"] is None, e
            elif crate == "cases/load_holes":   # AnTT stops at its own limit and names an input that Couplet can't try
                assert r["final_build"] == "passed" and e["reason"] == "no_answer" and not e.get("example") and "can't try that input" in e["why"], e
            elif crate == "cases/no_room":   # AnTT names the longest list, and Couplet can't try that one
                assert r["final_build"] == "passed" and e["reason"] == "no_answer", e
                assert {"one_more_total": "proof of #[total] doesn't count here: the items of a Vec<()>", "Tiles::one_more": "the items of a list in a Tiles",
                        "Dots::one_more": "the items of a list in a Dots"}.get(e["function"], "can't try that input") in e["why"], e
            elif (crate, e["function"]) in [("cases/shut_types", "zeros"), ("cases/shut_types", "stamped")]:   # total, but no list is that long
                assert r["final_build"] == "passed" and e["reason"] == "no_answer" and e["example"]["n"] == 4294967295, e
            elif (crate, e["function"]) in [("cases/next_door/shop", name) for name in ("counter", "watch", "wall", "dial")]:   # these last two on AnTT's word
                assert e["reason"] == "unsupported" and "a contract may not see everything in a" in e["why"], e
            elif crate == "cases/no_memory":   # total, but in a crate that can run out of memory on purpose
                assert r["final_build"] == "passed" and e["reason"] == "no_answer" and not e.get("example"), e
                assert "length items = 2000000" in e["why"] or "proof of #[total] doesn't count here" in e["why"], e
            elif crate == "cases/out_of_reach" or e["function"] == "wide_or_never":   # AnTT names an input that Couplet can't try, or has no proof for every input
                assert r["final_build"] == "passed" and e["reason"] == "no_answer" and not e.get("example"), e
                assert "can't try that input" in e["why"] or "couldn't prove that one does at every allowed input" in e["why"], e
            elif (crate, e["function"]) in [("cases/holes", "long"), ("cases/holes_wide", "large"),   # AnTT names an input that Couplet can't try
                                            ("cases/looks_inside", "seal_long"), ("cases/looks_inside", "sum_long")]:
                named = "n = 5000000000" if e["function"] == "large" else "length s.now = 200"
                assert r["final_build"] == "passed" and e["reason"] == "no_answer" and not e.get("example") and named in e["why"], e
            elif (crate, e["function"]) == ("cases/kinds_files", "seal_weak"):   # its field is private, so the body Couplet writes can't build it
                assert e["reason"] == "build" and e["why"] == "Rattle couldn't verify both witness bodies", e
            elif crate in ("cases/no_answer", "cases/sometimes", "cases/both_widths", "cases/needs_unfolding", "cases/holes_wide",
                           "cases/signed_traps"):
                at = {"shut": {"x": 0}, "sealed": {"x": 0}, "under": {"x": 255}, "jump": {"x": 1}, "eightfold": {"index": 4294967295},
                      "after": {"n": 4294967295}, "accent": {}, "no_text": {}}
                assert r["final_build"] == "passed" and e["reason"] == "no_answer" and e["example"] == at[e["function"]], e
            else:
                assert e["reason"] == "unsupported" and e["why"], e
            continue
        assert r["final_build"] == "passed" and e["strategy"], e
        if (crate, e["function"]) == ("cases/far_edges", "stamp"):   # AnTT leaves names folded in the cases of its `elim`, so it can't be accepted
            assert e["hash"] is None and e["hash_error"], e
        else:
            assert e["hash"].startswith("full2-") and len(e["hash"]) == 38, e
        assert e["contract"] and e["strategies"], e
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
            if e["function"] == "long_prefix":   # the shortest list that it takes
                assert c["inputs"] == {"s": "[0; 97]"}, e
            if e["function"] == "marker_size":
                assert c["inputs"]["s"][:2] == [1, 0], e
            if crate == "cases/always_true":   # omega can't read these contracts, so it names no pair. One has a spec that a proof must name
                assert e["strategy"] == ("an answer next to one that grind named" if e["function"] == "sealed" else "sample inputs") + ", confirmed by grind", e
            if e["function"] in ("middle", "middle_answer"):
                assert 5 <= c["inputs"]["x"] <= 10, e
            if e["function"] == "band_weak":   # only 500 is left open
                assert c["inputs"] == {"score": 500}, e
            if crate == "cases/sort2_weak":
                assert set(c["r"]) == set(c["s"]) == {"lo", "hi"}, e
            assert sorted(e["witness"].values()) == ["accepted", "accepted"], e
        if crate == "cases/no_input" and verdict == "tight":
            at = e["allowed_input"]
            assert at == {"five": {"x": 5}, "square_nine": {"x": 3}}.get(e["function"], at) and at, e
            assert e["answer"]["result"] == 7, e
        if e["function"] == "sum_small":   # its requires shows what it allows only inside a spec
            assert e["allowed_input"] == {"s": []}, e
        if crate == "cases/no_answer" and verdict == "tight":
            assert e["answer"]["result"] == e["answer"]["inputs"]["x"], e
        if verdict == "tight":
            # Here AnTT has no proof for every input at once, and Rattle has none either, because they aren't total. Fine if AnTT learns to.
            by_hand = e["function"] in {"cases/sometimes": ["rest"], "cases/looks_inside": ["sum_small", "spell"]}.get(crate, [])
            assert ("answer" in e or crate in ("cases/shut_types", "cases/next_door/shop")) and ("a result exists for every allowed input" in e["existence"]
                                    or by_hand and "a result confirmed at every allowed input tried" in e["existence"]), e
        if verdict == "impossible":
            assert e["why"] and (crate != "cases/shut_types" or "the ghost fields rule out all of them" in e["why"]), e
            at = {"cases/holes": {"below": {"x": 71}, "late": {"x": 91}, "far": {"x": 1000003}, "both": {"x": 3, "y": 7}, "five": {"s": [0] * 5}, "unwritten": {"x": 71},
                                  "remainder": {"x": 999}, "two": {"x": 71}, "large": {"n": 5000000000}, "carried": {"p": {"lo": 255, "hi": 255}}},
                  "cases/looks_inside": {"sum_gap": {"s": [77]}, "seal_key": {"key": 7777}, "raise": {"s": [255]}},
                  "cases/needs_unfolding": {"sealed": {"x": 0}}, "cases/kinds_traps": {"too_big": {"x": 0}}, "cases/number_cases": {"torn": {"x": 71}},
                  "cases/refs_traps": {"middle": {"y": 71}},
                  "cases/no_room": {"gap": {"x": 71}, "gap_out": {"x": 71}, "gap_inside": {"x": 71}},
                  "cases/signed_traps": {"below": {"x": -128}, "gap": {"x": -71}, "next": {"x": 127}, "far": {"x": -5000000000}, "after": {"c": "'\\u{d7ff}'"}},
                  "cases/lists_traps": {"next": {"xs": [{"lo": 255, "hi": 1}]}, "grow": {"xs": []}}, "cases/next_door/shop": {"next": {"m": {"at": 255, "by": 0}}}}
            assert at.get(crate, {}).get(e["function"], {}).items() <= (e.get("example") or {}).items(), e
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
echo "Comparing the two editions..."
./couplet compare --json cases/edition_first cases/edition_second 2>> $tmp/log > $tmp/changes.json
python3 - "$tmp/changes.json" $? <<'PY'
import json, sys
report = json.load(open(sys.argv[1]))
assert report["exit_code"] == int(sys.argv[2]) == 1   # something got weaker
got = {e["function"]: e["change"] for e in report["crates"][0]["functions"]}
want = dict(line.split() for line in open("tests/expected_changes.txt") if line.strip() and not line.startswith("#"))
for name in sorted(got.keys() | want):
    if got.get(name) != want.get(name):
        print(f"FAIL  {name}: expected {want.get(name, 'nothing')}, got {got.get(name, 'nothing')}")
print(f"{sum(got.get(name) == change for name, change in want.items())} of {len(want)} changes as expected")
sys.exit(got != want)
PY
changes=$?
echo "Hunting through cases/plot_holes..."
./couplet hunt --json cases/plot_holes 2>> $tmp/log > $tmp/holes.json
python3 - "$tmp/holes.json" $? <<'PY'
import json, sys
report = json.load(open(sys.argv[1]))
assert report["exit_code"] == int(sys.argv[2]) == 1, report   # it found some
got = [" ".join([e["function"], e["found"], *([json.dumps(e["hole"]["inputs"])] if "hole" in e else []), *([e["requires"]] if "requires" in e else [])])
       for e in report["crates"][0]["functions"]]
want = [line.strip() for line in open("tests/expected_hunt.txt") if line.strip() and not line.startswith("#")]
for line in set(want) - set(got):
    print(f"FAIL  expected: {line}")
for line in set(got) - set(want):
    print(f"FAIL       got: {line}")
print(f"{len(set(want) & set(got))} of {len(want)} functions as expected")
sys.exit(set(want) != set(got))
PY
holes=$?
echo "Hunting through cases/next_door/shop..."
./couplet hunt --json cases/next_door/shop 2>> $tmp/log > $tmp/shop.json
python3 - "$tmp/shop.json" <<'PY' || holes=1
import json, sys
found = {e["function"]: e for e in json.load(open(sys.argv[1]))["crates"][0]["functions"]}
wrong = [name for name, e in found.items() if e["found"] == "hole"]   # Rattle proves all of this crate
if wrong or "isn't the Sun Couplet read" not in found["sun"].get("why", ""):
    sys.exit(f"FAIL  nothing in there is broken, and a macro made its Sun: {wrong}, {found['sun']}")
PY
echo "Asking for suggestions..."
python3 tests/suggest_cases.py
ideas=$?
python3 -m unittest discover -s tests
units=$?
echo
tests/test_cli.sh
cli=$?
python3 tests/skim_and_check.py examples/bigger_weak cases/bigger_fixed cases/impossible cases/kinds_loose cases/kinds_tight cases/refs_tight cases/modules_weak || cli=1
rm -rf "$tmp"
[ $verdicts -eq 0 ] && [ $changes -eq 0 ] && [ $holes -eq 0 ] && [ $ideas -eq 0 ] && [ $units -eq 0 ] && [ $cli -eq 0 ] && echo "All passed." || { echo "Something failed."; exit 1; }
