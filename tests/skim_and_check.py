#!/usr/bin/env python3
"""tests/skim_and_check.py [CRATE...]: the guesses of `couplet skim`, next to the verdicts in tests/expected.txt. Without a name,
all its crates. A guess may be "can't tell", and "likely tight" may miss an input where nothing passes. But it must never point
the wrong way."""
import collections
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
FITS = {"tight": ["likely tight"], "loose": ["likely loose"], "impossible": ["likely impossible", "likely tight"]}
want = {}
for line in (HERE / "tests/expected.txt").read_text().splitlines():
    if line.strip() and not line.startswith("#"):
        crate, function, verdict = line.split()
        want.setdefault(crate, {})[function] = verdict

crates = sys.argv[1:] or list(want)
start = time.time()
run = subprocess.run([HERE / "couplet", "skim", "--json", *crates], cwd=HERE, stdout=subprocess.PIPE, text=True)
reports, counts, wrong = json.loads(run.stdout)["crates"], collections.Counter(), 0
for crate, report in zip(crates, reports, strict=True):
    guesses = {e["function"]: e["guess"] for e in report["functions"]}
    for function, verdict in want[crate].items():
        guess = guesses.get(function, "nothing")
        counts[verdict, guess] += 1
        if guess == "nothing" or verdict in FITS and guess not in [*FITS[verdict], "can't tell"]:
            print(f"FAIL  {crate}::{function} is {verdict}, and skim says {guess}")
            wrong += 1
print(f"skim took {time.time() - start:.0f} s for {len(crates)} crates:")
for (verdict, guess), n in sorted(counts.items()):
    print(f"  {n:3}  {verdict}, and skim says {guess}")
sys.exit(1 if wrong else 0)
