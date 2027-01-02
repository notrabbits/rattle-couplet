"""Runs `couplet suggest` on the lines of tests/expected_suggest.txt, and makes sure that it changes no file of a crate.
Run from Couplet's folder: python3 tests/suggest_cases.py [a word to pick some lines]"""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

SAYS = "This says what the code does. Check that it's what you want."


def files(crate):
    return {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(Path(crate).rglob("*")) if p.is_file()}


bad = total = 0
for line in Path("tests/expected_suggest.txt").read_text().splitlines():
    if not line.strip() or line.startswith("#") or not all(word in line for word in sys.argv[1:]):
        continue
    crate, name, examples, clause, reason = map(str.strip, line.split("|"))
    before = files(crate)
    flags = [word for example in filter(None, map(str.strip, examples.split(";"))) for word in ("--example", example)]
    run = subprocess.run(["./couplet", "suggest", "--json", crate, name, *flags], capture_output=True, text=True)
    data = json.loads(run.stdout)
    found = data["crates"][0]["suggestion"] if data["crates"] else {"ensures": None, "why": data["error"]}
    right = (found["ensures"] or "-") == clause and run.returncode == data["exit_code"] == (2 if clause == "-" else 0)
    right = right and (reason in found["why"] if clause == "-" else found["from"] == reason and found["proved"]["body"] == "Rattle" and found["note"] == SAYS)
    same = files(crate) == before
    total, bad = total + 1, bad + (not (right and same))
    print(f"{'pass' if right and same else 'FAIL'}  suggest {crate} {name} {examples}")
    if not right:
        print(f"      got {found['ensures']}: {found.get('from') or found.get('why')} (exit {run.returncode})")
        print("".join(f"      tried {idea['ensures']}: {idea['found']}\n" for idea in found.get("tried", [])), end="")
    if not same:
        print("      a file of the crate changed")
print(f"{total - bad} of {total} suggestions as expected")
sys.exit(bool(bad) or not total)
