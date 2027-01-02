#!/usr/bin/env python3
"""What the GitHub Action runs: get the Rattle Foundation's prebuilt compiler, check the crates, and write a table to the job summary."""
import json
import os
import re
import subprocess
import sys
from pathlib import Path

COUPLET = Path(__file__).resolve().parent.parent / "couplet.py"
sys.path.insert(0, str(COUPLET.parent))
import get_rattle   # beside couplet.py, which uses it too

FAILS = {"never": set(), "loose": {"loose", "changed", "impossible"}, "unsettled": {"loose", "changed", "impossible", "unknown"}}


def cell(text):
    """Text from a crate, safe inside a table: no new column, no HTML and no line break."""
    text = "".join(c if c.isprintable() else " " for c in str(text))
    return re.sub(r"([\\|`*_<>\[\]])", r"\\\1", text)


def summary(report):
    lines = ["## Couplet", ""] + ([cell(report["error"]), ""] if "error" in report else [])
    for crate in report["crates"]:
        if why := crate.get("error") or crate.get("skipped"):
            lines += [f"{cell(crate['crate'])}: {cell(why)}", ""]
    rows = [(crate, f) for crate in report["crates"] for f in crate["functions"]]
    if rows:
        lines += ["| Function | Verdict | Why |", "| --- | --- | --- |"]
        order = ["impossible", "loose", "changed", "unknown", "accepted", "tight"]
        for crate, f in sorted(rows, key=lambda row: order.index(row[1]["verdict"])):
            lines.append(f"| {cell(crate['crate'].rpartition('/')[2] + '::' + f['function'])} | {f['name']} | {cell(f['detail'])} |")
        lines.append("")
    for crate in report["crates"]:
        if n := crate.get("unread_public"):
            lines += [f"{cell(crate['crate'])}: {n} public function{'s' * (n != 1)} not read, so not checked.", ""]
    for said in dict.fromkeys(crate["checker"] for crate in report["crates"] if crate.get("checker")):
        lines.append(f"Checked with {cell(said)}.")
    return "\n".join(lines) + "\n"


def exit_code(report, fail_on):
    crates = report["crates"]
    if "error" in report or any(crate.get("error") or crate.get("skipped") for crate in crates):
        return 2
    unread = fail_on == "unsettled" and any(crate.get("unread_public") for crate in crates)
    return int(unread or any(f["verdict"] in FAILS[fail_on] for crate in crates for f in crate["functions"]))


def main():
    fail_on, crates = os.environ.get("COUPLET_FAIL_ON", "loose"), os.environ.get("COUPLET_CRATES", ".").split()
    if fail_on not in FAILS:
        raise SystemExit(f"couplet: fail-on is one of {', '.join(FAILS)}, not {fail_on}.")
    crates = [str(Path.cwd() / crate) for crate in crates]   # full paths, or Couplet would look in its own folder too
    place = Path(os.environ.get("RUNNER_TEMP") or Path.home() / ".cache") / "couplet-rattle"
    try:
        rattle = os.environ.get("COUPLET_CARGO_RATTLE") or get_rattle.get_rattle(Path.home() / ".cache" / "couplet-action", place)
    except get_rattle.RattleError as error:
        raise SystemExit(str(error)) from None
    private = ["--private"] if os.environ.get("COUPLET_PRIVATE") == "true" else []
    run = subprocess.run([sys.executable, str(COUPLET), "check", "--json", "--no-fail", *private, "--", *crates], stdout=subprocess.PIPE, text=True,
                         env={**os.environ, "COUPLET_CARGO_RATTLE": str(rattle)})
    if not run.stdout.strip():
        return run.returncode or 2   # it said why in the log
    report = json.loads(run.stdout)
    text = summary(report)
    print(text)
    if to := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(to, "a", encoding="utf-8") as out:
            out.write(text)
    return exit_code(report, fail_on)


if __name__ == "__main__":
    sys.exit(main())
