#!/usr/bin/env python3
"""What the GitHub Action runs: get the Rattle Foundation's prebuilt compiler, check the crates, and write a table to the job summary."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import urllib.request
from pathlib import Path

VERSION = "0.1.0-preview.3"
URL = f"https://github.com/rattle-foundation/rattle/releases/download/v{VERSION}/rattle-x86_64-linux.tar.xz"
SHA256 = "4da9a5f0d677e3e6c56fc35fc55dec74e419c25be3ac5f7b04e38fb0ba0eff5c"   # from the release's own SHA256SUMS
COUPLET = Path(__file__).resolve().parent.parent / "couplet.py"
FAILS = {"never": set(), "loose": {"loose", "changed", "impossible"}, "unsettled": {"loose", "changed", "impossible", "unknown"}}


def get_rattle(cache, place):
    """The cargo-rattle of a checked download. The cache may hold anything, so the sum is checked on every run."""
    file = cache / URL.rpartition("/")[2]
    if not file.exists():
        cache.mkdir(parents=True, exist_ok=True)
        part = file.with_name(file.name + ".part")
        try:
            with urllib.request.urlopen(URL) as source, open(part, "wb") as target:
                shutil.copyfileobj(source, target)
        except OSError as error:
            raise SystemExit(f"couplet: the Rattle compiler didn't download ({error}).") from None
        part.rename(file)
    with open(file, "rb") as data:
        found = hashlib.file_digest(data, "sha256").hexdigest()
    if found != SHA256:
        file.unlink()
        raise SystemExit(f"couplet: the Rattle compiler that arrived isn't the one expected (sha256 {found}).")
    shutil.rmtree(place, ignore_errors=True)   # nothing from before may stay
    with tarfile.open(file) as archive:
        archive.extractall(place, filter="data")
    return place / "rattle-x86_64-linux" / "cargo-rattle"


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
    rattle = os.environ.get("COUPLET_CARGO_RATTLE") or get_rattle(Path.home() / ".cache" / "couplet-action", place)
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
