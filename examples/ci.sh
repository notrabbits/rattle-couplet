#!/bin/bash
# Run from your CI workspace. Keep couplet.json as a build artifact.
set -eu
status=0
"$(dirname "$0")/../couplet" check --json --no-witness "$@" > couplet.json || status=$?

python3 - "$status" <<'PY' || exit 2
import json
import sys

def visible(value):   # a line break or a terminal code in a reason or a name could fake a line
    return "".join(c if c.isprintable() else c.encode("unicode_escape").decode() for c in str(value))

with open("couplet.json") as report:
    data = json.load(report)
if data["schema_version"] != 1 or data["exit_code"] != int(sys.argv[1]):
    sys.exit("Unexpected Couplet report")
for crate in data["crates"]:
    name = visible(crate["crate"])
    for problem in ("error", "skipped"):
        if problem in crate:
            print(name, visible(crate[problem]))
    if crate.get("unread_public"):
        print(name, crate["unread_public"], "public functions not read")
    for fn in crate["functions"]:
        if fn["verdict"] not in ("tight", "accepted"):
            print(f"{name}::{fn['function']}", fn["verdict"], visible(fn.get("why", fn.get("counterexample", ""))))
PY

exit "$status"
