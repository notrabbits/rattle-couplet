#!/bin/bash
# Quick checks of couplet's flags. Run from anywhere: tests/test_cli.sh (tests/run.sh runs it too)
# Uses one small crate (cases/bigger_weak, a COUPLET) and a throwaway ledger and folder.
set -u
cd "$(dirname "$0")/.."
crate=cases/bigger_weak
tmp=$(mktemp -d)
export COUPLET_LEDGER=$tmp/ledger.json
failures=0
check() {  # check NAME COMMAND...: passes if the command succeeds
  local name=$1; shift
  if "$@" > /dev/null 2>&1; then echo "pass  $name"; else echo "FAIL  $name"; failures=$((failures + 1)); fi
}
run() { ./couplet check --no-witness "$@" $crate 2> /dev/null; }

check "--version prints the version" bash -c './couplet --version | grep -Eq "^couplet [0-9]+[.][0-9]+[.][0-9]+$"'
run > $tmp/poetic.txt
check "COUPLET exits 1" test "$?" -eq 1
check "poetic name by default" grep -q "COUPLET" $tmp/poetic.txt
check "no color when output is not a terminal" bash -c "! grep -q $'\x1b\\[' $tmp/poetic.txt"
run --plain > $tmp/plain.txt
check "--plain gives plain names" bash -c "grep -q ' loose ' $tmp/plain.txt && ! grep -q COUPLET $tmp/plain.txt"
run --json > $tmp/out.json
check "--json is valid JSON with the verdict" python3 -c "
import json; d = json.load(open('$tmp/out.json')); assert d['crates'][0]['functions'][0]['verdict'] == 'loose'"
run --minutes 30 > $tmp/minutes.txt
check "--minutes gives each crate its time" grep -q "COUPLET" $tmp/minutes.txt
check "--minutes wants whole minutes" bash -c "! ./couplet check --minutes 1.5 $crate 2> $tmp/minutes.txt && grep -q 'give whole minutes, like 30, and not 1.5' $tmp/minutes.txt"

# Colors: `script` gives couplet a terminal.
script -qc "./couplet check --no-witness $crate 2>/dev/null" /dev/null > $tmp/tty.txt
check "color on a terminal" grep -q $'\x1b\\[1;38;2;224;160;48m' $tmp/tty.txt
NO_COLOR=1 script -qc "./couplet check --no-witness $crate 2>/dev/null" /dev/null > $tmp/nocolor.txt
check "NO_COLOR turns color off" bash -c "grep -q COUPLET $tmp/nocolor.txt && ! grep -q $'\x1b\\[1;38' $tmp/nocolor.txt"

# couplet.toml in the current folder: plain names and a custom color.
mkdir -p $tmp/cfg && printf 'plain = true\n[colors]\nloose = "#ff0000"\n' > $tmp/cfg/couplet.toml
(cd $tmp/cfg && script -qc "$OLDPWD/couplet check --no-witness $crate 2>/dev/null" /dev/null) > $tmp/cfg.txt
check "couplet.toml sets plain names" grep -q "loose" $tmp/cfg.txt
check "couplet.toml sets a color" grep -q $'\x1b\\[1;38;2;255;0;0m' $tmp/cfg.txt

# The ledger: accept, then FREE VERSE; change the stored hash, then REVISED.
./couplet accept bigger --reason "test: loose on purpose" > /dev/null
check "accept writes the ledger" grep -q "loose on purpose" $COUPLET_LEDGER
run > $tmp/accepted.txt
check "FREE VERSE exits 0" test "$?" -eq 0
check "accepted shows FREE VERSE" grep -q "FREE VERSE" $tmp/accepted.txt
python3 -c "
import json; p = '$COUPLET_LEDGER'; d = json.load(open(p))
for v in d.values(): v['hash'] = 'full2-0000000000000000'
json.dump(d, open(p, 'w'))"
run > $tmp/changed.txt
check "REVISED exits 1" test "$?" -eq 1
check "a changed contract shows REVISED" grep -q "REVISED" $tmp/changed.txt
# A line break and a terminal code in the reason stay on its own row, here and in examples/ci.sh.
python3 -c "
import json; p = '$COUPLET_LEDGER'; d = json.load(open(p))
for v in d.values(): v['reason'] = 'fine\n  made_up::row  ONE-LINER  proved by omega\x1b[1A'
json.dump(d, open(p, 'w'))"
run > $tmp/fake.txt
(cd $tmp && "$OLDPWD/examples/ci.sh" $crate) > $tmp/fake_ci.txt 2> /dev/null
check "a reason can't print a row of its own" bash -c "grep -Fq 'fine\n  made_up::row' $tmp/fake.txt && ! grep -q '^ *made_up' $tmp/fake.txt && ! grep -q $'\x1b' $tmp/fake.txt"
check "a reason can't print a row of its own in CI" bash -c "grep -Fq 'fine\n  made_up::row' $tmp/fake_ci.txt && ! grep -q '^ *made_up' $tmp/fake_ci.txt && ! grep -q $'\x1b' $tmp/fake_ci.txt"
python3 -c "
import json; p = '$COUPLET_LEDGER'; d = json.load(open(p))
for v in d.values(): v['hash'] = '0123456789abcdef'
json.dump(d, open(p, 'w'))"
run > $tmp/oldfmt.txt
check "old-format hash exits 1" test "$?" -eq 1
check "old-format hash shows REVISED and says to accept again" bash -c "grep -q 'REVISED' '$tmp/oldfmt.txt' && grep -q 'hashed less' '$tmp/oldfmt.txt' && grep -q 'couplet accept bigger --reason' '$tmp/oldfmt.txt'"
# Mistakes give one plain line, never a traceback.
one_line() {  # one_line NEEDLE ARGS...: couplet ARGS fails with a single line holding NEEDLE
  local needle=$1; shift
  local out
  out=$(./couplet "$@" 2>&1)
  [ "$?" -eq 2 ] || return 1
  [ "$(printf '%s\n' "$out" | wc -l)" -eq 1 ] && printf '%s' "$out" | grep -q "$needle"
}
COUPLET_LEDGER=$tmp/empty.json ./couplet check "$crate" > "$tmp/witness.txt" 2>/dev/null
check "witness bodies appear in the table" grep -q "Rattle verified bodies returning" "$tmp/witness.txt"
check "a wrong path is one line" one_line "there is no folder" check nosuch/crate
check "a folder that isn't a crate is one line" one_line "no BUILD.bazel" check cases
COUPLET_CARGO_RATTLE=/bin/sh check "a folder without a source file is one line" one_line "nothing to check" check "$tmp"
mkdir -p "$tmp/outside/src" && echo "pub fn f() {}" > "$tmp/outside/src/lib.rt"
COUPLET_CARGO_RATTLE=/nosuch check "a crate outside Rattle needs cargo-rattle, in one line" one_line "isn't on your PATH" check "$tmp/outside"
echo '{"x\n  made_up::row  ONE-LINER": {}}' > "$tmp/fake_key.json"
COUPLET_LEDGER=$tmp/fake_key.json check "a name in the ledger can't print a line of its own" one_line "has no reason" check "$crate"
# The last line of the report points at suggest, for a COUPLET only. The JSON says nothing about it.
check "a COUPLET ends with the way to suggest" bash -c "tail -1 $tmp/poetic.txt | grep -Fxq 'To get a tighter contract: couplet suggest $crate bigger'"
check "FREE VERSE doesn't" bash -c "! grep -q 'couplet suggest' $tmp/accepted.txt"
check "the JSON of check has no word about suggest" bash -c "! grep -q suggest $tmp/out.json"
check "suggest wants a function it can take, in one line" one_line "doesn't cover maybe yet" suggest cases/suggest_from maybe
check "a strange example is one line" one_line "give --example like" suggest "$crate" bigger --example "x=3"
# Hold the lock on this crate's work folder, as another run would.
exec 8> "$(ls -t work/*_cases_bigger_weak.lock | head -1)" && flock 8
./couplet check "$crate" > $tmp/taken.txt 2>&1; taken=$?
check "a crate that another run is checking exits 2 and says so" bash -c "[ $taken -eq 2 ] && tail -1 $tmp/taken.txt | grep -q 'another run is using'"
exec 8>&-
check "a path from Couplet's folder works" bash -c "COUPLET_LEDGER=$tmp/empty.json ./couplet check --no-witness cases/bigger_weak 2>/dev/null | grep -q COUPLET"

status_is() {
  local expected=$1
  shift
  ./couplet check --no-witness "$@"
  [ "$?" -eq "$expected" ]
}
check "ONE-LINER exits 0" status_is 0 cases/bigger_fixed
check "accept refuses a tight function" one_line "bigger is tight, not loose" accept bigger --reason x
check "accept refuses an absent function" one_line "wasn't in the last check" accept nosuchfn --reason x
check "WRITER'S BLOCK exits 2" status_is 2 cases/impossible
check "DRAFT exits 2" status_is 2 cases/draft
check "bad path exits 2 even with --no-fail" status_is 2 --no-fail nosuch/crate
check "--no-fail keeps the report and exits 0" status_is 0 --no-fail cases/draft

./couplet check --private --no-witness --json cases/slices > "$tmp/private.json" 2>/dev/null
check "--private checks take and replicate beside public functions" python3 -c "
import json
crate, = json.load(open('$tmp/private.json'))['crates']
assert crate['final_build'] == 'passed'
fn, = [f for f in crate['functions'] if f['function'] == 'zeros']
assert fn['verdict'] == 'loose'
assert fn['counterexample'] == {'inputs': {'bytes': [0]}, 'r': 0, 's': 1}"

ci_status() {
  local expected=$1
  (cd "$tmp" && "$OLDPWD/examples/ci.sh" "$2") > "$tmp/summary"
  [ "$?" -eq "$expected" ] || return 1
  python3 -c "
import json
d = json.load(open('$tmp/couplet.json'))
assert d['exit_code'] == $expected
if $expected == 1:
    assert 'bigger_weak::bigger loose' in open('$tmp/summary').read()
if $expected == 2:
    assert d['error'] and d['crates'] == []"
}
check "CI passes a tight contract" ci_status 0 examples/bigger_fixed
check "CI keeps the report on a loose contract" ci_status 1 examples/bigger_weak
check "CI reports a bad path in JSON" ci_status 2 nosuch/crate

COUPLET_LEDGER=$tmp/empty.json ./couplet read cases/bigger_weak bigger --at x=3 y=9 --result 255 > "$tmp/card.txt" 2>/dev/null
check "read exits 0 on a loose contract" test "$?" -eq 0
check "a card shows what passes and what doesn't" bash -c "grep -q 'At x = 3, y = 9' '$tmp/card.txt' && grep -Eq 'allowed +.*255' '$tmp/card.txt' && grep -Eq 'refused +3' '$tmp/card.txt'"
check "a card ends with the verdict" grep -q "COUPLET" "$tmp/card.txt"
check "a value of the wrong type is one line" one_line "isn't one that Couplet can use" read cases/bigger_weak bigger --at x=300 y=9
check "a missing input is one line" one_line "each parameter" read cases/bigger_weak bigger --at x=3

change_is() {  # change_is EXIT WORD OLD NEW: compare exits so, and says WORD about `bigger`
  ./couplet compare "$3" "$4" > "$tmp/change.txt" 2>/dev/null
  [ "$?" -eq "$1" ] && grep -Eq "^  bigger +$2 " "$tmp/change.txt"
}
check "a tighter contract is STRONGER and exits 0" change_is 0 STRONGER examples/bigger_weak examples/bigger_fixed
check "a looser one is WEAKER and exits 1" change_is 1 WEAKER examples/bigger_fixed examples/bigger_weak
check "one folder alone is one line" one_line "give two folders" compare cases/bigger_weak
check "a commit that git doesn't know is one line" one_line "git doesn't know" compare --since nosuchref cases/bigger_weak

./couplet hunt cases/modules_weak > "$tmp/hunt.txt" 2>/dev/null
check "hunt finds nothing in code that Rattle accepts" test "$?" -eq 0 -a "$(grep -c 'nothing found' "$tmp/hunt.txt")" -eq 3
./couplet hunt cases/plot_holes add > "$tmp/hunt.txt" 2>/dev/null
check "hunt exits 1 at a plot hole, and only looks at the function it was given" test "$?" -eq 1 -a "$(grep -c 'PLOT HOLE\|nothing found' "$tmp/hunt.txt")" -eq 1
./couplet hunt cases/modules_weak nosuch > "$tmp/hunt.txt" 2>&1
check "hunt says so if a function isn't there" test "$?" -eq 2 -a -n "$(grep 'no public function nosuch' "$tmp/hunt.txt")" -a -z "$(grep Traceback "$tmp/hunt.txt")"

proposal() {
  ./couplet strengthen "$crate" bigger --json --ensures "$1" > "$tmp/proposal.json"
  [ "$?" -eq "$2" ] || return 1
  python3 -c "
import json
d = json.load(open('$tmp/proposal.json'))
crate, = d['crates']
assert d['exit_code'] == $2 and crate['final_build'] == 'passed'
assert crate['functions'][0]['verdict'] == 'loose'
p = crate['proposal']
assert p['case'] == '$3' and p['uniqueness'] == '$4'
assert p.get('survivor') == $5"
}
check "an extra clause pins down the maximum" proposal '(result ≡ x) ⊎ (result ≡ y)' 0 excluded proved 0
check "a repeated clause leaves both answers" proposal 'x ≤ result' 1 remains refuted 1
check "ruling out one answer alone does not prove uniqueness" proposal 'result ≢ 1' 2 excluded unknown 0
check "a contradiction cannot pass" proposal 'result < 0' 2 excluded proved None
check "a clause cannot add a declaration" one_line "one plain AnTT" strengthen "$crate" bigger --ensures $'result ≡ x\nextra'
check "a maximal prefix pins down a private helper" ./couplet strengthen --private cases/slices zeros \
  --ensures '(n : ℕ) → n ≤ length bytes.now → take n bytes.now ≡ replicate n 0 → n ≤ result'

# --keep: prove one part stays fixed on keep_match, refuse weak/constant/bad ones, and re-check from the ledger.
keep_refuse() {
  local ledger=$1 needle=$2; shift 2
  local before=$tmp/before.json
  cp "$ledger" "$before"
  local out rc
  out=$(COUPLET_LEDGER="$ledger" ./couplet "$@" 2>&1); rc=$?
  [ "$rc" -eq 2 ] || return 1
  [ "$(printf '%s\n' "$out" | wc -l)" -eq 1 ] && printf '%s' "$out" | grep -q "$needle" && cmp -s "$before" "$ledger"
}
keep_ledger=$tmp/keep.json
echo '{}' > "$keep_ledger"
COUPLET_LEDGER="$keep_ledger" ./couplet check --no-witness cases/keep_match > /dev/null 2>&1
check "keep_match starts as COUPLET" test "$?" -eq 1
check "keep refuses result (not fixed)" keep_refuse "$keep_ledger" "stays fixed" accept match_about --reason x --keep 'result'
check "keep refuses 0" keep_refuse "$keep_ledger" "must use result" accept match_about --reason x --keep '0'
check "keep refuses most" keep_refuse "$keep_ledger" "must use result" accept match_about --reason x --keep 'most'
check "keep refuses result - result" keep_refuse "$keep_ledger" "depends on the result" accept match_about --reason x --keep 'result - result'
check "keep refuses a banned word" keep_refuse "$keep_ledger" "uses sorry" accept match_about --reason x --keep 'result + sorry'
COUPLET_LEDGER="$keep_ledger" ./couplet accept match_about --reason "keep min" --keep 'min result most' > "$tmp/keep_acc.txt" 2>&1
check "keep_match accepts min result most" test "$?" -eq 0
check "ledger stores keep" grep -q '"keep": "min result most"' "$keep_ledger"
COUPLET_LEDGER="$keep_ledger" ./couplet check --no-witness cases/keep_match > "$tmp/keep_ok.txt" 2>/dev/null
check "kept FREE VERSE exits 0" test "$?" -eq 0
check "kept FREE VERSE shows the kept part" bash -c "grep -q 'FREE VERSE' '$tmp/keep_ok.txt' && grep -q 'keeps min result most' '$tmp/keep_ok.txt'"
COUPLET_LEDGER="$keep_ledger" ./couplet check --no-witness --json cases/keep_match > "$tmp/keep_ok.json" 2>/dev/null
check "kept JSON includes keep" python3 -c "
import json; e = json.load(open('$tmp/keep_ok.json'))['crates'][0]['functions'][0]
assert e['verdict'] == 'accepted' and e['keep'] == 'min result most'"

python3 -c "
import json; p = '$keep_ledger'; d = json.load(open(p))
for v in d.values(): v['keep'] = 'result'
json.dump(d, open(p, 'w'))"
COUPLET_LEDGER="$keep_ledger" ./couplet check --no-witness cases/keep_match > "$tmp/keep_bad.txt" 2>/dev/null
check "hand-edited keep exits 1" test "$?" -eq 1
check "hand-edited keep stays COUPLET and says why" bash -c "grep -q 'COUPLET' '$tmp/keep_bad.txt' && ! grep -q 'FREE VERSE' '$tmp/keep_bad.txt' && grep -q \"kept part wasn't proved\" '$tmp/keep_bad.txt'"

python3 -c "
import json; p = '$keep_ledger'; d = json.load(open(p))
for v in d.values(): v.pop('keep', None)
json.dump(d, open(p, 'w'))"
COUPLET_LEDGER="$keep_ledger" ./couplet check --no-witness cases/keep_match > "$tmp/keep_none.txt" 2>/dev/null
check "ledger entry without keep still gives FREE VERSE" bash -c "grep -q 'FREE VERSE' '$tmp/keep_none.txt'"

python3 -c "
import json; p = '$keep_ledger'; d = json.load(open(p))
for v in d.values(): v['keep'] = 'min result most'; v['hash'] = 'full2-0000000000000000'
json.dump(d, open(p, 'w'))"
COUPLET_LEDGER="$keep_ledger" ./couplet check --no-witness cases/keep_match > "$tmp/keep_rev.txt" 2>/dev/null
check "changed hash with keep exits 1" test "$?" -eq 1
check "changed hash with keep shows REVISED" grep -q 'REVISED' "$tmp/keep_rev.txt"

keep_old_ledger=$tmp/keep_old.json
echo '{}' > "$keep_old_ledger"
COUPLET_LEDGER="$keep_old_ledger" ./couplet check --no-witness cases/keep_match_old > /dev/null 2>&1
check "keep_match_old starts as COUPLET" test "$?" -eq 1
check "keep_match_old refuses min result most" keep_refuse "$keep_old_ledger" "stays fixed" accept match_about --reason x --keep 'min result most'

# A contract change inside the part AnTT hides still shows REVISED.
hidden_ledger=$tmp/hidden.json
hidden_copy=work/hidden_contract_copy
echo '{}' > "$hidden_ledger"
rm -rf "$hidden_copy"
mkdir -p work
cp -r cases/keep_match "$hidden_copy"
COUPLET_LEDGER="$hidden_ledger" ./couplet check --no-witness "$hidden_copy" > /dev/null 2>&1
check "hidden_contract starts as COUPLET" test "$?" -eq 1
COUPLET_LEDGER="$hidden_ledger" ./couplet accept match_about --reason "test hidden change" > /dev/null 2>&1
check "hidden_contract accepts without --keep" test "$?" -eq 0
COUPLET_LEDGER="$hidden_ledger" ./couplet check --no-witness "$hidden_copy" > "$tmp/hidden_ok.txt" 2>/dev/null
check "hidden_contract unchanged exits 0" test "$?" -eq 0
check "hidden_contract unchanged shows FREE VERSE" grep -q 'FREE VERSE' "$tmp/hidden_ok.txt"
check "hidden_contract ledger contract has no ellipsis" python3 -c "
import json; d = json.load(open('$hidden_ledger'))
v, = d.values()
assert v['hash'].startswith('full2-') and len(v['hash']) == 38
assert '…' not in v['contract']"
check "hidden_contract edit changed src/lib.rt" python3 -c "
from pathlib import Path
p = Path('$hidden_copy/src/lib.rt')
before = p.read_text()
old = '≡ take result (drop b s.now) }'
new = '≡ take result (drop a s.now) }'
assert old in before
after = before.replace(old, new, 1)
assert after != before
p.write_text(after)"
COUPLET_LEDGER="$hidden_ledger" ./couplet check --no-witness "$hidden_copy" > "$tmp/hidden_rev.txt" 2>/dev/null
check "hidden change exits 1" test "$?" -eq 1
check "hidden change shows REVISED" grep -q 'REVISED' "$tmp/hidden_rev.txt"
rm -rf "$hidden_copy"

# Changing a spec abbrev inside the hidden part of a long contract shows REVISED.
spec_ledger=$tmp/spec_hidden.json
spec_copy=work/long_contract_copy
echo '{}' > "$spec_ledger"
rm -rf "$spec_copy"
mkdir -p work
cp -r cases/long_contract "$spec_copy"
COUPLET_LEDGER="$spec_ledger" ./couplet check --no-witness "$spec_copy" > /dev/null 2>&1
check "long_contract starts as COUPLET" test "$?" -eq 1
COUPLET_LEDGER="$spec_ledger" ./couplet accept long_fn --reason "test spec change" > /dev/null 2>&1
check "long_contract accepts long_fn" test "$?" -eq 0
COUPLET_LEDGER="$spec_ledger" ./couplet accept very_long_fn --reason "test very long" > /dev/null 2>&1
check "long_contract accepts very_long_fn" test "$?" -eq 0
COUPLET_LEDGER="$spec_ledger" ./couplet check --no-witness "$spec_copy" > "$tmp/spec_ok.txt" 2>/dev/null
check "long_contract unchanged exits 0" test "$?" -eq 0
check "long_contract unchanged shows FREE VERSE" grep -q 'FREE VERSE' "$tmp/spec_ok.txt"
check "long_contract ledger contracts have no ellipsis" python3 -c "
import json; d = json.load(open('$spec_ledger'))
assert len(d) == 2
for v in d.values():
    assert v['hash'].startswith('full2-') and len(v['hash']) == 38
    assert '…' not in v['contract']"
check "long_contract edit changed specs/Lib.antt" python3 -c "
from pathlib import Path
p = Path('$spec_copy/specs/Lib.antt')
before = p.read_text()
old = 'hidden_bound a b r = (a ≤ r) × (b ≤ r)'
new = 'hidden_bound a b r = (a ≤ r) × (0 ≤ r)'
assert old in before
after = before.replace(old, new, 1)
assert after != before
p.write_text(after)"
COUPLET_LEDGER="$spec_ledger" ./couplet check --no-witness "$spec_copy" > "$tmp/spec_rev.txt" 2>/dev/null
check "hidden spec change exits 1" test "$?" -eq 1
check "hidden spec change shows REVISED" grep -q 'REVISED' "$tmp/spec_rev.txt"
rm -rf "$spec_copy"

# Change only the clause AnTT prints as `…[N bytes]…`. The short text is the same before and after.
middle_ledger=$tmp/middle.json
middle_copy=work/middle_copy
echo '{}' > "$middle_ledger"
rm -rf "$middle_copy"
cp -r cases/long_contract "$middle_copy"
short_text() {  # what AnTT printed for long_fn's ensures in the last check
  grep -oE 'Lift \{0, 𝓁\} record \{pad1 [^`]*' work/*_middle_copy/couplet-probe.log
}
COUPLET_LEDGER="$middle_ledger" ./couplet check --no-witness "$middle_copy" > /dev/null 2>&1
short_text > "$tmp/middle_before.txt"
COUPLET_LEDGER="$middle_ledger" ./couplet accept long_fn --reason "test the hidden middle" > /dev/null 2>&1
check "a long loose contract is accepted" test "$?" -eq 0
COUPLET_LEDGER="$middle_ledger" ./couplet check --no-witness "$middle_copy" > "$tmp/middle_ok.txt" 2>/dev/null
check "a long contract shows FREE VERSE" grep -q 'long_fn  *FREE VERSE' "$tmp/middle_ok.txt"
sed -i 's/ensures pad3 { a ≤ result + b + c + d + 3 }/ensures pad3 { a ≤ result + b + c + d + 9 }/' "$middle_copy/src/lib.rt"
COUPLET_LEDGER="$middle_ledger" ./couplet check --no-witness "$middle_copy" > "$tmp/middle_rev.txt" 2>/dev/null
short_text > "$tmp/middle_after.txt"
check "AnTT cuts the middle out" grep -qE '…\[[0-9]+ bytes\]…' "$tmp/middle_before.txt"
check "the cut text doesn't show the change" cmp -s "$tmp/middle_before.txt" "$tmp/middle_after.txt"
check "a change in the cut middle shows REVISED" grep -q 'long_fn  *REVISED' "$tmp/middle_rev.txt"
check "a change in the cut middle isn't called an outside change" bash -c "! grep 'long_fn  *REVISED' '$tmp/middle_rev.txt' | grep -q 'its own text did not'"
rm -rf "$middle_copy"

# Real AnTT cut output: n=16 (~37 KB) is not cut in `error: this hole needs`, while n=32 (>65536 B)
# hits `…[cut: the text would exceed the display's cap]`. Using bool keeps very_long_fn loose past the cut.
cut_ledger=$tmp/cut.json
cut_copy=work/long_cut_copy
echo '{}' > "$cut_ledger"
rm -rf "$cut_copy"
cp -r cases/long_contract "$cut_copy"
python3 -c "
from pathlib import Path
p = Path('$cut_copy/src/lib.rt')
t = p.read_text()
old = '''pub fn very_long_fn(x: u8) -> u8
    ensures big { specs.rep256 x result }
{
    x
}'''
new = '''pub fn very_long_fn(x: u8) -> bool
    ensures big { specs.rep256 x x }
{
    true
}'''
assert old in t
p.write_text(t.replace(old, new, 1))"
COUPLET_LEDGER="$cut_ledger" ./couplet check --no-witness "$cut_copy" > /dev/null 2>&1
check "cut_copy starts as COUPLET" test "$?" -eq 1
COUPLET_LEDGER="$cut_ledger" ./couplet accept very_long_fn --reason "test real cut" > /dev/null 2>&1
check "cut_copy accepts very_long_fn" test "$?" -eq 0
check "cut_copy edit passes 65536 bytes" python3 -c "
from pathlib import Path
p = Path('$cut_copy/specs/Lib.antt')
t = p.read_text()
old = 'rep256 x r = rep64 x r × rep64 x r × rep64 x r × rep64 x r'
new = 'rep256 x r = ' + ' × '.join(['rep64 x r'] * 32)
assert old in t
p.write_text(t.replace(old, new, 1))"
COUPLET_LEDGER="$cut_ledger" ./couplet check --no-witness --json "$cut_copy" > "$tmp/cut_rev.json" 2>/dev/null
check "cut contract exits 1" test "$?" -eq 1
check "cut contract JSON shows REVISED, null hash, and cut hash_error" python3 -c "
import json
d = json.load(open('$tmp/cut_rev.json'))
e, = [f for f in d['crates'][0]['functions'] if f['function'] == 'very_long_fn']
assert e['verdict'] == 'changed', e
assert e['hash'] is None, e
assert 'cut' in e['hash_error'].lower(), e
assert 'could' in e['why'] and 'read' in e['why'] and '\n' not in e['why'], e"
COUPLET_LEDGER="$cut_ledger" ./couplet check --no-witness "$cut_copy" > "$tmp/cut_rev.txt" 2>/dev/null
check "cut contract table shows REVISED" bash -c "grep -q 'REVISED' '$tmp/cut_rev.txt' && grep -q \"full contract couldn't be read\" '$tmp/cut_rev.txt'"
cut_refuse() {
  local before=$tmp/cut_before.json
  cp "$cut_ledger" "$before"
  local out rc
  out=$(COUPLET_LEDGER="$cut_ledger" ./couplet accept very_long_fn --reason "should refuse" 2>&1); rc=$?
  [ "$rc" -eq 2 ] || return 1
  [ "$(printf '%s\n' "$out" | wc -l)" -eq 1 ] || return 1
  printf '%s' "$out" | grep -q "couldn't read the full contract for .*very_long_fn" || return 1
  printf '%s' "$out" | grep -q 'AnTT cut it' || return 1
  ! printf '%s' "$out" | grep -q '^couplet:' || return 1
  cmp -s "$before" "$cut_ledger"
}
check "accept refuses cut contract (exit 2, plain line, ledger unchanged)" cut_refuse
rm -rf "$cut_copy"

# A slice function with a contract over 4096 bytes prints on one line with a `computes no further` note.
slice_ledger=$tmp/long_slice.json
slice_copy=work/long_slice_copy
echo '{}' > "$slice_ledger"
rm -rf "$slice_copy"
cp -r cases/long_contract "$slice_copy"
cat > "$slice_copy/src/lib.rt" <<'EOF'
#![targets("x86_64-linux")]

#[total]
pub fn long_slice(s: &[u8]) -> bool
    ensures big { specs.rep256 (length s.now) (length s.now) }
{
    true
}
EOF
COUPLET_LEDGER="$slice_ledger" ./couplet check --no-witness "$slice_copy" > /dev/null 2>&1
check "long_slice starts as COUPLET" test "$?" -eq 1
COUPLET_LEDGER="$slice_ledger" ./couplet accept long_slice --reason "test long slice" > /dev/null 2>&1
check "long_slice accepts (exit 0)" test "$?" -eq 0
check "long_slice ledger drops note and backticks" python3 -c "
import json
d = json.load(open('$slice_ledger'))
v, = d.values()
assert v['hash'].startswith('full2-') and len(v['hash']) == 38, v['hash']
assert len(v['contract']) > 4096, len(v['contract'])
assert 'computes no further' not in v['contract']
assert chr(96) not in v['contract']
assert '…' not in v['contract']"
COUPLET_LEDGER="$slice_ledger" ./couplet check --no-witness "$slice_copy" > "$tmp/slice_ok.txt" 2>/dev/null
check "long_slice unchanged exits 0" test "$?" -eq 0
check "long_slice unchanged shows FREE VERSE" grep -q 'FREE VERSE' "$tmp/slice_ok.txt"
check "long_slice edit changed specs/Lib.antt" python3 -c "
from pathlib import Path
p = Path('$slice_copy/specs/Lib.antt')
before = p.read_text()
old = '(x ≤ r + 4)'
new = '(x ≤ r + 5)'
assert old in before
after = before.replace(old, new, 1)
assert after != before
p.write_text(after)"
COUPLET_LEDGER="$slice_ledger" ./couplet check --no-witness "$slice_copy" > "$tmp/slice_rev.txt" 2>/dev/null
check "long_slice spec change exits 1" test "$?" -eq 1
check "long_slice spec change shows REVISED" grep -q 'REVISED' "$tmp/slice_rev.txt"
rm -rf "$slice_copy"

# decoy_module selects no functions (the decoy src/a.rt is ignored).
./couplet check --no-witness --json cases/decoy_module > "$tmp/decoy_mod.json" 2>/dev/null
check "decoy_module exits 0 or 2 for unread functions" test "$?" -eq "$(python3 -c "import json; print(2 * bool(json.load(open('$tmp/decoy_mod.json'))['crates'][0]['unread_public']))")"
check "decoy_module selects no functions" python3 -c "
import json
crate, = json.load(open('$tmp/decoy_mod.json'))['crates']
assert crate['functions'] == [], crate"

# A crate whose real root is a .rs file stops with one clear line.
rs_crate=work/rs_root_copy
rm -rf "$rs_crate"
mkdir -p "$rs_crate/src"
printf 'load("//bazel:rules.bzl", "rattle_binary")\nrattle_binary(name = "rs_root_copy")\n' > "$rs_crate/BUILD.bazel"
printf 'pub fn f(x: u8) -> u8 ensures { result ≡ x } { x }\n' > "$rs_crate/src/lib.rt"
printf 'fn main() {}\n' > "$rs_crate/src/main.rs"
check "a .rs root is refused with one line" one_line "is a .rs file" check "$rs_crate"
rm -rf "$rs_crate"

# Real AnTT check: dropping field b from couplet-fields-once_tight-P5 must make AnTT report missing field(s) and yield DRAFT.
check "AnTT catches a missing struct field" python3 -c "
import couplet
orig = couplet.fields_lemma
def drop_b(name):
    text = orig(name)
    if name == 'P5':
        text = text.replace('; b = v.b', '')
    return text
couplet.fields_lemma = drop_b
try:
    report = couplet.check_crate(couplet.HERE / 'cases/struct_names', witness=False, log=lambda _: None)
finally:
    couplet.fields_lemma = orig
by_name = {e['function']: e for e in report['functions']}
pinned = by_name['once_tight::pinned']
assert pinned['verdict'] == 'unknown', pinned
assert 'missing field(s) of ' + chr(96) + 'once_tight-P5' + chr(96) + ': b' in pinned['why'], pinned
assert by_name['once_loose::half_pinned']['verdict'] == 'loose', by_name['once_loose::half_pinned']"

# Rattle's own answer on a signature is enough, even if the text checks let the test-only functions through.
check "Rattle refuses a signature the real build doesn't have" python3 -c "
import couplet
couplet.differs_in_tests = lambda source: False
report = couplet.check_crate(couplet.HERE / 'cases/test_decoy', witness=False, log=lambda _: None)
why = {e['function']: e.get('why', '') for e in report['functions']}
for name in ('wrap', 'add'):
    assert 'its signature isn' in why[name], why"

# A change that the printed contract doesn't show still ends FREE VERSE. An edit to a proof doesn't.
seen_ledger=$tmp/unseen.json
seen_copy=work/unseen_change_copy
fresh_copy() { rm -rf "$seen_copy"; mkdir -p work; cp -r cases/unseen_change "$seen_copy"; }
seen_check() { COUPLET_LEDGER="$seen_ledger" ./couplet check --no-witness "$seen_copy" > "$tmp/seen.txt" 2>/dev/null; }
after_edit() {  # after_edit FILE OLD NEW: the copy with one edit, checked against the ledger
  fresh_copy
  python3 -c "
import sys
from pathlib import Path
p, old, new = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
text = p.read_text()
assert text.count(old) == 1, old
p.write_text(text.replace(old, new))" "$seen_copy/$1" "$2" "$3" || return 9
  seen_check
}
fresh_copy
echo '{}' > "$seen_ledger"
seen_check
check "unseen_change starts as COUPLET" test "$?" -eq 1
for fn in below_twice below_lid below_x below_kinds; do
  COUPLET_LEDGER="$seen_ledger" ./couplet accept $fn --reason "test unseen change" > /dev/null 2>&1
done
fresh_copy
echo '-- a note' >> "$seen_copy/proofs/Lib.antt"
seen_check
check "an edit to a proof exits 0" test "$?" -eq 0
check "an edit to a proof stays FREE VERSE" grep -q '^4 free verse$' "$tmp/seen.txt"
after_edit src/lib.rt "{ result ≤ x }
{
    0" "{ result ≤ x }
{
    0 + 0"
check "an edit to a body exits 1" test "$?" -eq 1
check "an edit to a body says the contract's text is the same" grep -q "REVISED .*though its own text did not" "$tmp/seen.txt"
after_edit specs/Lib.antt "2 + twice n" "3 + twice n"
check "an edit to a recursive spec exits 1" test "$?" -eq 1
check "an edit to a recursive spec shows REVISED" grep -q 'below_twice  *REVISED' "$tmp/seen.txt"
after_edit src/lib.rt "specs.One use lid" "specs.Two use lid"
check "a changed ghost import exits 1" test "$?" -eq 1
check "a changed ghost import shows REVISED" grep -q 'below_lid  *REVISED' "$tmp/seen.txt"
after_edit src/lib.rt "below_x(x: u8) -> u8" "below_x(x: u64) -> u64"
check "a changed number type exits 1" test "$?" -eq 1
check "a changed number type shows REVISED" grep -q 'below_x  *REVISED' "$tmp/seen.txt"
after_edit src/lib.rt "enum Kind { A, B }" "enum Kind { A, B, C }"
check "a changed enum exits 1" test "$?" -eq 1
check "a changed enum shows REVISED" grep -q 'below_kinds  *REVISED' "$tmp/seen.txt"
rm -rf "$seen_copy"

# Crates from strangers. Each of these used to pick a target, read a file or skip a function without a word.
odd=work/odd_crate
odd_crate() {  # odd_crate TEXT: a copy of bigger_fixed with TEXT as its build file
  rm -rf "$odd"; mkdir -p work; cp -r cases/bigger_fixed "$odd"
  printf '%s\n' "$1" > "$odd/BUILD.bazel"
}
load='load("//bazel:rules.bzl", "rattle_library")'
real='rattle_library(name = "odd_crate")'
odd_crate "$load
# rattle_library(name = \"decoy\")
$real"
./couplet check --no-witness --json "$odd" > "$tmp/odd.json" 2>/dev/null
check "a target inside a comment is skipped" test "$?" -eq 0
check "the real target is checked" python3 -c "
import json; r, = json.load(open('$tmp/odd.json'))['crates']
assert r['target'] == 'odd_crate' and r['functions'][0]['verdict'] == 'tight' and r['unread_public'] == 0, r"
odd_crate "$load
$real
rattle_library(name = \"other\")"
check "two targets stop with one line" one_line "more than one Rattle target" check "$odd"
odd_crate "$load
[rattle_library(name = n) for n in [\"odd_crate\"]]"
check "a target in a loop stops with one line" one_line "isn't a plain top-level target" check "$odd"
for by_hand in root srcs specs proofs; do
  odd_crate "$load
rattle_library(name = \"odd_crate\", $by_hand = [\"src/real.rt\"])"
  check "$by_hand set by hand stops with one line" one_line "sets $by_hand by hand" check "$odd"
done
odd_crate "load(\":mine.bzl\", \"rattle_library\")
$real"
check "someone else's rule stops with one line" one_line "doesn't load rattle_library from //bazel:rules.bzl" check "$odd"
odd_crate "$load
$real"
ln -s ../../../README.md "$odd/src/notes.txt"
check "a link out of the crate stops with one line" one_line "points outside the crate" check "$odd"
rm "$odd/src/notes.txt"; ln -s nowhere "$odd/src/notes.txt"
check "a broken link stops with one line" one_line "is a broken link" check "$odd"
rm "$odd/src/notes.txt"; ln -s .. "$odd/src/up"
check "a link to its own folder stops with one line" one_line "a folder it is in" check "$odd"
rm "$odd/src/up"; ln -s lib.rt "$odd/src/copy.txt"
cat >> "$odd/src/lib.rt" <<'EOF'

pub mod deep {
    pub fn loose(x: u8) -> u8
        ensures { result ≤ x }
    {
        x
    }
}
EOF
./couplet check --no-witness "$odd" > "$tmp/odd.txt" 2>/dev/null
check "an unread public function exits 2" test "$?" -eq 2
check "a link inside the crate is fine" grep -q 'odd_crate::bigger  *ONE-LINER' "$tmp/odd.txt"
check "an unread public function is counted" grep -q '^odd_crate: 1 public function not read, so not checked' "$tmp/odd.txt"
rm "$odd/src/copy.txt"

# A build file must mean the same for Couplet's copy as for the crate, and leave no proof out.
odd_crate "$load
rattle_library(name = \"odd_crate\", deps = [\"//library/std\" if package_name() == \"x\" else \"//library/core\"])"
check "a build file that looks at its folder stops with one line" one_line "isn.t a plain value" check "$odd"
odd_crate "$load
rattle_library(name = \"odd_crate\", unproved = [\"m\"])"
check "unproved modules stop with one line" one_line "sets unproved by hand" check "$odd"

# A quote in an AnTT comment opens nothing for Rattle. Couplet once took it for a string and hid what followed.
odd_source() {  # odd_source: a plain crate whose src/lib.rt is stdin
  odd_crate "$load
$real"
  { printf '#![targets("x86_64-linux")]\n\n'; cat; } > "$odd/src/lib.rt"
  ./couplet check --no-witness "$odd" > "$tmp/odd.txt" 2>/dev/null
}
odd_source <<'EOF'
pub fn tight(x: u8) -> u8
    ensures {
        result ≡ x -- "
    }
{
    x
}

pub fn loose(x: u8) -> u8
    ensures { result ≤ 255 }
{
    x
}

pub fn also_tight(x: u8) -> u8
    ensures {
        result ≡ x -- "
    }
{
    x
}
EOF
check "a quote in an AnTT comment exits 2" test "$?" -eq 2
check "a quote in an AnTT comment stops this crate" grep -q "couldn't read the source (a contract has .* in it, on line" "$tmp/odd.txt"
odd_source <<'EOF'
#[total]
pub fn first(x: u8) -> u8
    ensures {
        result ≡ x -- "
    }
{
    x
}

#[total]
pub fn wrap(x: u64) -> u64
    ensures {
        result % 256 ≡ x % 256 {- " }
{ x }
#[total]
pub fn wrap(x: u8) -> u8
    ensures { result % 256 ≡ x % 256 }
/* -}
    } // */
{
    x
}
EOF
check "a function inside an AnTT comment is not read" test "$?" -eq 2 -a -z "$(grep ONE-LINER "$tmp/odd.txt")"

# Functions Couplet can't list still count.
odd_source <<'EOF'
macro_rules! mk {
    ($v:vis) => {
        #[total]
        $v fn loose(x: u8) -> u8
            ensures { result ≤ 255 }
        {
            x
        }
    };
}
mk!(pub);

pub fn same(x: u8) -> u8
    ensures { result ≡ x }
{
    x
}
EOF
check "a function written by a macro exits 2" test "$?" -eq 2
check "a function written by a macro is counted" grep -q '^odd_crate: 1 public function not read' "$tmp/odd.txt"
odd_crate "$load
$real"
mkdir "$odd/real"; ln -s ../real "$odd/src/a"
printf '#![targets("x86_64-linux")]\n\npub mod a;\n\npub mod hidden {\n    pub fn loose(x: u8) -> u8\n        ensures { result ≤ 255 }\n    {\n        x\n    }\n}\n' > "$odd/src/lib.rt"
printf 'pub mod b;\n' > "$odd/src/a.rt"
printf 'pub fn tight(x: u8) -> u8\n    ensures { result ≡ x }\n{\n    x\n}\n' > "$odd/real/b.rt"
./couplet check --no-witness "$odd" > "$tmp/odd.txt" 2>/dev/null
check "a linked folder doesn't hide an unread function" grep -q '^odd_crate: 1 public function not read' "$tmp/odd.txt"

# A macro from another crate can ask where it is, and Couplet's copy is somewhere else.
odd_crate "$load
rattle_library(name = \"odd_crate\", const_eval = True, deps = [\"//$(python3 -c "import couplet; print(couplet.module_path(couplet.HERE / 'work/odd_below'))")\"])"
below=work/odd_below
rm -rf "$below"; cp -r cases/bigger_fixed "$below"
printf '%s\n\nrattle_library(name = "odd_below")\n' "$load" > "$below/BUILD.bazel"
printf '#![targets("x86_64-linux")]\n\n#[macro_export]\nmacro_rules! here {\n    () => { file!() };\n}\n' > "$below/src/lib.rt"
cp -r cases/asks_where/specs "$odd/"
cp cases/asks_where/proofs/Lib.antt "$odd/proofs/Lib.antt"
long=$(python3 -c "import couplet; print(len(str(couplet.module_path(couplet.HERE / 'work/odd_crate/src/lib.rt'))))")
sed '/^pub const TEXT/d; /^#\[total\]/,$d; s/file!()/odd_below::here!()/' cases/asks_where/src/lib.rt > "$odd/src/lib.rt"
printf '#[total]\npub fn by_path(x: u8) -> u8\n    ensures { specs.pinned %s types.PATH x result }\n{\n    255\n}\n' "$long" >> "$odd/src/lib.rt"
check "a crate that uses another crate's file!() builds with a loose body" bash -c "cd ../.. && bazel build //$(python3 -c "import couplet; print(couplet.module_path(couplet.HERE / 'work/odd_crate'))")"
sed -i 's/^    255$/    x/' "$odd/src/lib.rt"   # the copy needs a body that fits its own, tighter contract
./couplet check --no-witness "$odd" > "$tmp/odd.txt" 2>/dev/null
check "another crate's file!() is a DRAFT, not a ONE-LINER" test "$?" -eq 2 -a -n "$(grep 'by_path  *DRAFT' "$tmp/odd.txt")"
# The same macro after a contract that ends on a line like a comment. In a contract, `//` doesn't start one.
printf '#![targets("x86_64-linux")]\n\npub fn same(x: u8) -> u8\n    ensures {\n        result ≡ x {-\n        // -} } { x } #[macro_export] macro_rules! here { () => { file!() }; }\n' > "$below/src/lib.rt"
./couplet check --no-witness "$odd" > "$tmp/odd.txt" 2>/dev/null
check "a line like a comment doesn't hide another crate's file!()" grep -q 'by_path  *DRAFT .*may use `file!`' "$tmp/odd.txt"
rm -rf "$below"

# `#[path]` can load a module from any file. Couplet says it can't follow, even with --no-fail.
odd_crate "$load
$real"
printf '\npub mod a;\n' >> "$odd/src/lib.rt"
printf '#[path = "real.txt"]\npub mod b;\n' > "$odd/src/a.rs"
printf 'pub fn anything(x: u8) -> u8 {\n    x\n}\n' > "$odd/src/real.txt"
./couplet check --no-witness --no-fail "$odd" > "$tmp/odd.txt" 2>/dev/null
check "#[path] exits 2, even with --no-fail" test "$?" -eq 2
check "#[path] is named in the report" grep -q 'src/a.rs uses #\[path\], and Couplet can.t follow' "$tmp/odd.txt"

# These hide `file!()` in a file that Couplet doesn't open. All three were ONE-LINERs for a loose contract.
hides_path() {  # hides_path CODE DEPS FILE: a crate whose contract is loose as long as PATH is the length of FILE's path
  odd_crate "$load
rattle_library(name = \"odd_crate\", const_eval = True, deps = [$2])"
  cp -r cases/asks_where/specs "$odd/"
  cp cases/asks_where/proofs/Lib.antt "$odd/proofs/Lib.antt"
  { printf '#![targets("x86_64-linux")]\n\n%s\n\n' "$1"
    printf '#[total]\npub fn by_path(x: u8) -> u8\n    ensures { specs.pinned %s types.PATH x result }\n{\n    x\n}\n' "$(python3 -c "import couplet; print(len(str(couplet.module_path(couplet.HERE / '$odd/src/$3'))))")"
  } > "$odd/src/lib.rt"
}
below_label="\"//$(python3 -c "import couplet; print(couplet.module_path(couplet.HERE / 'work/odd_below'))")\""
in_hidden='pub mod a;
pub const PATH: usize = a::hidden::PATH;'

hides_path "$in_hidden" "" hidden.txt
printf '#! "\n#[path = "hidden.txt"] pub mod hidden; // "\n' > "$odd/src/a.rs"
printf 'pub const PATH: usize = core::file!().len();\n\npub fn unseen(x: u8) -> u8 {\n    x\n}\n' > "$odd/src/hidden.txt"
./couplet check --no-witness --no-fail "$odd" > "$tmp/odd.txt" 2>/dev/null
check "#[path] after a line like #! \" exits 2" test "$?" -eq 2 -a -z "$(grep ONE-LINER "$tmp/odd.txt")"

mkdir -p "$below/src"
printf '%s\n\nrattle_library(name = "odd_below")\n' "$load" > "$below/BUILD.bazel"
printf '#![targets("x86_64-linux")]\n\n#[macro_export]\nmacro_rules! load {\n    ($m:meta $($rest:tt)*) => { #[$m] $($rest)* };\n}\n' > "$below/src/lib.rt"
hides_path "$in_hidden" "$below_label" hidden.txt
printf 'odd_below::load!(path = "hidden.txt" pub mod hidden;);\n' > "$odd/src/a.rs"
printf 'pub const PATH: usize = core::file!().len();\n' > "$odd/src/hidden.txt"
./couplet check --no-witness --no-fail "$odd" > "$tmp/odd.txt" 2>/dev/null
check "a #[path] that a macro puts together exits 2" test "$?" -eq 2 -a -z "$(grep ONE-LINER "$tmp/odd.txt")"

mkdir -p "$below/other"; rm "$below/src/lib.rt"
printf '# "//bazel:rules.bzl"\nload(":w.bzl", "rattle_library")\n\nrattle_library(name = "odd_below")\n' > "$below/BUILD.bazel"
printf 'load("//bazel:rules.bzl", _library = "rattle_library")\n\ndef rattle_library(name):\n    _library(name = name, root = "other/lib.rt", srcs = ["other/lib.rt"])\n' > "$below/w.bzl"
printf '#![targets("x86_64-linux")]\n\n#[macro_export]\nmacro_rules! here {\n    () => { file!() };\n}\n' > "$below/other/lib.rt"
hides_path 'pub const PATH: usize = odd_below::here!().len();' "$below_label" lib.rt
./couplet check --no-witness "$odd" > "$tmp/odd.txt" 2>/dev/null
check "a crate below with a build rule of its own means DRAFT" grep -q 'by_path  *DRAFT' "$tmp/odd.txt"
rm -rf "$below"

# A module that is a link to another one has functions of its own.
odd_crate "$load
$real"
mv "$odd/src/lib.rt" "$odd/src/a.rt"
sed -i '/^#!\[targets/d' "$odd/src/a.rt"
ln -s a.rt "$odd/src/b.rt"
printf '#![targets("x86_64-linux")]\n\npub mod a;\npub mod b;\n' > "$odd/src/lib.rt"
./couplet check --no-witness "$odd" > "$tmp/odd.txt" 2>/dev/null
check "a crate with a linked module exits 0" test "$?" -eq 0
check "a linked module is checked like any other" grep -q 'odd_crate::b::bigger  *ONE-LINER' "$tmp/odd.txt"

# A broken ledger or attempts file gives one line and exit 2. Exit 1 would read as COUPLET.
printf '{"some/crate:f": {"hash": "full2-0"}}' > "$tmp/no_reason.json"
no_reason() { COUPLET_LEDGER="$tmp/no_reason.json" one_line "some/crate:f has no reason" check cases/bigger_weak; }
check "a ledger entry without a reason is one line" no_reason
attempts_for() { echo "$tmp/attempts/$(python3 -c "import couplet, re; print(re.sub(r'\W', '_', str(couplet.module_path(couplet.HERE / '$1'))))")"; }
attempts=$(attempts_for cases/shut_spec)
mkdir -p "$attempts"
printf '[[attempt]\n' > "$attempts/no_name.toml"
COUPLET_ATTEMPTS="$tmp/attempts" ./couplet check cases/shut_spec > "$tmp/attempts.txt" 2>&1
check "a broken attempts file exits 2 with no traceback" test "$?" -eq 2 -a -z "$(grep Traceback "$tmp/attempts.txt")" -a -n "$(grep "can't read .*toml" "$tmp/attempts.txt")"
rm -r "$attempts"

# Six functions with the same contract. It's loose at one size, and that size stands inside a spec, so each has a saved attempt.
cp -r cases/shut_spec/attempts "$(attempts_for cases/shut_spec)"
COUPLET_ATTEMPTS="$tmp/attempts" COUPLET_ATTEMPT_LOG="$tmp/shut_spec.log" ./couplet check cases/shut_spec > "$tmp/shut_spec.txt" 2>/dev/null
attempt() {  # attempt FUNCTION VERDICT ANSWER: the verdict, and what the log says about the function's attempt
  grep -q "::$1  *$2 " "$tmp/shut_spec.txt" && grep "\"function\": \"$1\"" "$tmp/shut_spec.log" | grep -q "$3"
}
check "a right pair counts when it names the spec to open" attempt right_pair COUPLET "verdict stands"
check "without the name the same pair is DRAFT" attempt no_name DRAFT "refused by AnTT.*write the line .unfolding"
check "a wrong pair is still refused by AnTT" attempt wrong_pair DRAFT "refused by AnTT.*77 < room 4"
check "a name that isn't there is refused by AnTT" attempt unknown_name DRAFT "refused by AnTT.*rooms. is not a definition"
check "more than a name is refused before building" attempt free_text DRAFT "refused before building: unfolding takes only names"
check "an attempt that hides its lemma in a comment is refused" attempt hidden DRAFT "refused before building: uses -}"

# Bytes that aren't text give one line about this crate, not a traceback.
odd_crate "$load
$real"
printf '\377' >> "$odd/src/lib.rt"
./couplet check --no-witness "$odd" > "$tmp/odd.txt" 2>&1
check "a source file that isn't text exits 2" test "$?" -eq 2 -a -z "$(grep Traceback "$tmp/odd.txt")"
odd_crate "$load
$real"
printf -- '-- \377\n' >> "$odd/proofs/Lib.antt"
./couplet check --no-witness "$odd" > "$tmp/odd.txt" 2>&1
check "a proof file that isn't text exits 2" test "$?" -eq 2 -a -z "$(grep Traceback "$tmp/odd.txt")"
rm -rf "$odd"

# AnTT shortens a long contract, and the short text can have a bracket without its partner.
cut=work/cut_brackets; rm -rf "$cut"; cp -r cases/bigger_weak "$cut"
python3 -c "
expr = '(' * 40 + 'x' + ' + 1) * 2' * 40
open('$cut/src/lib.rt', 'w').write('''#![targets(\"x86_64-linux\")]

pub fn low(x: u8) -> u8
    ensures { result ≤ %s }
{
    0
}
''' % expr)"
./couplet check --no-witness --json "$cut" > "$tmp/cut_brackets.json" 2>/dev/null
check "a bracket cut from its partner doesn't stop the run" python3 -c "
import json; r, = json.load(open('$tmp/cut_brackets.json'))['crates']
assert r['functions'][0]['verdict'] in ('loose', 'unknown'), r"
rm -rf "$cut"

rm -rf "$tmp"
echo "$failures failed"
exit $((failures > 0))
