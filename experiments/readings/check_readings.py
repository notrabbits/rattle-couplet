#!/usr/bin/env python3
"""Asks AnTT which results each contract in predictions.toml and predictions_limit.toml allows at its input.

For every result there are two statements: it meets the contract, or it can't. If AnTT accepts neither, the result is
"not settled". One more statement says that no other result meets it.

AnTT gets a contract's statements in one file. The ones it reports an error for are taken out until a build of the rest
passes. That last file goes to lemmas/.

Run it in a copy of Couplet inside a built Rattle checkout: python3 experiments/readings/check_readings.py"""
import sys, tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import couplet as c

# grind doesn't look inside these unless the proof names them.
UNFOLD = {"bin_of": "Rattle.heap.specs.Sizes.bin_size", "match_about": "replicate"}
# For equal_bytes grind alone had no answer in 60 seconds. This proof takes 0, 1 and everything above them in turn.
CASES = "elim [ zero ↦ λ fits met. grind | suc zero ↦ λ fits met. grind | suc (suc more) ↦ λ fits met. grind (met) ]"
IMPORTS = ["from Prim.Native.Nat use suc, zero"]


def statements(f, contract):
    """{name: (facts about numbers, what it says, its proof)}, with the contract written the way Couplet's
    confirm_lemma writes it."""
    at, ret = contract["input"], c.Ty(f.ret)
    args = " ".join(c.literal_args(f, at))
    requires, ensures = f"{c.req_name(f)} ct cc {args}", f"{c.ens_name(f)} ct cc {args}"
    said = {"input": ([fact for p, t in f.params for fact in c.Ty(t).real_ranges(at[p])], requires, "grind")}
    for result in contract["allow"] + [contract["refuse"]]:
        said[f"allows-{result}"] = (ret.real_ranges(result), f"{ensures} {result}", "grind")
        said[f"refuses-{result}"] = (ret.real_ranges(result), f"{ensures} {result} → ⊥", "λ met. grind (met)")
    these = " ⊎ ".join(f"(other ≡ {result})" for result in contract["allow"])
    said["no-others"] = ([], f"(other : ℕ) → {ret.ranges('other')[0]} → {ensures} other → {these}",
                         CASES if f.name == "equal_bytes" else "λ other fits met. grind (fits, met)")
    return said


def lemma(f, name, facts, says, proof):
    parts = [(fact, "omega") for fact in facts] + [(says, proof)]
    unfold = f"unfolding {UNFOLD[f.name]}\n" if f.name in UNFOLD else ""
    return (f"pub {f.cname}-{name} {{𝓁}} : {c.ctx(f)} → {' × '.join(f'({part})' for part, _ in parts)}\n"
            f"{unfold}{f.cname}-{name} ct cc = ({', '.join(proof for _, proof in parts)})")


def accepted(f, crate, said):
    """The file with every statement that AnTT accepts. A build has passed with all of them in it."""
    copy, target = c.make_copy(crate, "_readings"), c.crate_target(crate)
    file = c.Lemmas(target, [f], IMPORTS)
    for name, parts in said.items():
        file.add(name, lemma(f, name, *parts))
    while True:
        (copy / "proofs" / "Couplet.antt").write_text(file.text)
        ok, output, _ = c.bazel_build(copy, target)
        if ok:
            return file
        failed = {file.key_at(line) for path, line, _ in c.errors_by_line(output, "Couplet.antt")
                  if path.endswith("Couplet.antt")} - {None}
        if not failed:
            raise SystemExit(f"this build failed, but not because of a statement:\n{output}")
        file = file.without(failed)


def check(contract):
    crate = c.find_crate(contract["crate"])
    f, = [f for f in c.read_crate(crate, c.root_file(crate)) if f.name == contract["function"]]
    file = accepted(f, crate, statements(f, contract))
    if "input" not in file.texts:
        raise SystemExit(f"{f.name}: AnTT didn't accept that requires allows this input")
    (HERE / "lemmas" / f"{f.cname}.antt").write_text(file.text)

    print(f"\n{f.name}")
    allowed = []
    for result in contract["allow"] + [contract["refuse"]]:
        yes, no = f"allows-{result}" in file.texts, f"refuses-{result}" in file.texts
        if yes and no:
            raise SystemExit(f"AnTT accepted both statements about {result}, so something is wrong with them")
        answer = "allowed" if yes else "refused" if no else "not settled"
        predicted = "refused" if result == contract["refuse"] else "allowed"
        print(f"  {result}: {answer}" + (f" (predicted: {predicted})" if answer != predicted else ""))
        allowed += [result] if yes else []
    # The count is exact only if AnTT accepted each of these results, and also that there are no others.
    exact = "no-others" in file.texts and allowed == contract["allow"]
    print(f"  readings: {'exactly' if exact else 'at least'} {len(allowed)}"
          + (" (predicted: no others)" if not exact and not contract["others"] else ""))


if __name__ == "__main__":
    (HERE / "lemmas").mkdir(exist_ok=True)
    for old in (HERE / "lemmas").glob("*.antt"):
        old.unlink()
    for predictions in ("predictions.toml", "predictions_limit.toml"):
        for contract in tomllib.loads((HERE / predictions).read_text())["contract"]:
            check(contract)
