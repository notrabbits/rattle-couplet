"""Writes two crates from golden.json: golden_weak and golden_strong. Each has one module per case, with the right body."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROOFS = """from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where

pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic
"""

def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")

cases = json.loads((HERE / "golden.json").read_text(encoding="utf-8"))["cases"]
for kind in ("weak", "strong"):
    crate = HERE / f"golden_{kind}"
    names = [case["id"].replace("-", "_") for case in cases]
    for name, case in zip(names, cases):
        top = case["top"] + "\n\n" if "top" in case else ""
        clauses = "".join(f"    {clause}\n" for clause in case[kind])
        write(crate / "src" / f"{name}.rt", f"{top}{case['signature']}\n{clauses}{{\n    {case['right']}\n}}\n")
    mods = "".join(f"pub mod {name};\n" for name in names)
    write(crate / "src/lib.rt", f'#![targets("x86_64-linux")]\n#![total]\n\n{mods}')
    write(crate / "proofs/Lib.antt", PROOFS)
    write(crate / "BUILD.bazel", f'load("//bazel:rules.bzl", "rattle_library")\n\nrattle_library(name = "golden_{kind}")\n')
