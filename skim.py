"""`couplet skim`: a quick look at a crate's contracts. What it finds is likely, and never a verdict.

`couplet check` asks its questions from inside a crate, so Rattle proves the whole crate again with every round. Skim asks
the same questions from an empty crate next door, and that one only needs the contracts. So nobody proves the crate's
functions, no body gets verified, and AnTT doesn't look for a result at every input. It also works before Rattle accepts
the crate's functions. Only what a contract can rest on has to hold: the proofs in specs/, lemmas/ and proofs/Impls."""

import importlib.machinery
import importlib.util
import itertools
import json
import os
import re
import shlex
import shutil
import sys
import time
from pathlib import Path

import couplet

DOOR = "couplet_skim"   # the name of the empty crate, with a number behind it if a crate here has that name
LIMIT = 180   # seconds for one crate. After that, a full check is the better way
LIKELY = {"loose": "likely loose", "impossible": "likely impossible", "tight": "likely tight", "unknown": "can't tell"}

LIB = """from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where

pub mod Couplet
"""

BUILD = """load("//bazel:rules.bzl", "rattle_library")
load(":theorem.bzl", "theorem")

rattle_library(name = "{door}", deps = {deps}{logic})

theorem(name = "questions", crate = ":{door}")
"""

THEOREM = """load("//bazel:proofs.bzl", "ProofInfo")

def _theorem(ctx):
    return [DefaultInfo(files = depset([ctx.attr.crate[ProofInfo].theorem]))]

# Only the empty crate's theorem. It needs the contracts of the crate next door, but not that crate's theorem.
theorem = rule(implementation = _theorem, attrs = {"crate": attr.label(providers = [ProofInfo])})
"""


class NextDoor:
    """The empty crate that asks about this one, and how to build it."""

    def __init__(self, crate_dir):
        self.crate_dir, self.checkout = crate_dir, couplet.in_checkout(crate_dir)
        self.folder = self.sources = self.name = None
        self.given = {}     # what the crate's own Bazel rule says of what is below it, its features and the like
        self.note = False   # whether to leave the steps of the first round for `couplet hunt`

    def open(self, copy):
        """Set it up beside Couplet's copy of the crate."""
        self.folder = copy.with_name(copy.name + "__skim") if self.checkout else copy / "next-door"
        if self.folder.exists():
            shutil.rmtree(self.folder)
        (self.folder / "src").mkdir(parents=True)
        (self.folder / "proofs").mkdir()
        root = couplet.root_file(self.crate_dir)
        # A usize has to be as wide as it is in the crate.
        (self.folder / "src" / "lib.rt").write_text('#![targets("x86_64-linux")]\n' if couplet.only_64_bits(root.read_text()) else "")
        (self.folder / "proofs" / "Lib.antt").write_text(LIB)
        if self.checkout:
            here, name = f"//{couplet.module_path(copy)}:", couplet.crate_target(self.crate_dir)
            _, args = couplet.build_target(copy, name) or (None, {})
            # It needs what the crate needs, or AnTT would see less from next door. A label of the crate's own folder gets that folder.
            deps, logic = (couplet.ast.unparse(args[key]).replace("':", f"'{here}") if couplet.labels_in(args.get(key)) else ""
                           for key in ("deps", "logic"))
            # No crate can need a program, but Bazel builds a program's tests as a library with the same contracts.
            self.given = {key: couplet.ast.unparse(args[key]) for key in ("crate_features", "crate_edition", "crate_env", "debug_assertions") if key in args}
            self.given |= {"deps": deps} if deps else {}
            deps = (deps + " + ") * bool(deps) + json.dumps([here + name + ".tests" * (root.stem == "main")])
            self.name = free_name(deps)
            (self.folder / "BUILD.bazel").write_text(BUILD.format(door=self.name, deps=deps, logic=f", logic = {logic}" * bool(logic)))
            (self.folder / "theorem.bzl").write_text(THEOREM)
        else:
            path = copy / "Rattle.json"
            manifest = json.loads(path.read_text())
            name, entry = next(iter(manifest["crates"].items()))
            self.name = free_name(json.dumps(manifest))
            manifest["crates"][self.name] = {"path": "next-door", "deps": [*entry["deps"], name]}
            path.write_text(json.dumps(manifest, indent=2) + "\n")

    def ask(self, copy, timeout):
        """One round: let AnTT read the questions, and do nothing else that they don't need."""
        if not self.folder:
            self.open(copy)
        shutil.copyfile(copy / "proofs" / "Couplet.antt", self.folder / "proofs" / "Couplet.antt")
        if self.checkout:
            return couplet.run_group(["bazel", "build", "--check_visibility=false", f"//{couplet.module_path(self.folder)}:questions"],
                                     timeout, cwd=couplet.ROOT)
        # Couplet adds a few lines to the crate's code to check its types. While they stay the same, so do the contracts.
        sources = {path: path.read_bytes() for path in sorted((copy / "src").rglob("*.rt"))}
        known, self.sources = sources == self.sources, sources
        tool, _, *options = couplet.prove_command()
        turn = "again" if known else "note" if self.note else "first"
        return couplet.run_group([sys.executable, "-B", __file__, tool, self.name, turn, *options], timeout, cwd=copy,
                                 env={**os.environ, "CARGO_RATTLE_HOME": str(couplet.WORK / "cargo-rattle")})


def free_name(text):
    """A name for the empty crate that isn't in this text, which names the other crates."""
    return next(name for name in (f"{DOOR}{n or ''}" for n in itertools.count()) if name not in re.findall(r"\w+", text))


def program_of(tool):
    """cargo-rattle is one Python file. In a package that's cargo_rattle.py since preview 3, and cargo-rattle only starts it."""
    beside = Path(tool).resolve().with_name("cargo_rattle.py")
    return beside if beside.is_file() else Path(tool)


def only_the_questions(tool, door, turn, *options):
    """`cargo-rattle prove`, without the steps that the questions don't need. This loads cargo-rattle's program and stands
    between it and the compiler. When `turn` is "again", the contracts are those of the round before. A "note" is a "first" that also
    leaves the words that made each interface in a file."""
    again, note = turn == "again", turn == "note"
    loader = importlib.machinery.SourceFileLoader("cargo_rattle", str(program_of(tool)))
    kit = importlib.util.module_from_spec(importlib.util.spec_from_loader("cargo_rattle", loader))
    sys.modules["cargo_rattle"] = kit
    loader.exec_module(kit)
    run_step, kept = kit.Prove.run_step, Path("target/kept")   # cargo-rattle empties its own folder in every run
    kept.mkdir(parents=True, exist_ok=True)
    make = kit.Crate.__init__
    kit.Crate.__init__ = lambda self, name, folder, root, kind, *rest: make(self, name, folder, root, "lib", *rest)   # no crate can need a program

    crates = []

    def note_step(self, argv):
        crates.append([str(word) for word in argv])
        library = [step["args"] for step in self.kit.recipe if step["mnemonic"] == "RattleInterface" and not step["label"].endswith(".tests")]
        (kept / "steps.json").write_text(json.dumps({"compiler": str(self.compiler.exe), "crates": crates, "library": {
            "steps": library, "source": str(self.kit.p("source")), "built": str(self.kit.p("prebuilt", "library"))}}))

    def needed(self, argv, cwd, what, outputs):
        crate = argv[argv.index("--crate-name") + 1]
        if argv[0] == "theorem" and crate == door and "--tests" not in argv:
            run_step(self, argv, cwd, what, outputs)
        elif argv[0] in ("interface", "contracts"):
            if not again:
                run_step(self, argv, cwd, what, outputs)
                if note and argv[0] == "interface":
                    note_step(self, argv)
            for made in map(Path, outputs):
                shutil.copyfile(*((kept / made.name, made) if again else (made, kept / made.name)))

    kit.Prove.run_step = needed
    if not hasattr(kit.Kit, "still_whole"):   # a newer one remembers what it has read
        kit.Kit.verify = lambda self, say_to=None: None   # cargo-rattle's look at its own files, which takes seconds. A check has it
    sys.argv = [tool, "prove", *options]
    kit.main()


def knows_builder(crate_dir, *more):
    """Whether Skim can stand in front of what builds this crate. It may be a newer cargo-rattle, or a small script that starts it.
    `more` are other parts of it that have to be there."""
    if couplet.in_checkout(crate_dir):
        return True
    text = program_of(couplet.cargo_rattle()).read_bytes()
    return all(part in text for part in (b"\nclass Crate:", b"\nclass Kit:", b"\nclass Prove:", b"def run_step(self, argv, cwd, what, outputs):", *more))


def skim_crate(crate_dir):
    """The report of couplet.check_crate, with a guess for each function in place of its verdict."""
    usual, couplet.CRATE_LIMIT, couplet.SKIM = couplet.CRATE_LIMIT, LIMIT, NextDoor(crate_dir)
    try:
        report = couplet.check_crate(crate_dir, witness=False, log=lambda text: None)
    finally:
        couplet.CRATE_LIMIT, couplet.SKIM = usual, None
    return {**report, "functions": [guess(e) for e in report["functions"]]}


def guess(entry):
    """What Skim says about one function, from what check_held_crate found."""
    verdict, why = entry["verdict"], entry.get("why")
    said = {"function": entry["function"], "guess": LIKELY[verdict]}
    if verdict == "loose":
        said["pair"], why = entry["counterexample"], couplet.detail_of(entry)
    elif verdict == "tight":
        why = "AnTT sees at most one result that passes"
    elif "example" in entry:
        said["at"], why = entry["example"], couplet.detail_of(entry)
    elif entry.get("reason") == "timeout":
        why = f"over Skim's {LIMIT // 60} minutes for one crate"
    elif entry.get("reason") == "build":   # Skim only needs the contracts
        why = why.replace("the crate doesn't build", "the crate's contracts don't build", 1)
    if "changes" in entry:
        said["changes"] = entry["changes"]
    return {**said, "why": why}


def run_skim(args):
    if args.prove and args.json:
        raise couplet.CoupletError("couplet: --prove goes on with a full check, so it can't print JSON. Use couplet check --json.")
    settings, reports, read, doubtful = couplet.load_settings(False), [], [], []
    for crate in args.crates:
        try:
            crate_dir = couplet.find_crate(crate)
        except (couplet.CoupletError, OSError):
            continue   # it says so below, when it's this one's turn
        couplet.require_builder(crate_dir)
        if not knows_builder(crate_dir):
            raise couplet.CoupletError(f"couplet: Skim doesn't know this {couplet.cargo_rattle()}. If it's a script that starts another one, "
                                       "set COUPLET_CARGO_RATTLE to that. If not, use couplet check.")
    for crate in args.crates:
        print(couplet.visible(f"Skimming {crate}..."), file=sys.stderr)
        start = time.time()
        try:
            crate_dir = couplet.find_crate(crate)
            report = {**skim_crate(crate_dir), "checker": couplet.checker_of(crate_dir)}
        except (couplet.CoupletError, OSError) as error:   # one crate that can't be read doesn't end the run for the others
            report = {"crate": crate, "functions": [], "error": str(error).removeprefix("couplet: ")}
        if "error" not in report:
            read.append(crate)
        reports.append({**report, "seconds": round(time.time() - start)})
        if any(e["guess"] in ("likely loose", "likely impossible") for e in report["functions"]):
            doubtful.append(crate)
        if not args.json:
            show(reports[-1], settings)
    code = 2 if any("error" in r for r in reports) else 0
    if args.json:
        couplet.print_json(reports, code)
        return code
    couplet.name_checker(reports)
    if args.prove and doubtful:
        print(couplet.visible("Likely isn't a verdict. So this goes on with: couplet check " + shlex.join(doubtful)) + "\n", flush=True)
        return max(code, couplet.run_check(couplet.argparse.Namespace(command="check", crates=doubtful, no_witness=False, private=False,
                                                                      no_fail=False, plain=False, json=False)))
    if read:
        print(couplet.visible("Likely isn't a verdict. To settle it: couplet check " + shlex.join(read)))
    return code


def show(report, settings):
    color = sys.stdout.isatty() and not os.environ.get("NO_COLOR")
    name = report["crate"].rstrip("/").rsplit("/", 1)[-1]
    if "error" in report:
        print(couplet.visible(f"{name}: {report['error']}"), flush=True)
        return
    print(couplet.visible(f"Skimmed {name} in {report['seconds']} s"))
    rows = [(key, e) for key, said in LIKELY.items() for e in report["functions"] if e["guess"] == said]
    width = max([len(couplet.visible(e["function"])) for _, e in rows], default=0)
    for key, e in rows:
        word = couplet.paint(e["guess"].ljust(17), couplet.color_for(key, settings), color)
        print(f"  {couplet.visible(e['function']).ljust(width)}  {word}  {couplet.visible(e['why'] or '')}")
    if n := report.get("unread_public"):
        print(f"  {n} public function{'s' * (n != 1)} not read")
    print(flush=True)


if __name__ == "__main__":
    only_the_questions(*sys.argv[1:])
