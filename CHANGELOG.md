# Changelog

One line per release: what Couplet can now check, and what it found.

## Unreleased

`ensures { ⊤ }` lets any number pass, and Couplet can say COUPLET for it now. AnTT still has to confirm two results.

A ONE-LINER needs a result at every allowed input. Couplet asks AnTT to prove that now. Before, it only tried a few
inputs, so a contract that nothing meets at 71 could still show ONE-LINER. When AnTT has no such proof, a
ONE-LINER says that only the inputs tried were checked.

Couplet reads `Option`, `Result`, tuples, arrays, `Vec`, slices of any unsigned integer, and your own structs and
enums made of those, also from another file of the crate. It decides more contracts that are written case by case,
too, like `x < lo → result ≡ lo`. With one of these new types, except a struct with named fields that are all numbers
or bools, a ONE-LINER rests on a proof about every allowed input: AnTT's, or Rattle's own if the function is `#[total]`.
Without one it's DRAFT. Rattle's doesn't count in a crate with a word like `out_of_memory` in its code. For a function
that makes a list longer, that proof may cover only lists of up to a million items, and then the ONE-LINER says so.

Specs that call themselves stop it less often. If only such a spec says what `requires` allows, Couplet looks inside
and finds, say, the empty list. If `ensures` gives the answer as a formula, like a hash function's or an encoder's
does, AnTT works that formula out by itself, also when the answer is a long list. A loose contract behind such a spec
can still be DRAFT.

A type can have more than one `impl` block in a file. Before, that turned the whole crate into DRAFT.

Couplet also reads `&T`, `&mut T`, `&self` and `&mut self`, and results that are `&T`. With `&mut`, what the function
leaves behind counts as part of the answer, so a contract that says nothing about it is a COUPLET. With any of these, a
ONE-LINER needs the same proof as with an `Option`.

`couplet skim` takes a quick look at a crate. It names likely pairs without proving the crate, so it also works
before Rattle accepts the crate's functions. What it says is likely, never a verdict.

`couplet hunt` runs a crate's functions on small inputs, in the interpreter that comes with Rattle's compiler. It shows
an input that the contract allows and that breaks the function, and a `requires` that rules it out if a simple one does.
It finds a sum that doesn't fit, an index past the end or an answer that `ensures` refuses, also in a function that
isn't proved yet. Finding nothing isn't a proof.

Couplet doesn't need a Rattle checkout any more. With the Rattle Foundation's prebuilt compiler it checks a crate
in any folder, and there is a GitHub Action that does it on every push. The report says which build judged the
contracts.

A variable called `file` no longer turns a crate into DRAFT, unless a `/` or the word `as` comes right after it, or
the crate, or one it needs, has a `macro_rules!`.

Signed integers, `u128`, `char`, `&str` and `String` can be read now. The texts that Couplet tries are plain
ASCII. A ONE-LINER needs the same proof there as with an `Option`.

`couplet read` prints Margin Notes on one function: at a few inputs, results the contract allows and results it
refuses. AnTT checks each one.

`couplet compare` prints the Second Edition of a crate: what its new contracts take away from callers of the old
ones, and what they add. It compares two folders, or a crate with an older commit of itself.

Two parameters without a name, as in `fn f(_: u8, _: bool)`, no longer stop Couplet, and neither does an attribute
like `#[allow(unused)]` on a parameter. Before, the first was a Python error, and the second turned its whole crate
into DRAFT.

If Couplet itself crashes, it exits 2 now. Before, that was 1, as for a loose contract.

Six published ONE-LINERs are DRAFT now: zlib's `load16`, `load32` and `load64`, and `match8`, `match16` and `match32`
with the contracts from Open Rattle PR 1060. At most one result passes, as before. But the prover stopped at its own
limit, so Couplet can't tell whether every input has one. It doesn't mean the contracts are wrong. The prover named an
input that Couplet can't try, and a ONE-LINER must not hide an input with no answer.

## 0.7.0 (2026-12-23)

Couplet reads byte slices now. It also stops calling some contracts tight that weren't.

Verdicts from 0.6.0 and older should be run again. A ONE-LINER there can be wrong. Until now the fixed code said 0.6.0
too, so the number alone doesn't tell you which one you had.

What changes for your scripts:
- `check` exits 1 for COUPLET or REVISED, and 2 for DRAFT or WRITER'S BLOCK. 0.6.0 exited 0 for every verdict. The new
  option `--no-fail` does that too.
- Reports, witness bodies and the log of saved attempts go to `work/` now, not to `reports/` and `evidence/`.
- `--no-witness` only hides the witness bodies now. Couplet always builds them, and a COUPLET needs Rattle to
  verify both.

What it can do:
- `&[u8]` as a parameter or a result. It finds zlib's `match8`, `match16`, `match32`, `match_about` and
  `extend_match` loose.
- `--private` checks helpers inside a crate. It finds zlib's `header::same_run` loose.
- `strengthen` tries one extra condition on a contract without touching the crate.
- `accept --keep` holds one part of a loose contract fixed, and proves it again on every check.
- A saved attempt with two results can name the specs that AnTT has to look inside. AnTT still checks the pair.

ONE-LINERs that were wrong before:
- A struct with the same name elsewhere in the file, or `u8` renamed to another type. Now Rattle checks each
  type and AnTT checks each field list.
- A `src/lib.rt` or module file that Rattle never compiles.
- A function only the test build has, or one inside an AnTT comment. Now Rattle checks each signature too.
- A `requires` no input can meet. Now a ONE-LINER with a `requires` needs one input AnTT confirms is allowed.
  Without one it is a DRAFT, or WRITER'S BLOCK if AnTT proves that no input is allowed.
- An `ensures` no result can meet, for every input or only for some. Rattle accepts one when the body never
  returns there, or runs out of memory. Now AnTT has to confirm a result at every input Couplet tries, unless
  `requires` rules that input out. Without one it is WRITER'S BLOCK or a DRAFT.
- A contract that reads its own source text (`include_str!`) or path (`file!()`), directly or through a macro
  from another crate. Couplet's copy changes both, so ONE-LINER could be wrong. Now a crate is DRAFT if it, or
  a non-library dependency, has the word `file` or `include_str` anywhere but a comment on its
  own line. That is stricter than needed: a variable called `file` counts too. It is DRAFT too when Couplet
  can't tell what the crate is made of, say because a dependency has a build rule of its own.
- A saved proof attempt that hid lemmas in a comment, its own or another function's. AnTT saw no lemma, so it gave
  no error, and that passed for a proof. Now Couplet refuses block comments in an attempt. It also refuses extra
  inputs and line breaks in the author's name, which could add a made-up line to the report.
- A `spec` clause, or one about memory or IO, beside a plain `ensures`. Those are DRAFT now.

Three published ONE-LINERs are DRAFT now. `clauses::quiet` has a `spec` clause that can take the place of its `ensures`.
The ray tracer's `node::link` has no result that fits a 32-bit `usize` at the largest index, and its body runs out of
memory there on purpose. For zlib's `Bits::skip`, AnTT can't confirm that a result passes. Of the 26 functions
behind the 0.6.0 numbers, 20 are ONE-LINER, 2 COUPLET and 4 DRAFT. The older entries below stay as they were.

The ledger:
- The hash covers the whole contract, the signature, and the crate's source, specs and build file. A changed
  spec shows REVISED.
- Any edit in `src/` shows REVISED too, even inside a function body. The line says when the contract's own text
  is the same.
- Entries saved by an older Couplet show REVISED until you accept them again.
- An entry without a reason, or a broken attempts file, gives one plain line and exit 2, not a traceback.
- A line break or a terminal code in a reason shows as `\n` or `\x1b`. It could print a made-up result before.

Crates from other people:
- Couplet stops on a build file with more than one target, hand-set sources, unproved modules or axioms, or
  anything but plain values. It stops on links that leave the crate, except to Rattle's own `third_party`.
- `check` now exits 2 when a public function goes unread, and prints how many. A gate that passed before can fail.
- `#[path]` can load a module from any file. Couplet could exit 0 with a public function unread, or say ONE-LINER
  for a loose contract. Now it says it can't follow that and exits 2, also with `--no-fail`. It does the same
  when `src/` has a file that isn't `.rt` or `.rs` and the source has the word `path`.
- A module file that is a link to another module file in the crate was left out without a word. Now it's read
  like any other.

Two runs at the same time on one crate shared a work folder, so in theory one could trust the other's answer. Now
the second one stops, says so, and exits 2.

Reading failed builds, from [pull request 3](https://github.com/notrabbits/rattle-couplet/pull/3):
- An error that Rattle reports twice, once for the crate and once for its tests, counts as one.
- A type AnTT cuts short no longer stops the run.

What it can't do yet: see definitions change in other crates, or prove that an answer exists at every input.

## Releases

- 0.1.0: unsigned-integer functions (u8 to u64); found 4 weak test contracts loose and, in real code,
  `tests/programs/by_hand/clauses::small` (`result < 5`) loose; 7 real contracts tight.
- 0.2.0: bool and usize results and parameters (bool via a grind strategy, counterexamples by trying true
  and false at sample inputs); found `is_even` and `in_range` weak contracts loose; reach 8 → 10 of 154,
  adding zlib's `compress_bound` (tight) and `equal_bytes` (DRAFT: its contract is beyond omega).
- 0.3.0: plain structs whose fields are unsigned integers or bools (uniqueness = every field equal);
  found `sort2` and `halve` weak contracts loose; reach unchanged at 10 of 154, since no real checked
  crate returns such a struct from a top-level function.
- 0.4.0: functions generic over a level (`<level l>`), checked for every level; a new strategy reads an
  ensures of the form "res has every property E has" (a Leibniz equality) as res = E. Found 3 more real
  contracts tight (`levels/hidden::down`, `inherits::same`, `block::keep`); reach 10 → 13 of 154.
  Not covered: functions generic over a type (29). They stay DRAFT. Checking them at u8 would add none
  today: most are bounded by traits u8 doesn't implement, and the few where u8 meets the bound (e.g.
  `feeding/sinks::last`, `T: Feed`) or there is no bound take references, closures or futures, which
  Couplet can't check at any type.
- 0.5.0: functions in submodule files (`tables::length_symbol`) and by-value `self` methods of plain
  structs (`Bits::skip`). Found 12 more real contracts tight (7 zlib table functions, zlib `Bits::skip`
  and `Bits::byte`, `counter::count_from_zero`, ray tracer `thrown` and `link`) and
  `tables::distance_symbol` DRAFT (spec predicate beyond omega); reach 13 → 26, now out of 339 since
  submodule and method functions count. Inline `mod x { }` blocks: 21 functions, none qualifies, not
  read. `&self` methods aren't supported. Fixed: AnTT prints at most 100 errors, and lemmas past that
  were taken as proved in the check round (the final build caught it); they are now built again.
- 0.5.1: counterexamples for results that are structs with bool fields (results differing in one field,
  each confirmed by a lemma). Found in the adder dogfood (`reports/DOGFOOD.md`): both loose first
  contracts (full adder, 4-bit adder) COUPLET, both tightened ones ONE-LINER.
- 0.6.0: proof attempts for DRAFT (`attempts/`, at most 3 per function, every one logged in
  `reports/attempts.log`, counted only if the final build passes). Found zlib `equal_bytes` loose: at
  a=0, b=256 both 0 and 1 pass, confirmed by AnTT and by two bodies Rattle verified. `tables::distance_symbol`
  stays DRAFT after 3 refused attempts. Real results: 23 ONE-LINER, 2 COUPLET, 1 DRAFT.
