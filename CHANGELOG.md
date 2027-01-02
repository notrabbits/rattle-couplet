# Changelog

One line per release: what Couplet can now check, and what it found.

## 0.9.0 (2027-01-01)

Couplet reads more of the types that real crates are made of, and keeps the verdicts that are done when a crate runs
out of time.

`check --minutes 30` is new. It gives Couplet's questions about each crate 30 minutes, not the usual ten. When the time
is up, the functions that are done keep their verdicts once a last build confirms them, and the others are DRAFT. Before,
the whole crate could end as DRAFT. Those last builds may run past the limit, so a crate can take up to twice the
minutes you set, and the two bodies for each COUPLET are built after that. If no function is done in time, they're all
still DRAFT.

What it can check now:
- Slices of any type that Couplet reads, like `&[Move]` or `&[&[u8]]`, and arrays of up to 128 items.
- Structs and enums from a crate that this one needs.
- Lengths and types that go by a name, like `[u8; KEY_LEN]` or `Key`.
- Structs with no field, or with a ghost field. A ghost field is a claim about the others, and counts like a `requires`.
- Types with a model, and types from another crate with a private field. Couplet can't make such a value. So if a
  function returns one, a ONE-LINER needs `#[total]`, and a loose contract is most often a DRAFT.
- `const fn`, and functions in an `impl` block that don't take `self`.
- Loose functions that their crate proves by hand.
- Outside a Rattle checkout, crates whose tests need a crate that only they name. Before, all of it was DRAFT.

It also looks harder for a second answer: right beside one that AnTT names, and right behind the limits in a contract,
like a message that's one byte too long. That input shows as `[0; 1048577]`.

What changes in the report, also for your scripts:
- Each ONE-LINER says "exact equality" or "model equality", and the last line counts both. With a model, two values can
  look the same to the contract and still differ inside. In the JSON that's the new field `equality`.
- In the JSON, the reason `timeout` means that the time was up before Couplet was done with that function. The others in
  the crate can have a verdict.
- If only Rattle's proof of `#[total]` says that a result exists, the line says "unless the code runs out of room".
  `#![total]` at the top of a crate counts too.
- Methods in a simple generic block, like `impl<T: Copy> Wrapper<T>`, are listed as DRAFT. Before, they were only
  counted as not read.

Some verdicts can go from ONE-LINER to DRAFT. Rattle's proof of `#[total]` doesn't count anymore in a crate with foreign
functions, or one that may use `sum` from `std::alloc`. And if a build breaks while Couplet looks for a result that
passes, the functions it still had a question about are DRAFT. If Rattle has another name for a contract than Couplet
expects, only that function is DRAFT now, not the whole crate.

In Rattle's tests and examples, `scan.py` counts 138 functions that Couplet reads. With 0.8.0 it was 72.

What it can't do yet:
- Read floats, functions generic over a type or a number, generic types, or functions that return a `&mut`.
- Read functions in traits or `mod` blocks.
- Save time on a slow crate in a Rattle checkout. Each step builds the crate again.
- Use the Foundation's preview 4 in the GitHub Action. That one still fetches preview 3.
- Tell whether a contract asks for the right answer. It only looks at how many pass.

## 0.8.0 (2026-12-25)

Couplet reads many more types now, works outside a Rattle checkout, and has four new commands.

Run older verdicts again. Couplet is stricter now, so some contracts go from ONE-LINER to DRAFT. Every input that
`requires` allows should have a result that passes. 0.7.0 only tried a few inputs, so a ONE-LINER could hide one where
nothing does. Now Couplet asks AnTT to prove it for every allowed input. If AnTT can't, and names an input that Couplet
can't try, it's a DRAFT. That doesn't mean the contract is wrong. If AnTT proves that nothing passes at an input, it's
a WRITER'S BLOCK. Otherwise, if every input tried has a result, it stays a ONE-LINER, and its line says that the others
weren't checked.

Six published ONE-LINERs are DRAFT now: zlib's `load16`, `load32` and `load64`, and `match8`, `match16` and `match32`
with the contracts from Open Rattle PR 1060. AnTT still proves that at most one result passes, but not that every input
has one. A crate that may use `include_bytes!` is DRAFT too, since Couplet's copy could give it other bytes.

What it can check now:
- Signed integers, `u128`, `char`, `&str`, `String`, `Option`, `Result`, tuples, arrays of up to 96 items, `Vec`,
  slices of any integer, and your own structs and enums made of those.
- `&T`, `&mut T`, `&self` and `&mut self`, and results that are `&T`. A contract that allows two different new values
  behind a `&mut` is a COUPLET.
- With any of these, a ONE-LINER needs the proof that every input has a result, or it's a DRAFT. If the proof stops at
  lists of a million items, the line says so.
- `ensures { ⊤ }` on a number. Any result passes, and it can be a COUPLET now. Before, it was a DRAFT.
- More contracts that are written case by case, like `x < lo → result ≡ lo`, or that use a spec that calls itself.
- Crates with two `impl` blocks for one type, and usually those with a variable called `file`. Before, they were DRAFT.
- Crates in any folder, with the Rattle Foundation's prebuilt compiler for 64-bit x86 Linux. A GitHub Action can do
  that on every push.

In Rattle's tests and examples, it reads 72 of the 352 public functions that `scan.py` counts. 0.7.0 read 39.

New commands:
- `skim` takes a quick look, even before Rattle accepts the crate's functions. What it says is likely, never a verdict.
- `hunt` runs the functions on small inputs, and looks for one that the contract allows and that breaks the code.
  Finding nothing isn't a proof.
- `read` shows results that a contract allows and refuses, at a few inputs.
- `compare` says what callers lose and gain when a contract changes.

For your scripts: if Couplet itself crashes, it exits 2 now. Before, that was 1, as for a COUPLET. And in the JSON, a
DRAFT with the reason `no_answer` may have no `example`.

What it can't do yet:
- Read floats, functions generic over a type, functions that return a `&mut`, or types that are generic, have a ghost
  field or a model of their own, or come from another crate.
- Read functions in traits, generic `impl`s or `mod` blocks. `check` says how many it left out.
- Use `strengthen` or `--keep` on a function with a `&` or `&mut`, other than a `&str` or a slice like `&[u8]`.
- Try texts that aren't plain ASCII.
- Notice when a definition changes in another crate, under a contract you accepted.
- Tell whether a contract asks for the right answer. It only looks at how many pass.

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
