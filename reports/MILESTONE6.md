# Milestone 6: Couplet on real Rattle code

**Note, 2026-12-22:** `by_hand/clauses::quiet` is DRAFT now. It has a `spec` clause beside its `ensures`, and that clause
can take the place of the others. Couplet read only the `ensures`, so its ONE-LINER claimed too much. Checked again
today, the 26 functions give 22 ONE-LINER, 2 COUPLET and 2 DRAFT. The results below are kept as they were.

**Note, 2026-12-23:** two more are DRAFT now, because a ONE-LINER needs a result at every input Couplet tries. At
`index=4294967295 kind=0`, no result of `node::link` fits a 32-bit `usize`. At `self={word: 0, count: 1, next: 1} count=1`,
AnTT can't confirm a result for zlib's `Bits::skip`. That makes 20 ONE-LINER, 2 COUPLET and 4 DRAFT.

## Reach by release

| Release | Checkable | Out of 154 top-level pub fns in 238 crates |
|---|---|---|
| 0.1.0 | 8 | u8 to u64 only |
| 0.2.0 | 10 | adds bool and usize: zlib `compress_bound` ONE-LINER, `equal_bytes` DRAFT |
| 0.3.0 | 10 | adds structs of those; no new real function qualifies |
| 0.4.0 | 13 | adds level generics (`<level l>`): `levels/hidden::down`, `inherits::same`, `block::keep`, all ONE-LINER |
| 0.5.0 | 26 of 339 | adds submodule files and by-value `self` methods (the total grows, since those functions now count) |

0.5.0 results on all 26 (`reports/release-0.5.log`): 23 ONE-LINER, 1 COUPLET (`clauses::small`),
2 DRAFT: zlib `equal_bytes` and `tables::distance_symbol` (its ensures uses the spec predicate
`IsDistance`, which omega can't unfold). New ONE-LINERs: 7 zlib table functions (`length_symbol`,
`length_base`, `length_extra`, `distance_base`, `distance_extra`, `order`, `reversed_byte`), zlib
`Bits::skip` and `Bits::byte`, `counter::counters::count_from_zero`, and ray tracer `net::thrown` and
`node::link`.

| 0.6.0 | 26 of 339 | no new reach; proof attempts settle zlib `equal_bytes` as COUPLET |

0.6.0 results (`reports/release-0.6.log`): 23 ONE-LINER, 2 COUPLET (`clauses::small`, zlib `equal_bytes`),
1 DRAFT (`tables::distance_symbol`, 3 attempts refused; see `reports/attempts.log`).

Not read: inline `mod x { }` blocks (21 functions, none would qualify) and `&self` methods.

After 0.5.0 the rest are: 165 another result type, 60 another parameter type (including `&self`),
58 no `ensures`, 29 generic over a type. `scan.py` prints this table. (The buckets differ from earlier
lines because scan.py changed; I did not trace each shift.)

## The first run (0.1.0)

Run on 2026-12-20 on this laptop (8 cores), with couplet 0.1.0. Every verdict below comes from a build
that ran; nothing is guessed. Raw output: `milestone6.log` and one JSON file per crate in this folder.

## Which crates

I scanned 238 crates (`tests/programs`, `examples`, `tests/first_programs`), with 154 top-level `pub fn`s
in their root files. Couplet 0.1.0 can check 8 of them. The others are left out, for these reasons:

| Functions | Why Couplet can't check them yet |
|---|---|
| 58 | the result isn't an unsigned integer, or there is no result |
| 50 | generic |
| 29 | no `ensures` |
| 9 | a parameter isn't an unsigned integer |

Functions in submodules and `impl` blocks weren't counted or checked. The 8 that can be checked sit in
6 crates, all in `tests/programs`. `examples` and `tests/first_programs` have none. Each crate took
under 15 seconds, far below the 10-minute limit.

## Results

| Function | Contract (as Rattle computes it) | Verdict | Detail |
|---|---|---|---|
| `by_hand/clauses::small` | `result < 5`, no inputs | COUPLET | 1 and 0 both pass; Rattle verified bodies returning each |
| `separate/a::max` | `result ≡ larger x y` | ONE-LINER | omega |
| `separate/b::baseline` | `result ≡ 1` | ONE-LINER | omega |
| `by_hand/clauses::quiet` | `result ≡ n` | ONE-LINER | omega |
| `by_hand/clauses::in_a_closure` | `result ≡ 2` | ONE-LINER | omega |
| `levels/inherits::seven` | `result ≡ 7` | ONE-LINER | omega |
| `assuming/numbers::second` | `result ≡ b` | ONE-LINER | omega |
| `triples/trait_specs::three` | `result ≡ 3` | ONE-LINER | omega |

No WRITER'S BLOCK and no DRAFT among the checked functions. The 10 DRAFT lines in `milestone6.log` are
functions in the same crates that weren't checked (generic, no `ensures`, or another result type).

## What this says

- Every ONE-LINER here has a contract of the form `result ≡ expression`, which is tight by construction.
  These confirm that Couplet reads real contracts correctly, but none of them is a hard case.
- `small` is loose. It is a test of clauses, so `result < 5` is very likely loose on purpose: a case
  for `couplet accept`.
- Couplet's reach is the main limit today: 8 of 154 functions. Generic functions and other result types
  (`bool`, `Option`, structs, references) are the next step.
