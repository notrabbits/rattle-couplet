# Nine bit functions from Rattle's core library

Core's `num/bits.rt` and `num/counting.rt` have nine functions that count, find or move the bits of a number.
How many results does each contract allow? Couplet won't check `library/core` itself, because its build file sets
`unproved`. So this crate has 36 small wrappers, the nine functions for `u8`, `u16`, `u32` and `u64`.
Each one makes a single call to the library's function and has the library's own contract, with only the type, the
width and a few names filled in: `self` is `x`, and the specs have shorter names.

## Results

All 36 contracts allow at most one result for each input.

| The library's contract, checked through a wrapper | `u8` | `u16` | `u32` | `u64` | What proved it |
|---|---|---|---|---|---|
| `count_ones` | ONE-LINER | ONE-LINER | ONE-LINER | ONE-LINER | `omega`, no help needed |
| `count_zeros` | ONE-LINER | ONE-LINER | ONE-LINER | ONE-LINER | `omega`, no help needed |
| `rotate_left` | ONE-LINER | ONE-LINER | ONE-LINER | ONE-LINER | `omega`, no help needed |
| `rotate_right` | ONE-LINER | ONE-LINER | ONE-LINER | ONE-LINER | `omega`, no help needed |
| `leading_zeros` | ONE-LINER | ONE-LINER | ONE-LINER | ONE-LINER | `grind`, no help needed |
| `leading_ones` | ONE-LINER | ONE-LINER | ONE-LINER | ONE-LINER | `grind`, no help needed |
| `swap_bytes` | ONE-LINER | ONE-LINER | ONE-LINER | ONE-LINER | `grind`, no help needed |
| `trailing_zeros` | ONE-LINER | ONE-LINER | ONE-LINER | ONE-LINER | `grind` for `u8`, saved proof attempts for the others |
| `trailing_ones` | ONE-LINER | ONE-LINER | ONE-LINER | ONE-LINER | `grind` for `u8`, saved proof attempts for the others |

Every ONE-LINER has a proof AnTT checked. Without the [saved attempts](attempts), the last two rows are DRAFT for `u16`,
`u32` and `u64`. The attempts were written for `u8` and then reused for the wider types, where each was accepted on its
first try. For `u8` only `trailing_ones` needed a second one: the first didn't import the minus sign. Couplet didn't ask
`grind` about functions with only numbers then, so there are attempts for all of the last five rows.

`trailing_zeros` needed an idea: if two results differ, every bit below the larger one is 0, but the bit at the
smaller one is 1. `trailing_ones` is the same with the bits flipped.

## Why this says something about the library

- [check_wrappers.py](check_wrappers.py) reads the contracts from the library's source and fills in what its
  macros fill in for each type. That gives the only wrappers it allows, and it refuses anything else in `lib.rt`.
- Rattle proves each wrapper. So every result that the library's contract allows, the wrapper's allows too, and
  if the wrapper's allows only one, so does the library's.
- It doesn't work the other way. A COUPLET here could just mean that the wrapper promises less than the library.

Two wrong contracts for `count_ones` show that both steps can say no. With `result ≡ 0`, Rattle refuses the
wrapper for all four types. With only `result ≤ 8`, 16, 32 or 64, Couplet says COUPLET: at `x = 0` both 1 and 0 pass.

## Run it

In a copy of this repo inside a built Rattle checkout:

```bash
experiments/std_bits/run.sh
```

It checks the rules, tries the wrong contracts and ends with the 36 verdicts. `./couplet check` on its
own doesn't find the saved attempts, because Couplet looks for them by the crate's path.

## Limits

- Only these nine functions for these four types, built only for `x86_64-linux`. Core also has them for `usize`,
  `u128` and the signed types, and it has `reverse_bits`, `from_le_bytes` and `to_le_bytes`. Those weren't checked.
- One result isn't the right result. Couplet counts the results a contract allows. It doesn't say whether the
  library's code meets that contract.
- Uniqueness says at most one result passes, not that one always exists.
- The source of these contracts and of the specs they use is the same as in
  [rattle-foundation/rattle](https://github.com/rattle-foundation/rattle) at
  `70034266a1c8ea2a80da42d839d00df0379486c5`. The compiler and the rest of core that built them aren't all from
  that commit.
