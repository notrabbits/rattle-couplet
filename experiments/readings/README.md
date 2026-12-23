# Readings

A contract, like a poem, can have more than one reading. Here are six contracts, each with one input: some results
that the contract allows there, and one that it doesn't. AnTT, Rattle's proof assistant, checked every "allowed",
"refused" and "no others". You don't have to read AnTT to follow them.

These readings explain contracts. They don't report bugs.

| In a contract | In plain words |
|---|---|
| `requires` | what the caller has to make sure of |
| `ensures` | what the function promises |
| `result` | what the function gives back |
| `a ≡ b`, `a ≢ b` | they are equal, they aren't |
| `A × B` | both A and B |
| `A → B` | if A, then B |

`specs.`, `heap_specs.` and `bit_specs.` only say where a name comes from.

Couplet's verdict is about every input, not only the one shown. ONE-LINER: at most one result passes. COUPLET: two
different results pass for some input. In its words, `omega` is one of AnTT's provers, and a body is a function's
code. For `bin_of` and `equal_bytes`, Couplet was given the two results, and AnTT checked them.

## At least three readings of `bin_of`

Picks which bin a block of memory comes from, in Rattle's heap library.

```
requires { size ≤ heap_specs.max_size }
ensures { heap_specs.IsBinFor size result × (size ≤ 1024 → heap_specs.IsTightBin size result) }
```

| Name | What it means |
|---|---|
| `size` | how many bytes are needed |
| `max_size` | the largest size it takes, 262144 bytes |
| `IsBinFor` | it is one of the bins 0 to 96, and its blocks have room for `size` bytes |
| `IsTightBin` | no smaller block has room. The contract asks for this only up to 1024 bytes |

- **Input:** `size = 1025`.
- **Allowed:** 65, 66 and 96. Their blocks have 1280, 1536 and 262144 bytes.
- **Refused:** 64. Its blocks have 1024 bytes, one too few.
- **Couplet's verdict:** COUPLET, "size=1025 → both 65 and 96 pass; Rattle verified bodies returning 65 and 96". This is
  for [bin_of's contract, copied into a small crate](../heap_bin/README.md).

A maintainer of the library [confirmed](https://github.com/rattle-foundation/rattle/issues/233) that this contract says
too little above 1024 bytes, and wants it tightened. The library's own code still picks the smallest block that
fits, bin 65 here. So it's a loose contract, not a bug.

## Two readings of `equal_bytes`

Counts how many bytes of two numbers are equal, from the lowest one up. It's in Rattle's zlib example.

```
requires { a ≢ b }
ensures few { result < 8 }
ensures equal { take result (specs.little_endian 8 a) ≡ take result (specs.little_endian 8 b) }
```

| Name | What it means |
|---|---|
| `a`, `b` | the two numbers, 8 bytes each |
| `few`, `equal` | what the two promises are called |
| `little_endian 8 a` | the 8 bytes of `a`, lowest first |
| `take result` | the first `result` of them |

- **Input:** `a = 0`, `b = 256`. Their bytes are 0 0 0 0 0 0 0 0 and 0 1 0 0 0 0 0 0.
- **Allowed:** 0 and 1, and no others.
- **Refused:** 2. The second bytes differ.
- **Couplet's verdict:** COUPLET, "a=0 b=256 → both 1 and 0 pass; Rattle verified bodies returning 1 and 0".

The contract says that the bytes it counted are equal. It doesn't say that it counted them all. That's loose on
purpose. A Rattle author explained it in a reply on X: a match has to be right, but it doesn't have to be the longest.
Length only matters for compression.

## At least three readings of `match_about`

Counts how many bytes match at two places in a slice. After `most` matches it may stop, or go on a little. It's in the
zlib example too.

```
requires a { a + most + 32 ≤ length s.now }
requires b { b + most + 32 ≤ length s.now }
ensures few { result ≤ most + 32 }
ensures equal { take result (drop a s.now) ≡ take result (drop b s.now) }
```

| Name | What it means |
|---|---|
| `s.now`, `length s.now` | the bytes in the slice, and how many there are |
| `a`, `b` | the two places, and also what the two `requires` are called |
| `most` | how many matching bytes are enough |
| `few`, `equal` | what the two promises are called |
| `drop a s.now` | the bytes from place `a` on |
| `take result` | the first `result` of those |

- **Input:** `s` is 96 zeroes, `a = 0`, `b = 0`, `most = 64`.
- **Allowed:** 0, 64 and 96.
- **Refused:** 97. The limit is 64 + 32.
- **Couplet's verdict:** COUPLET at this same input, "both 0 and 1 pass; Rattle verified bodies returning 0 and 1".

Every byte matches here. The function's description says it may stop at 64 or a little after, but the contract allows
0 too. In our reading that's fine, for the same reason as `equal_bytes`.

## One reading of `bigger_fixed`

Gives back the larger of two numbers. It's one of Couplet's own examples.

```
ensures { specs.is_max x y result }
```

| Name | What it means |
|---|---|
| `x`, `y` | the two numbers |
| `is_max` | the result is at least `x`, at least `y`, and one of the two |

- **Input:** `x = 3`, `y = 7`.
- **Allowed:** 7, and no others.
- **Refused:** 3. It's less than 7.
- **Couplet's verdict:** ONE-LINER, "proved by omega".

## One reading of `count_ones_u8`

Counts the 1 bits in a byte. The contract is from Rattle's core library.

```
ensures { (result ≡ bit_specs.count_ones 8 x) × result ≤ 8 }
```

| Name | What it means |
|---|---|
| `x` | the byte |
| `count_ones 8 x` | the 8 binary digits of `x`, added up |

- **Input:** `x = 5`, which is 00000101 in binary.
- **Allowed:** 2, and no others.
- **Refused:** 3. There are only two 1 bits.
- **Couplet's verdict:** ONE-LINER, "proved by omega".

## Two readings of `brighter`

This contract misleads. It isn't from Rattle's library: [the function](../some_limit/src/lib.rt) was written for this
card. Its own description says:

> Makes a light one step brighter. At LIMIT it stays as it is.

In the code, LIMIT is a constant, 255.

```
ensures { specs.stays (Some level) result ⊎ (result ≡ level + 1) }
```

The part before `⊎` is for a light that stays as it is. [The spec](../some_limit/specs/Lib.antt) says when a light may
stay:

```
stays (Some LIMIT) after = after ≡ LIMIT
stays _ after = ⊥
```

That looks like "only at LIMIT". It isn't:

| Name | What it means |
|---|---|
| `level` | how bright the light is |
| `Some level` | the light is on, at this level |
| `A ⊎ B` | A or B |
| `LIMIT`, in the spec | a new name, not the constant. It matches any number. Here both LIMITs are `level` |
| `after` | how bright the light is one step later, here `result` |
| `_` | whatever the line above doesn't match: only a light that is off. Here the light is always on |
| `⊥` | never |

So here the first line only says `after ≡ level`: a light may stay as it is at any level.

- **Input:** `level = 3`.
- **The code returns:** 4.
- **The contract also allows:** 3, and nothing besides these two. So a light that never gets brighter would pass.
- **Refused:** 5. That is two steps.
- **Couplet's verdict:** COUPLET, "level=0 → both 1 and 0 pass; Rattle verified bodies returning 1 and 0". It picked
  level 0 by itself.

## How they were checked

[predictions.toml](predictions.toml) was committed first, on its own. The predictions for `brighter` came later and are
in [predictions_limit.toml](predictions_limit.toml). That file was committed on its own too, before AnTT was asked about
these results. Both files also say what we knew by then, so these weren't blind guesses. All 18 results came out as
predicted. We expected no other result for `equal_bytes`, `bigger_fixed`, `count_ones_u8` and `brighter`, and AnTT
accepted that too. For `bin_of` and `match_about` we expected more than these three. AnTT didn't accept "no others"
there, though that alone doesn't prove that there are more.

[check_readings.py](check_readings.py) states each contract the way Couplet does when it confirms two results: the
numbers fit their types, `requires` allows the input, and `ensures` holds for the result. For a refused result it
states that `ensures` can't hold. The proofs AnTT accepted are in [lemmas](lemmas). Where there is none for "no
others", the title says "at least".

The block sizes, the bytes and the reasons were worked out by hand, to help you follow.

For `brighter`, Rattle proved two more things, in scratch copies of the crate that aren't kept here: the code returns 4
at level 3, and a body that never changes the level passes the contract.

To run it, in a copy of this repo inside a built Rattle checkout:

```bash
python3 experiments/readings/check_readings.py
```

## Limits

- Six contracts, picked or written by hand, with one input each. Other inputs can have more readings, or fewer.
- A reading alone doesn't say whether a contract is the right one, and it says nothing about the function's code.
- [`bin_of`](../heap_bin/README.md) and [`count_ones_u8`](../std_bits/README.md) are checked through copies of the
  library's contract text, not in the library itself.
- Rattle has a check for names like the LIMIT in the spec of `brighter`, but it lets this one through. If the first line
  ends in `after ≡ 255`, Rattle refuses the spec. As written, the line uses the name again, and Rattle accepts it.
  Another version may refuse both.
- The contracts were read on 2026-12-22. If one changes, its readings can change too.
- Built only for `x86_64-linux`.
