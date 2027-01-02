# Answers by hand

Worked out from the contracts in `golden.json` before Couplet ran on any of them, and not changed since.
The file is accuracy/golden.json of [rattle-guard](https://github.com/ProofGap/rattle-guard) at commit 8d59a82, sha256
`8d90b6414ae2b39e80d4143d82566624c8e2761363976354006f67a1b6346023`.

ONE-LINER: every allowed input has one result that passes. COUPLET: some allowed input has two. WRITER'S BLOCK: some
allowed input has none, or no input is allowed.

Totals: of the 30 weak contracts, 29 COUPLET and 1 ONE-LINER (`narrow-requires`). Of the 30 strong ones, 30 ONE-LINER.
No WRITER'S BLOCK.

| Case | Weak | Why | Strong | Why |
|---|---|---|---|---|
| lower-bound-only | COUPLET | a=0, b=0: 0 and 1 are both large enough | ONE-LINER | equal to max a b, which fits a u8 |
| upper-bound-only | COUPLET | a=1, b=1: 0 and 1 are both small enough | ONE-LINER | equal to min a b, which fits a u8 |
| one-of-two | COUPLET | a=0, b=1: 0 and 1 | ONE-LINER | equal to min a b, which fits a u8 |
| range-forgets-input | COUPLET | value=0: 0 and 1 are both at most 100 | ONE-LINER | equal to min value 100 |
| clamp-range | COUPLET | low=0, high=1: 0 and 1 | ONE-LINER | equal to a number that is at most high |
| average-between | COUPLET | low=0, high=1: 0 and 1 | ONE-LINER | equal to half the sum, at most high, since the sum is a natural number and can't overflow |
| one-way-true | COUPLET | byte=48: true and false. Only true has to answer for something | ONE-LINER | the arrow goes both ways, so the byte decides true or false |
| one-way-access | COUPLET | user=0, owner=1: nothing is asked, so true and false | ONE-LINER | true exactly when they are equal |
| strict-or-not | COUPLET | first=0, second=0: true and false | ONE-LINER | true exactly when first < second |
| true-or-false | COUPLET | n=0: true and false | ONE-LINER | true exactly when n is even |
| always-true | COUPLET | flag=true: true and false | ONE-LINER | true exactly when flag is false |
| some-number | COUPLET | n=0: 0 and 1. Every result is some number | ONE-LINER | equal to 2 * n, at most 510, which fits a u16 |
| none-is-free | COUPLET | a=0, b=0: Some(0) and None | ONE-LINER | a sum up to 255 allows only Some of it, a bigger one only None |
| some-is-free | COUPLET | n=0: Some(0) and Some(1) | ONE-LINER | an even n allows only Some of its half, an odd one only None |
| constant-in-pattern | COUPLET | used=0: Some(0) and Some(1). LIMIT is a new variable there | ONE-LINER | equal to Some 100 |
| parameter-in-pattern | COUPLET | x=0: Some(0) and Some(1). x is a new variable there | ONE-LINER | equal to Some x |
| below-zero | COUPLET | paid=1, price=0: 0 and 1, since 0 - 1 is 0 | ONE-LINER | equal to paid - price, and price ≤ paid |
| free-money | COUPLET | balance=1, amount=0: Some(0) and Some(1) | ONE-LINER | amount ≤ balance allows only Some of the difference, otherwise only None |
| narrow-requires | ONE-LINER | n=0 is the only allowed input, and only 0 passes there. It is right, and speaks about one caller. The fault is in `requires`, and check doesn't ask about that | ONE-LINER | equal to 3 * n, at most 255, which fits a u8 |
| only-one-input | COUPLET | first=0: 0 and 1 | ONE-LINER | equal to the sum, which fits a u32 |
| round-up | COUPLET | lines=0: 0 and 1 | ONE-LINER | equal to (lines + 9) / 10, at most 26 |
| difference-bound | COUPLET | a=0, b=1: 0 and 1 | ONE-LINER | equal to max a b - min a b, at most 255 |
| clock | COUPLET | hour=0: 1 and 2 | ONE-LINER | equal to (hour + 11) % 12 + 1, from 1 to 12 |
| fallback | COUPLET | value=Some(0): nothing is asked, so 0 and 1 | ONE-LINER | Some gives its number, None gives fallback |
| does-nothing | COUPLET | count.old=1: the count may end as 0 or 1 | ONE-LINER | the count ends as 0 |
| not-the-other | COUPLET | owner.old=0: the owner may end as 0 or 1 | ONE-LINER | both new values are given |
| count-bound | COUPLET | one item: 0 and 1 | ONE-LINER | equal to the length, and a slice's length fits a usize |
| empty-one-way | COUPLET | one item: nothing is asked, so true and false | ONE-LINER | true exactly when the length is 0 |
| escape-beside | COUPLET | a=1, b=0: the escape holds, so 0 and 1 | ONE-LINER | equal to a + b, at most 510, which fits a u16 |
| clause-in-comment | COUPLET | n=0: 0 and 1. The line with n + 1 is a comment | ONE-LINER | equal to n + 1, at most 256, which fits a u16 |

## Compare, from the strong contract to the weak one

WEAKER means that a caller of the old version can break. All 30 should be WEAKER.

- In 29 of them, every one but `narrow-requires`, the weak contract allows the strong one's result and at least one
  more at the input in the table, so it promises less.
- In `narrow-requires` the promise is the same, but the new version asks for more: n=1 was allowed, and isn't now.
