# Thirty pairs from rattle-guard

Somebody else's test, so nobody here could pick the easy ones. [rattle-guard](https://github.com/ProofGap/rattle-guard)
published 30 pairs of contracts, its [golden set](https://github.com/ProofGap/rattle-guard/blob/8d59a82/docs/golden.md).
In each pair, the weak contract lets wrong code through and the strong one doesn't. They confirmed every pair with Rattle.

The answers were [worked out by hand](predictions.md) and committed before the first run. They haven't changed since.

| | COUPLET | ONE-LINER | DRAFT | Wrong |
|---|---|---|---|---|
| 30 weak contracts | 29 | 1 | 0 | 0 |
| 30 strong contracts | 0 | 30 | 0 | 0 |

Wrong means that the verdict isn't the answer by hand. There is no DRAFT and no wrong one to list.
`compare`, from the strong contract to the weak one, says WEAKER for all 30, as worked out by hand.

**The one weak contract that comes out ONE-LINER is `narrow-requires`, and that's the right answer.** It allows one
input, 0, and pins the result there. Its fault is that almost nobody may call it, and `check` doesn't ask about that.
`compare` does see it: n = 1 was allowed, and now it isn't.

On their own page, rattle-guard's `passes` finds more than one answer in 28 of the 30 weak contracts and in 0 of the
strong ones. That number is theirs. We didn't run it.

## What this doesn't show

- The functions are small, one contract each, and made to show one mistake. Real crates are messier.
- Before this run we knew that Couplet can read all 60 contracts. We hadn't run it on them.
- It's one run, with Couplet 0.9.0 in a Rattle checkout at `778fa04`. They confirmed their pairs at `3237c14`.

## Every case

By hand: the weak contract, then the strong one.

| Case | By hand | Couplet, weak | Couplet, strong | Compare, strong to weak |
|---|---|---|---|---|
| lower-bound-only | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at a = 3, b = 9 it may now return 10, and before it couldn't |
| upper-bound-only | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at a = 3, b = 9 it may now return 0, and before it couldn't |
| one-of-two | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at a = 3, b = 9 it may now return 9, and before it couldn't |
| range-forgets-input | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at value = 3 it may now return 4, and before it couldn't |
| clamp-range | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at value = 9, low = 3, high = 7 it may now return 3, and before it couldn't |
| average-between | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at low = 3, high = 9 it may now return 7, and before it couldn't |
| one-way-true | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at byte = 48 it may now return false, and before it couldn't |
| one-way-access | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at user = 3, owner = 9 it may now return true, and before it couldn't |
| strict-or-not | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at first = 3, second = 9 it may now return false, and before it couldn't |
| true-or-false | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at n = 3 it may now return true, and before it couldn't |
| always-true | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at flag = true it may now return true, and before it couldn't |
| some-number | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at n = 3 it may now return 7, and before it couldn't |
| none-is-free | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at a = 0, b = 0 it may now return None, and before it couldn't |
| some-is-free | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at n = 0 it may now return Some(1), and before it couldn't |
| constant-in-pattern | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at used = 3 it may now return Some(0), and before it couldn't |
| parameter-in-pattern | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at x = 3 it may now return Some(0), and before it couldn't |
| below-zero | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at paid = 9, price = 3 it may now return 0, and before it couldn't |
| free-money | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at balance = 3, amount = 9 it may now return Some(0), and before it couldn't |
| narrow-requires | ONE-LINER, ONE-LINER | ONE-LINER | ONE-LINER | WEAKER: asks for more: n = 1 was allowed, and now it isn't |
| only-one-input | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at first = 3, second = 9 it may now return 13, and before it couldn't |
| round-up | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at lines = 3 it may now return 2, and before it couldn't |
| difference-bound | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at a = 3, b = 9 it may now return 7, and before it couldn't |
| clock | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at hour = 3 it may now return 4, and before it couldn't |
| fallback | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at value = Some(3), fallback = 9 it may now return 4, and before it couldn't |
| does-nothing | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at count = 3 it may now leave 1 in count, and before it couldn't |
| not-the-other | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at level = 3, owner = 9, wanted = 5 it may now leave 5 in level and leave 10 in owner, and before it couldn't |
| count-bound | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at items = [3, 9] it may now return 0, and before it couldn't |
| empty-one-way | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at items = [3, 9] it may now return true, and before it couldn't |
| escape-beside | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at a = 3, b = 9 it may now return 13, and before it couldn't |
| clause-in-comment | COUPLET, ONE-LINER | COUPLET | ONE-LINER | WEAKER: promises less: at n = 3 it may now return 5, and before it couldn't |

## Run it again

From Couplet's folder in a Rattle checkout:

```
python3 experiments/golden30/make.py
./couplet check --json experiments/golden30/golden_weak experiments/golden30/golden_strong
./couplet compare experiments/golden30/golden_strong experiments/golden30/golden_weak
```

`golden.json` is their file, unchanged, under their [MIT license](LICENSE-rattle-guard). `make.py` is ours, and writes
the two crates from it, each with the right code from their file.
