---
name: couplet
description: Check that a Rattle contract pins down its result. Use after writing or changing any `ensures` in a .rt file: run `couplet check --json`, tighten a COUPLET, and never call a DRAFT tight.
license: Apache-2.0
---

# Checking Rattle contracts with Couplet

A proved contract can still say too little. If two different results both satisfy a function's `ensures`
for the same input, the proof tells you less than it seems. Couplet asks that question of every function,
and answers it with AnTT: a proof that the result is unique, or an input with two results that both pass.

Couplet can live in three places:

- In `rattle/playground/couplet`, it runs on a built Rattle checkout.
- In a clone anywhere else, it uses the Rattle Foundation's `cargo-rattle`, and a crate can be in any folder.
- If it's installed, it works like that clone. Type `couplet` where this page says `./couplet`, from any folder.

If Couplet says there's no compiler, tell the user about `couplet setup`. It downloads about 313 MB, so run it only if
they say yes. A mistake, like a wrong path, stops Couplet with one line that says what to type instead.

## The loop

1. Write or change the contract, then get `bazel build` or `cargo-rattle prove` to pass. Couplet checks proved
   contracts only. Before that, `./couplet skim CRATE` can take a quick look at the contracts alone. It only says
   what's likely, so never report that as a verdict.
2. From Couplet's folder, run `./couplet check --json CRATE...` for each crate you touched. A path can
   start at the current folder, at Couplet's folder or at `rattle/`, such as `playground/my_crate`. For an
   installed copy, it starts at the current folder.
3. Read each entry under `crates[].functions[]`. `verdict` is the plain key and `name` the verdict:

| `verdict` | `name` | Meaning | What you do |
|---|---|---|---|
| `tight` | ONE-LINER | AnTT proved at most one result per input. | Say it is tight. Quote `strategy`. |
| `loose` | COUPLET | Two results pass for one input. | Show them, then tighten (below). |
| `unknown` | DRAFT | Couplet couldn't decide. | Say DRAFT and quote `why`. Don't call it tight. |
| `impossible` | WRITER'S BLOCK | Some allowed input has no result, or no input is allowed. | Say so. Fix the contract, the `requires` or the ghost field. |
| `accepted` | FREE VERSE | The user accepted this contract as loose. | Leave it. |
| `changed` | REVISED | An accepted contract changed since. | Tell the user. It needs their review again. |

4. Rerun after every contract change, until each function you touched is ONE-LINER, or the user has decided. If `why`
   says that a crate ran out of time, run it again with `--minutes 30`.

To see what a contract allows before you change it, run `./couplet read CRATE FUNCTION --at x=3 y=9`. It lists
results that AnTT confirmed as allowed and as refused at that input.

If a proof fails and you can't see why, run `./couplet hunt CRATE FUNCTION`. A PLOT HOLE is an input that the contract
allows and that breaks the function. Fix the code, or show the user the `requires` that Hunt suggests. "Nothing found"
isn't a proof, so never report it as one.

If the crate has callers, compare it with the version they use before you finish:
`./couplet compare --since REF CRATE`. A WEAKER line means that one of them can break. Show it to the user.

## A COUPLET

`counterexample.inputs` is the input, and `counterexample.r` and `counterexample.s` are two different answers that
both satisfy the contract. `witness` says whether Rattle verified a body for each. If the entry has `changes`, an
answer is what the function returns together with what each of those `&mut` parameters holds after the call. Then the
returned values can be the same, and the `ensures` has to pin the rest too. If it has `made_inside`, only the crate's own
code can make that input, so say that as well. If it has `too_big`, no computer has room for that input. Then it may be
fine as it is, so ask the user. Show the user all of it, in words:

> `bigger(x: 0, y: 0)`: both 1 and 0 satisfy `x ≤ result × y ≤ result`, and Rattle verified a body
> returning each.

Then run `./couplet suggest CRATE FUNCTION`. If it prints a clause, AnTT and Rattle have proved that it leaves one answer and
that the code keeps it. It says what the code does, which may be wrong, so show it to the user and let them decide before you
add it. If you know a right answer from the user or the docs, pass it with `--example "x=3 y=9 result=9"`.

If there is no suggestion, tighten by hand: make the `ensures` say which result the body returns, so only it passes. Keep the body as it
is. Build, then run Couplet again. If the user says the looseness is on purpose, they record it themselves
with `./couplet accept FUNCTION --reason "..."`.

## Rules

- Call a contract tight only on a ONE-LINER from Couplet, never from reading it.
- A DRAFT is not tight. Say "Couplet couldn't decide", give `why`, and stop there.
- Never tighten by changing the body, or by adding to `requires`, unless asked.
- Never run `./couplet accept` yourself. Accepting a loose contract is the user's call.
- Report the verdict for every function in the run, not only the ones that changed.
