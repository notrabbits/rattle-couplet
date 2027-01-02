# Couplet

**Is your Rattle contract a one-liner, or a couplet?**

[Rattle](https://github.com/anthropics/rattle) proves that a function meets its `ensures` contract. But a
contract can be proved and still say very little. Couplet asks one question of every function:

> For the same input, can two different results both satisfy the contract?

If not, at most one result passes for each input, and AnTT, Rattle's proof assistant, has checked a proof of it.
If so, Couplet shows one input and the two results AnTT checked. It also tries to build a body
returning each answer.

## 30-second demo

A first try at "the bigger of two numbers", in `examples/bigger_weak`:

```
pub fn bigger(x: u8, y: u8) -> u8
    ensures { specs.is_max x y result }
{
    if x < y { y } else { x }
}
```

```
-- specs/Lib.antt: r is at least x and at least y.
is_max x y r = (x ≤ r) × (y ≤ r)
```

The body is right and Rattle proves it. But the contract would also accept 255 every time.
`examples/bigger_fixed` adds that r is one of the two:

```
is_max x y r = (x ≤ r) × (y ≤ r) × ((r ≡ x) ⊎ (r ≡ y))
```

```
$ ./couplet check examples/bigger_weak examples/bigger_fixed
...
couplet 0.9.0: 2 functions in 2 crates

  bigger_weak::bigger   COUPLET         x=0 y=0 → both 1 and 0 pass; Rattle verified bodies returning 1 and 0
  bigger_fixed::bigger  ONE-LINER       exact equality proved by omega

1 couplet, 1 one-liner (1 exact, 0 model)
```

## Read a contract

`check` says whether a contract pins one answer. `read` shows what it lets through, one input at a time:

```
$ ./couplet read examples/bigger_weak bigger --at x=3 y=9
Margin Notes on bigger_weak::bigger

    pub fn bigger(x: u8, y: u8) -> u8
        ensures { specs.is_max x y result }

  specs.is_max says
    -- The contract of `bigger`: r is at least x and at least y.
    abbrev pub is_max : ℕ → ℕ → ℕ → Type 0
    is_max x y r = (x ≤ r) × (y ≤ r)

  At x = 3, y = 9
    allowed    9, 10, 255
    refused    3, 4, 8

  COUPLET  x=0 y=0 → both 1 and 0 pass; Rattle verified bodies returning 1 and 0
  AnTT checked each result. They are examples, not a full list.
  They show what the contract says, not whether that is right.
```

AnTT checked every allowed and refused result on the card. They're examples, not the full list, and they show what
the contract says, not whether that is what you want. Without `--at`, Couplet picks a few inputs. With
`--result 255`, it asks about that result too, and always shows it.

## Get a tighter contract

A COUPLET tells you that a contract is loose. `suggest` writes the line that's missing:

```
$ ./couplet suggest examples/bigger_weak bigger
A tighter contract for bigger_weak::bigger

The contract now
    pub fn bigger(x: u8, y: u8) -> u8
        ensures { specs.is_max x y result }

Add this line to it
    ensures { (x < y → result ≡ y) × (y ≤ x → result ≡ x) }

Proved with that line
  At every allowed input, exactly one answer passes.
  At x=0 y=0, where two answers passed before, 0 still does.
  The function's own code keeps the contract.

This says what the code does. Check that it's what you want.
```

The idea comes from the contract, or from the body if that is one plain expression: numbers, comparisons and
`if`, with no loop and no call. Then it has to hold up. AnTT proves that exactly one answer is left at every allowed
input. Rattle proves the function's own code with the new line, in a copy. Unless the function is `#[total]`, that means
"if it returns": code that loops forever keeps any contract. If a proof fails, Couplet shows no suggestion and says what
it tried. It never changes your files.

Read the last line twice. If the code is wrong, the suggestion is wrong in the same way. An answer that you know helps:
`--example "x=3 y=9 result=9"` rules out every idea that doesn't fit it, and you can give more than one.

It works for results that are whole numbers, bools, or structs and tuples of those. It doesn't take functions with a
`&` or `&mut` yet, other than a `&str` or a shared slice like `&[u8]`. Often it has no idea at all, and then
[`strengthen`](#try-a-stronger-contract) tests a line that you write yourself.

## Compare two versions

A contract can change in a way that still proves, and drop a promise that callers lean on. `compare` takes the old
crate and the new one, and says which:

```
$ ./couplet compare examples/bigger_fixed examples/bigger_weak
Second Edition of bigger_weak, compared with examples/bigger_fixed

  bigger  WEAKER    promises less: at x = 3, y = 9 it may now return 10, and before it couldn't

1 weaker
```

`--since` takes the old version from git, so this compares your crate with the last release:

```
./couplet compare --since v0.1.0 path/to/crate
```

WEAKER means that a caller of the old version can break. The function asks for more than it did, or promises less,
and the line shows an input where AnTT confirmed it. STRONGER and SAFE mean that every old caller is still fine, and
AnTT has proved that for the contract. A mark like `#[total]` counts too, whether a function lost it or gained it.
Couplet reads marks in the source, so a line about one has no input. A renamed parameter is no change, and neither is
a contract put in other words, if AnTT can prove that both say the same. If a type changed, Couplet says so and stops
there for the functions that use it. To AnTT, one of the crate's own types is two types here, one for each version. So
once a file changed, a function with a list of them, like `Vec<Pane>`, is a DRAFT if it isn't WEAKER.

SAME means that AnTT proved it both ways, or that no file of the crate outside `proofs/` changed.

A function without a contract promises nothing that Couplet could compare, so it's only counted, unless one of its
marks changed. Where Couplet sees that its signature or a type there changed, it says RETYPED. That goes by the text,
so it can miss one, and a changed `impl`, `use` or macro that names the type counts too. The function is a DRAFT if a
file changed and the text can't settle it: with an `impl` type in its result, a macro in its signature, or `cfg` on
more than a module of the crate. If a type there has a rule of its own, like a ghost field, a changed spec makes it a
DRAFT too.

It compares the contracts and marks of public functions in library crates, and nothing else. It judges both versions
with the Rattle you have now, library included. It doesn't see a type or a field that became private, a `pub type`
that stands for another type now, a `derive` that is gone, a clause with another name, or whether a caller still
compiles. Once a file outside `proofs/` changed, a function with a `panics_only_if`, a `total_if` or a contract that
Couplet can't read is a DRAFT, or WEAKER for another reason. If `specs/Allows.antt` changed, that goes for all of them.
And if a file changed and the old version may use `module_path!`, every function with a contract is a DRAFT, because
the crate has another name in Couplet's copy.

It goes by the place where a function is written. One that moved to another module, or got another name, shows as
GONE and NEW. If its module became private, a plain function is GONE, and a method is a DRAFT, since its type may still
reach callers. If a `pub use` that can lead to a function is gone, leads elsewhere or stands in a private module now,
or if another name may hide what its `*` brings out or clash with it, that function is a DRAFT if it has a contract,
or WEAKER for another reason. With `--since`, or outside a Rattle checkout, `compare` stops if a crate that this one
needs changed too, since the contracts may rest on it. It doesn't replace `check` either: a new contract that nobody
can meet counts as stronger.

## Install

Two commands on 64-bit x86 Linux, with [uv](https://docs.astral.sh/uv/) installed. The first gets a compiler, the
second checks your crate:

```
uvx --from git+https://github.com/notrabbits/rattle-couplet couplet setup
uvx --from git+https://github.com/notrabbits/rattle-couplet couplet check path/to/your/crate
```

`setup` downloads the [Rattle Foundation](https://github.com/rattle-foundation/rattle)'s prebuilt compiler. It says
where from and where to, and asks first. The download is about 313 MB, and takes 3.3 GB once it's unpacked in
`~/.local/share/couplet`. Couplet checks the file's SHA-256 before it unpacks it, and changes no settings.

That compiler is an early preview of a modified Rattle, and nobody has audited it. So the report says which build
judged your contracts.

To type just `couplet`, install it with `uv tool install git+https://github.com/notrabbits/rattle-couplet`. Couplet
never changes your crate's source. It works on a copy in `~/.cache/couplet`.

There are three other ways: in a Rattle checkout, from a clone, and on GitHub. Couplet needs Python 3.11 or newer.

### In a Rattle checkout

This is Anthropic's Rattle, and the numbers in this README come from it. Building it takes hours the first time;
see [Rattle's README](https://github.com/anthropics/rattle/blob/main/rattle/README.md#building-from-source). You
also need `bazel` on the PATH (bazelisk works if it runs as `bazel`).

From the top of your Rattle checkout (the folder that holds `rattle/` and `antt/`), one command installs
Couplet and runs the demo:

```
git clone https://github.com/notrabbits/rattle-couplet rattle/playground/couplet && rattle/playground/couplet/couplet check examples/bigger_weak examples/bigger_fixed
```

On a built checkout it takes about 12 seconds and ends with a COUPLET and a ONE-LINER. Couplet doesn't
change Rattle or your crates. It checks a copy of each crate in `work/`.

### From a clone

`setup` works from a clone too, and here the copies stay in the clone's own `work/`:

```
git clone https://github.com/notrabbits/rattle-couplet
rattle-couplet/couplet setup
rattle-couplet/couplet check path/to/your/crate
```

If you already have the Foundation's `cargo-rattle` on your PATH, Couplet takes that one, and you can skip `setup`. To
pick another, put its path in `COUPLET_CARGO_RATTLE`.

Couplet reads what the crate needs from its `Rattle.json` or its `BUILD.bazel`. A crate with neither gets `std`.

### On GitHub

This runs Couplet on every push and writes a table to the job's summary page. It downloads the Foundation's
compiler, 313 MB, and keeps it for later runs once a run has passed. Save it as `.github/workflows/couplet.yml`:

```yaml
name: Couplet
on: push
permissions:
  contents: read
jobs:
  couplet:
    runs-on: ubuntu-latest   # the compiler only runs on 64-bit x86 Linux
    steps:
      - uses: actions/checkout@v7
      - uses: notrabbits/rattle-couplet@main
        with:
          crates: path/to/crate path/to/another
```

The step fails on a COUPLET, a REVISED or a WRITER'S BLOCK. A DRAFT passes, even when every function is DRAFT
because the crate doesn't build. With `fail-on: unsettled` the step also fails on a DRAFT or a public function
Couplet didn't read, so use that if no public function may stay unsettled. With `fail-on: never` it fails on none of
them. If Couplet can't even start on a crate, say because its folder isn't there, the step always fails.

## Usage

```
./couplet skim <crate folder>...        # a quick look: likely answers, no verdicts
./couplet hunt <crate folder> [<function>]    # run the code on small inputs, and look for one that breaks it
./couplet check <crate folder>...       # from here, from Couplet's folder, from rattle/, or absolute
./couplet check --plain ...             # plain verdict names: tight, loose, unknown...
./couplet check --private ...           # include private functions and methods
./couplet check --json ...              # machine-readable output
./couplet check --no-fail ...           # report verdicts without failing on them
./couplet check --no-witness ...        # omit witness details, still verify both bodies
./couplet check --minutes 30 ...        # time for the questions about each crate, 10 if you don't say
./couplet read <crate> <function> --at x=3 y=9 --result 255
./couplet compare <old crate> <new crate>     # or: --since <tag, branch or commit> <crate>
./couplet suggest <crate> <function> --example "x=3 y=9 result=9"     # the example is optional
./couplet strengthen <crate> <function> --ensures '<extra condition>'
./couplet accept <function> --reason "loose on purpose: any bound will do"
./couplet accept <function> --reason "..." --keep 'min result most'
```

`--minutes` is the time for Couplet's questions to AnTT. When it's up, the functions that are done keep their verdicts
and the others become DRAFT. The last builds may run past it, so a crate can take up to twice as long: they confirm
those verdicts, and the kept part of each contract you accepted with `--keep`. The two bodies for each COUPLET are
built after that.
`--no-witness` omits the `witness` field and its detail in the report. Both bodies still have to pass.
The counterexample, progress on stderr and local evidence remain. With Preview 4, each witness gets a
fresh copy at the same path so the compiler can reuse unchanged dependencies. Set
`CARGO_RATTLE_PROVE_CACHE=0` to disable the compiler cache.

`check` exits 1 for COUPLET or REVISED, 2 for DRAFT, WRITER'S BLOCK, a public function it didn't read, a skipped
crate or an error, and 0 otherwise. The highest code wins. See [JSON and exit codes](docs/json.md)
for a [working CI example](examples/ci.sh), and read
[As a gate](docs/json.md#as-a-gate-for-other-peoples-crates) before you check crates you didn't write.

`accept` records the contract in `couplet.ledger.json`, in Couplet's folder. For a crate outside a Rattle checkout,
that file is at the top of its Git repository or Bazel module, or in the crate's folder if it has neither.
`COUPLET_LEDGER` can name another file. The function shows as FREE VERSE until its contract changes, then as REVISED
if it still comes out COUPLET. If it is now ONE-LINER, DRAFT or WRITER'S BLOCK, it shows that. Write
`crate/path:inner::name` when a name is in more than one crate.

The hash covers the full contract, the types in the signature, and every file in the crate that can change what the
contract means: `src/`, `specs/`, `lemmas/`, `proofs/Impls`, and in a Rattle checkout also its `BUILD.bazel` and any
AnTT library inside the crate. So an edit to any of those shows REVISED, even one inside a function body, and the
line says whether the contract's own text changed. A `Rattle.json` never counts. The fields of a type in the signature
count, wherever it comes from. For a type from another crate with a model or a private field, only its name counts.
The hash covers no other definitions in other crates, AnTT libraries outside the crate, Rattle's own libraries or Rattle
itself. Entries saved by a Couplet older than 0.7.0 show as REVISED until you accept them again.

A mistake, like a wrong path or a folder that isn't a crate, stops Couplet with one line that says what to
type instead. Colors turn off when the output isn't a terminal or when `NO_COLOR` is set. A
`couplet.toml` in the current folder or beside the script can set them:

```toml
plain = false            # true: plain verdict names
[colors]                 # by poetic or plain name, as "#rrggbb"
COUPLET = "#e0a030"
```

### Keep one part fixed

Pass `--keep` to `accept` with one line of AnTT using the parameters and `result` to name the part of
the answer that must stay fixed:

```
./couplet accept match_about --reason "past most, any valid match works" --keep 'min result most'
```

This `match_about` is zlib's with the promise [PR 1060](experiments/pr1060/README.md) adds. Without that promise
Couplet refuses, because the part isn't fixed: at `most = 64`, both 0 and 64 pass.

Couplet checks the crate again and accepts only if AnTT proves that any two allowed answers give the
same value for that part, and confirms one allowed input and two in-range results where the part
differs. Constants and expressions like `0` or `result - result` are refused. Common names (`min`, `+`,
`-`, `*`, and with a list `length`, `take`, `drop`) and `s.now` work without imports. The result itself has to be a
number, a bool, a byte slice, a struct or a tuple. With any other result, like a `Vec`, Couplet refuses `--keep`.

The ledger stores the expression under `"keep"`, and every `check` proves it again while the contract
hash matches. If that proof fails, times out, or the text in the ledger is refused, the function stays
COUPLET instead of FREE VERSE.

`--keep` proves only that the named part is the same for any two answers the contract allows. It does
not prove that value is the right one, and Couplet may fail to prove a part that really is fixed.

## Skim first

With every round of questions, `check` has Rattle prove your whole crate again. `skim` asks the same first questions
from an empty crate next to yours, and that one only needs your contracts:

```
$ ./couplet skim examples/bigger_weak
Skimmed bigger_weak in 3 s
  bigger  likely loose       x=0 y=0 → both 1 and 0 pass

Likely isn't a verdict. To settle it: couplet check examples/bigger_weak
```

So it also works before Rattle accepts your functions. Only the proofs in `specs/`, `lemmas/` and `proofs/Impls` have
to hold already, because a contract can rest on them. AnTT checks each pair of results, and each proof that at most
one passes. What's left out is why it's only likely: Rattle verifies no body that returns the two results, nobody looks
for a result at every input, and no final build checks it all once more. So a "likely tight" contract may still be one
that nothing meets at some input.

`skim` reads the same types as `check`, but only public functions. From next door it can't see what a ghost field
claims. So for a function that has one in its types, it says "likely tight" or that it can't tell. It gives a crate
three minutes. On a laptop with an Intel Core Ultra 7 258V, `skim` takes 19 s for the 24 functions of Rattle's
`examples/zlib/common`, and `check` takes 171 s. `skim` exits 0 whatever it finds, or 2 if it can't read a crate, so
it's no gate. With `--prove` it goes on with a full `check` of each crate that has a contract that's likely loose or
impossible, and exits like that check does.

## Hunt for plot holes

`check` asks about the contract. `hunt` runs the code. It sends small inputs through each public function that it can
read, and shows the simplest one it finds that the contract allows and that still breaks the function:

```
$ ./couplet hunt cases/plot_holes
Hunted through plot_holes in 39 s: 5001 inputs for 16 functions
  add                PLOT HOLE      a=255 b=1: attempt to add with overflow (src/lib.rt:13)
                                    requires { a + b < 256 } rules that out
  bare               PLOT HOLE      x=255: attempt to add with overflow (src/lib.rt:115)
                                    requires { x < 128 } rules that out
  bigger             PLOT HOLE      a=1 b=1: it returns 0, and ensures refuses that. 1 would pass
...
  add_small          nothing found  in 317 inputs
...
Finding nothing isn't a proof.
```

A plot hole is one of two things: a step that Rattle wants a proof for and that fails, like a sum that doesn't fit its
type, or an answer that `ensures` refuses. Rattle would refuse that function too. Hunt shows you why, and you don't have
to prove the function first. Only the proofs in `specs/`, `lemmas/` and `proofs/Impls` have to hold already, as for
`skim`. The code runs in the interpreter that comes with Rattle's compiler, so it can't reach your files or the network.
AnTT says which inputs `requires` allows and which answers `ensures` accepts.

The `requires` below a plot hole fits the inputs that Hunt tried: the ones that work stay allowed, and the ones that
break the function don't. Two kinds can end up on either side: an input whose answer AnTT couldn't judge (the report
says how many), and one where the function panics or never ends and Rattle allows that. If two ideas fit, Hunt looks
for an input that tells them apart and runs it. It doesn't always find one, so a clause can be stricter than it has to
be. It's only a suggestion, and maybe the code should change instead. If nothing simple fits, there is none.

Finding nothing isn't a proof. Hunt tries hundreds of inputs for most functions and only a few for some, and the report
says how many. They are small ones, the largest ones, some near the numbers in the code and the contract, and some by
chance, with lists of up to about 100 items. If only a few of them get past the first checks in the code, it tries more
like those. It reads the same types as `check` and runs as on a 64-bit computer. Each function gets half a minute, and
up to a minute more once an input breaks it. AnTT gets three minutes for all its answers about the crate.
Hunt doesn't see a wrong loop invariant or a wrong claim in `prove!`, a panic that a `panics_only_if` doesn't allow
(unless that's `{ ⊥ }`), or a call that breaks another function's `requires` and works anyway. In `unsafe` code it
misses most reads of freed memory, and most reads past the end of a list through a raw pointer. Rattle allows a panic
and a function that never ends. So those only get a note, or, for a panic in a function that is `#[never_panics]` or
`#[total]`, a PLOT HOLE. A `#[total]` function also has to end, but Hunt can't tell one that never does from a slow one,
so that only gets a note, too.

`hunt` exits 1 for a PLOT HOLE, 2 if it can't read the crate or run any of its functions, and 0 otherwise.

## What it checks

- **Results and parameters:** integers, signed and unsigned, `bool`, `char`, `&str`, `String`, `Option`, `Result`,
  tuples, arrays of up to 128 items, `Vec`, slices, and your own structs and enums made of those. A type can come from
  another file of the crate, or from a crate that this one needs. A generic one is DRAFT. So are a float, any other
  type of Rattle's own library, and a type with more than 512 numbers in it. If two crates that this one needs have a
  type with the same name, Couplet reads neither. If this crate has one with that name too, Couplet reads only that one.
- **Names for them:** `&[u8; KEY_LEN]` is as good as `&[u8; 32]`, and so is `&Key`, if `Key` is a `type`. Both can stand
  in another module or in a crate that this one needs. The length has to come to a number by plain arithmetic: a
  `const fn` in it, or a `const` inside an `impl`, is DRAFT.
- **Types that keep something to themselves:** a contract can't see the fields of a type with a model, only what the
  model shows. So for a `Clock` whose model is the hour, two clocks with the same hour are the same answer, and the
  report says that. Couplet can prove something about every clock, but it can't make one. So if a function returns a
  clock, a loose contract is most often a DRAFT, because there is no second clock to show. A tight one needs `#[total]`:
  then Rattle's own proof says that there is an answer at all. Couplet can't make a value of a type from another crate
  with a private field either. It reads what's in there, and AnTT has to confirm that. If AnTT doesn't, or if there may
  be something in it that no contract sees, like a `Cell` or a clock, a function that returns one is never a ONE-LINER.
- **Two types with one name:** `Lamp` in a signature can be another `Lamp` than the one Couplet read, say because a
  macro made it. So Rattle checks each type that Couplet reads, and AnTT confirms which one it is if it's from another
  crate. If they disagree, the functions with that type are DRAFT. Rattle can also give two `impl` blocks one name and
  a number, like those of `_Lamp` and `Lamp`. So for each method, AnTT confirms which block it stands in.
- **Ghost fields** are claims about the other fields of a type, and no part of the value. Couplet counts on them, as if
  `requires` said the same. If no value meets the claims, nobody can call the function, and that's WRITER'S BLOCK. It
  doesn't see the claims in a type with a model, or in one from another crate with a private field. There it takes it
  for granted that the type has a value.
- **Text** is a list of bytes to AnTT. The texts `check` tries are plain ASCII, so a contract that only a text like
  `"é"` meets is a DRAFT.
- **Slices** can be parameters or results, and hold any of these types, like `&[u8]`, `&[Move]` or `&[&[u8]]`.
  Couplet compares the items in order. For bytes, it uses length bounds in `requires` to try uniform and mixed bytes up
  to 96 bytes long. If a contract has a limit, like a message of at most 2^20 bytes, it also tries a list right at that
  limit and one that's an item too long. Nobody wants to read that one, so it shows as `[0; 1048577]`. In a crate that
  is only for x86-64, a limit can be so high that no computer has room for a longer list, like SHA-256's 2^61 bytes. A
  contract that says nothing beyond it is still a COUPLET, and the report says that the input can't be there. A
  uniqueness proof covers every length.
- **References:** `&T` and `&mut T` parameters, and results that are `&T`. After a call, a `&mut` parameter holds a
  new value, and callers rely on that as much as on the result. So the two together are the answer: a contract that
  leaves the new value open is a COUPLET, even if it pins the result. A function that returns a `&mut` is DRAFT.
  `strengthen` and `--keep` can't take a function with a reference yet, other than a `&str` or a shared slice like
  `&[u8]`.
- **Where:** public functions at the top level of each module file, `const fn` too, and the ones in a type's own `impl`
  blocks, with `self`, `&self`, `&mut self` or none of them. Use `--private` to include helpers inside the crate.
- **Generics:** functions generic over a level (`<level l>`). Functions generic over a type or a number are DRAFT.
  Couplet lists methods in simple blocks like `impl<T: Copy> Wrapper<T>` as DRAFT. It can't yet pass the type
  and its trait members to the proof. More complex headers can still count as unread.
- **Existence:** for every input `requires` allows, at least one result should meet `ensures`. Rattle doesn't promise
  that. It accepts any contract for a body that never returns, and even as `#[total]` for one that always runs out of
  memory. So Couplet asks AnTT to prove it for every allowed input at once. If `ensures` gives the answer as a
  formula, like a hash function's does, that formula is the result. A clause that doesn't mention the result is also
  checked by itself, so one that can't hold still shows up. When AnTT refuses, Couplet tries the input it names, the
  numbers written in the contract, and a small set: 0, 1 and the largest value of each number, −1 and the smallest
  value of a signed one, both bools, up to 64 cases of an enum, and short lists and texts. If there are at most 64
  possible inputs, it tries them all. Where none of its own guesses for the result fits, it has AnTT name one, a field
  at a time. If AnTT proves that nothing passes at one of them, that is WRITER'S BLOCK. If it can't tell, that is
  DRAFT, and Couplet names the input. If AnTT has no proof for every input and names one that Couplet can't try, such
  as a slice of 200 bytes, that is DRAFT too. If it names no such input, it's enough that the function is `#[total]`.
  Then Rattle has proved that it gives a result every time, or runs out of room, and the table says so. `#![total]` at
  the top of the crate counts as well, except for a function with a `#[partial]` or a clause like `panics_only_if`.
  For a type that keeps something to itself, AnTT often can't tell at the inputs that Couplet tries. If the contract
  speaks of such a value, `#[total]` is enough at those too, unless the answer may hold a list and a number in the
  input is over a million: that list may be too long for any computer. Couplet can't see the numbers inside such a
  value, though. Code can run out of memory on purpose, right where no result fits. So Rattle's proof doesn't count if
  the crate, or one it needs besides Rattle's own library, has the word `out_of_memory`, `handle_alloc_error` or
  `heap_overflow` in its code, or may use `sum` from `std::alloc`, which gives up when the sum is too big. Nor does it
  with foreign functions, because Rattle takes those at their word, or if a build file leaves something unproved. A
  body that asks for more memory than there is, or fills a list up to its very last place, does the same without any
  of these, and Couplet doesn't notice that. Without Rattle's proof, the types decide. With only `u8` to `u64`,
  `usize`, bools, `&[u8]` and structs of the crate's own whose named fields are those numbers and bools, and no other
  reference, it is still a ONE-LINER if every input tried has a result, and its line in the table says that the other
  inputs weren't checked. With anything else, like `i32` or `struct Wrap(pub u64)`, a few inputs say too little, so it's
  DRAFT. All this matters most when a contract is written before its code: `cases/impossible` builds and still fails it.
- **Long lists:** a function that makes a list longer has no result at the longest `Vec` Rust allows, which no
  computer holds. So then AnTT proves the same for lists of up to a million items, and the table says so. It also
  proves that only the length of the result can stop a longer one, unless Rattle's proof of `#[total]` counts. Items
  like `[u8; 0]` or `()` take no room, and a computer does hold the longest list of those. So there Rattle's proof
  doesn't count, and without one by AnTT it's a DRAFT. The same goes for a type that keeps something to itself, if
  there may be such a list in it.
- **`usize`** may have 32 bits, so Couplet tries 4294967295 for it. A crate with `#![targets("x86_64-linux")]`
  always has 64, so there it tries 18446744073709551615 too.
- **An allowed input:** if `requires` rules out every input, any promise is tight. So a ONE-LINER with a
  `requires`, or with a ghost field in what comes in, also needs one input AnTT confirms is allowed. If Couplet finds
  none, it says DRAFT. It looks near the numbers in `requires`, and checks existence at those inputs too. AnTT doesn't
  look inside a spec that calls itself until a proof names it, so where AnTT asks for that, Couplet names the spec and
  tries again.

## Verdicts

| Verdict | Plain name | Meaning |
|---|---|---|
| WRITER'S BLOCK | impossible | Some allowed input has no result that meets the contract, or no input is allowed at all. |
| COUPLET | loose | Two different results pass for one input. Rattle verifies both witness bodies. |
| REVISED | changed | You accepted this one as loose, and its contract has changed since. |
| DRAFT | unknown | Couplet couldn't decide, and says why. Not a pass. |
| FREE VERSE | accepted | Loose on purpose: you accepted it, with a reason. |
| ONE-LINER | tight | At most one result passes for each input. AnTT checked the proof. |

Each ONE-LINER says **exact equality** or **model equality**. Exact covers the result and the
values left in mutable arguments, as the contract sees them. A `Vec` counts by its items and a `String`
by its text, not by how much room they hold. With a model, two values can look the same to the contract
and still differ inside. The JSON field `equality` is `exact` or `model`.

The report is sorted worst first, in that order.

## What it found

In the [milestone 6 run](reports/MILESTONE6.md), Couplet could read 26 of 339 public
functions in Rattle's tests and examples. Checked again on 2026-12-23, 20 of those are ONE-LINER,
including 9 in zlib. Two are loose and four are DRAFT.
`tests/programs/by_hand/clauses::small` promises only `result < 5` to demo ghost parameters.
The other loose contract was zlib's [`equal_bytes`](https://github.com/anthropics/rattle/issues/1505).
At `a = 0`, `b = 256`, both 0 and 1 pass.

**Loose, and probably fine: the zlib match helpers.** The compressor needs a valid match.
Choosing a shorter one can change the compressed size. Decompression still gives you the same bytes.
A Rattle author explains this for `equal_bytes` in a reply on X.

The [zlib ledger](examples/zlib.ledger.json) accepts `equal_bytes` as FREE VERSE.
In our reading, the same reasoning applies to `match8`, `match16`, `match32`, `match_about`,
`extend_match` and `header::same_run`.

```bash
COUPLET_LEDGER=examples/zlib.ledger.json ./couplet check --private --no-fail examples/zlib/bytes examples/zlib/blocks
```

All seven show as FREE VERSE. A changed contract that still allows two answers shows as REVISED.

With byte slices, Couplet finds five more COUPLETs in zlib's `bytes` crate. Give `match8` eight
zeroes and compare position 0 with itself. Both 0 and 1 pass. `match16`, `match32`, `match_about`
and `extend_match` also allow both answers on sample inputs.

Give `match_about` 96 zeroes, both offsets 0 and `most = 64`. For that input, the doc line
says it may stop at 64 or a little later. The contract also accepts 0 and 1.

`./couplet check --private examples/zlib/blocks` reaches `header::same_run` too.
Ask for one zero at the start of `[0]`. Both 0 and 1 pass.

[Open Rattle PR 1060](experiments/pr1060/README.md) adds one promise to each match helper. With it, `equal_bytes`,
`extend_match` and `header::same_run` are ONE-LINER. `match_about` stays a COUPLET. `match8`, `match16` and `match32`
are DRAFT: at most one result passes, but the prover stopped at its own limit, so Couplet can't tell whether every
input has one. It doesn't mean the contracts are wrong. All but `equal_bytes`, `match8` and `match_about` need the
saved proof attempts (`COUPLET_ATTEMPTS`).

See [the adder run](reports/DOGFOOD.md) for a full adder and a 4-bit adder.

## Try a stronger contract

What if a caller needed the [longest match](https://github.com/anthropics/rattle/issues/1505#issuecomment-7908240148)?
Try adding one condition. Every matching prefix within the limit must be at most as long as the answer.

```bash
./couplet strengthen examples/zlib/bytes match8 \
  --ensures '(n : ℕ) → n ≤ 8 → take n (drop a s.now) ≡ take n (drop b s.now) → n ≤ result'
./couplet strengthen examples/zlib/bytes extend_match \
  --ensures '(n : ℕ) → n ≤ most → take n (drop a s.now) ≡ take n (drop b s.now) → n ≤ result'
```

For `match8`, the original contract allows 0 and 1 on eight zeroes at equal offsets.
With the extra clause, 8 passes there. AnTT proves that at most one answer passes
for any allowed input. Use 16 or 32 for the other two widths.

`strengthen` checks the extra condition alongside the original contract. It tells you
separately whether the old pair is gone and whether uniqueness holds. A clause can
rule out both answers by ruling out every answer. Couplet also looks for a result
that still passes at the old input.

Give `--ensures` one line of AnTT using the parameter names and `result`. It supports
basic arithmetic, comparisons and list operations such as `take`, `drop` and `length`.
Use `--private` for a private helper. The crate stays untouched. Proving the body
meets the new contract and checking existence on other inputs are separate work.

## Contracts an AI wrote

Six runs, 20 small functions each, contracts written by an AI in a fresh session that used no tools
and had no word of Couplet ([experiments/ai_contracts](experiments/ai_contracts/README.md)).
Runs 5 and 6 took three answers per function, 60 in all:

| Run | Writer | The writer saw | ONE-LINER | COUPLET | Didn't build | Other DRAFT | Unusable | Repairs |
|---|---|---|---|---|---|---|---|---|
| 1 | Claude Sonnet 5.5 | each signature and body | 20 | 0 | 0 | 0 | 0 | 1 |
| 2 | Claude Sonnet 5.5 | each signature and a one-line description | 20 | 0 | 0 | 0 | 0 | 0 |
| 3 | Claude Sonnet 5.5 | each signature and a description of properties: 10 pinned to one answer, 10 open | 10 | 10 | 0 | 0 | 0 | 0 |
| 4 | Claude Sonnet 5.5 | the same, with two or more conditions in each description: 10 pinned, 10 open | 10 | 10 | 0 | 0 | 0 | 0 |
| [5](experiments/ai_contracts/run5/README.md) | Codex (gpt-6.3-astra) | the same kind of description, on slices and structs: 10 pinned, 10 open | 30 | 27 | 3 | 0 | 0 | 0 |
| [6](experiments/ai_contracts/run6/README.md) | Claude Sonnet 5.5 | the same 20 prompts as run 5 | 24 | 27 | 0 | 4 | 5 | 0 |

In runs 1 and 2 the writer pinned the result with `≡` to a formula taken from the body or the description.
A contract like that is tight by design, and the example in Rattle's guide is in the same style:
`result ≡ specs.larger x y`. Run 3 described properties instead. All 10 pinned contracts came out tight,
and all 10 open ones came out loose, which is what those descriptions allow. One word apart:
"the largest even number that is at most `x`" is a ONE-LINER, "any even number that is at most `x`" is
a COUPLET at x=2, where 2 and 0 both pass. Run 4 asked for two or more things at once and came out the
same: all 10 pinned tight, all 10 open loose.

Runs 5 and 6 used two different models on the same 20 functions. In both, every answer Couplet settled matched
its label: pinned ones came out ONE-LINER, open ones COUPLET. They part ways elsewhere.
In run 5, the three `some_byte` contracts don't build. In run 6, five answers hold more than one contract, so
there is nothing to check. Two `some_byte` answers have no `ensures`, and two `divide` answers stay DRAFT.
Four answers miss their description, and two of those still come out COUPLET: a contract can allow two
answers and still allow the wrong ones. Two models, small functions: this says nothing about larger code.

## With Claude Code

[skills/couplet/SKILL.md](skills/couplet/SKILL.md) tells Claude to run `couplet check --json` after it writes
or changes any `ensures`, to show the two answers and tighten the contract on a COUPLET, and never to call a
DRAFT tight. To add it for all your projects:

```
mkdir -p ~/.claude/skills && cp -r rattle/playground/couplet/skills/couplet ~/.claude/skills/
```

Or copy it into `.claude/skills/` of your Rattle checkout for that checkout only. Tested on
`examples/bigger_weak`: an agent following it got COUPLET, tightened the spec and got ONE-LINER.

## What it can't do yet

On Rattle's tests and examples, `python3 scan.py` reads 138 of 421 public functions.
The scan counts signatures. Run `couplet check` for verdicts.

| First blocker | Functions |
|---|---|
| In a generic `impl` | 69 |
| No plain `ensures` | 63 |
| Unsupported parameter | 57 |
| Unsupported result | 49 |
| Generic over a type | 28 |
| `async`, `unsafe` or `asm` function | 13 |
| Returns nothing and changes nothing | 2 |
| A `spec`, memory or IO clause beside `ensures` | 2 |

- zlib's `tables::distance_symbol` is DRAFT: its contract uses a table lookup that no strategy or attempt
  has unfolded yet.
- A crate with more than about 50 checkable functions may come out DRAFT, because AnTT prints at most 100
  errors per build.
- ONE-LINER says that at most one result passes, not that the function returns one. Rattle also accepts a body
  that panics, unless the function is marked `#[never_panics]` or `#[total]`, and one that never ends, unless
  it's marked `#[total]`. And no contract says what a function puts into a `Cell` that it gets with `&`, so Couplet
  doesn't see that. A contract can also speak of the run itself, like the words that the program was started with. Then
  ONE-LINER means one answer in each run.
- When AnTT has no proof for every input, Couplet tries more inputs, up to about 65, or 145 if a parameter is a
  list. So if a contract has many numbers in it, the largest may never be tried. Its ONE-LINER then says that other
  inputs weren't checked. The same can happen when an answer doesn't fit its type. With a `u8` as the sum of a
  `&[u8]`, nothing passes for the bytes 255 and 1, and Couplet can miss that.
- One answer isn't the right answer. Couplet checks how many results a contract allows, not whether they're
  the right ones. A ONE-LINER can pin the wrong result, and a COUPLET can allow wrong ones: in run 6,
  `some_byte` promises only `result < 256`.
- `divide` is DRAFT when its contract says `x ≡ quot * d + rem` and `rem < d`. That pins one answer, but
  `omega` can't reason about `quot * d`, a product of two unknowns, and `grind` finds no proof either.
- `strengthen` and `--keep` don't take a function with a `&` or `&mut` in its signature yet, other than a `&str` or a
  shared slice like `&[u8]`.
- `--keep` can't keep a signed number yet, and a saved counterexample can't hold one.
- A loose function is a DRAFT if Couplet can't write the two bodies for it. That happens when the function takes over a
  `Vec` whose items can't be dropped, because Rattle wants each of them used up. It also happens when the function has
  to return a reference to something new with a `Vec` or a `String` in it, or one of those types that keep something to
  themselves. And if you prove it by hand, it can't have a level or a parameter called `_`.
- A tight function with a tuple of one, like `(u8,)`, is a DRAFT.
- If a crate, or a non-library dependency, may use `file!`, `include_str!` or `include_bytes!`, every function is
  DRAFT, because Couplet's copy would get another answer. A variable called `file` is fine, unless a `/` or the
  word `as` comes right after it: that could stand for the macro. And if one of those crates has a
  `macro_rules!`, the word `file` anywhere but in a plain comment on its own line is enough, since a macro could
  put the `!` behind it.
- Couplet can't follow `#[path]`. In your crate it says so and exits 2, also with `--no-fail`. In a
  non-library dependency it means DRAFT. The same goes for a `src/` folder with another kind of file in it, even a
  license, when the source has the word `path`: a macro could load that file.
- Every verdict except DRAFT rests on a lemma AnTT checked. You also trust that Couplet states each lemma
  correctly. The lemma files stay in `work/<crate>/couplet-*.antt` for review.

## How it decides

It reads each contract from what Rattle generates, not from your source text. Then it tries to prove
uniqueness by `omega`, by splitting each `⊎` with `omega` in each case, by `grind`, and by reading a "has
every property of" contract as an equation. For conditional contracts with enum outcomes it also tries
`grind_qf` on the same equality, including any changed arguments. Counterexamples come from
their failed attempts or sample inputs, and each is confirmed by its own lemma before it counts. If those find
nothing, Couplet has AnTT name an answer that passes, a field at a time, and looks for a second one right beside it. It
does that at a few inputs, and then at the numbers that the contract names and right behind them, since that's where a
condition ends. That takes a while in a large crate, so it stops when the time is needed for the rest. A final
build with only the winning proofs must pass, or every verdict in that crate becomes DRAFT. It also checks
existence, as above.

For a COUPLET, Rattle then verifies two bodies, one for each answer. Each is your function with one more line, in a
copy: at that one input it gives that answer, and at any other it goes on as before. If you prove the function by hand,
one more line can change the names that your proofs use. Then, or if Rattle refuses that line, the body goes into a
second function beside yours, with the same contract.

## Proof attempts for DRAFT

When every strategy fails, Couplet tries the proof attempts in `attempts/<crate>/<contract name>.toml`,
at most 3 per function. An attempt is either a proof body for Couplet's own uniqueness statement, or a
counterexample that Couplet's own confirm lemma checks, so an attempt can't change what is proved. Keep the
body to one line. Imports are plain `from .. use ..` lines. Both kinds can name specs for AnTT to look
inside, in `unfolding`. It takes only names, made of letters, digits, `_`, `-` and dots, with a space between two.
Couplet refuses holes, block comments and words like `unproved` or `axiom` in any case before building. Every
attempt and AnTT's answer goes to `work/attempts.log`. An accepted attempt counts only if the final build
passes. The attempts so far are in `attempts/`; no model API is called.

```toml
[[attempt]]
kind = "counterexample"          # or leave kind out and give: body = "grind (hr, hs)"
inputs = { a = 0, b = 256 }
r = 1
s = 0
unfolding = "Rattle.my_crate.specs.size_of"   # only if AnTT has to look inside a spec
```

## Related work

- [`cargo rattle strength`](https://github.com/rattle-foundation/rattle/tree/main/stack/cargo-rattle#how-much-a-contract-says),
  from the Rattle Foundation, asks the same question. It proves that a contract allows one result, or shows two
  that the compiler checked.
- [rattle-guard](https://github.com/ProofGap/rattle-guard) looks for weak contracts in many ways. For numbers and
  bools, its `prove` command also asks AnTT if only one answer passes.
- [rattle-mutate](https://github.com/MacHatter1/rattle-mutate) changes a function body in a temporary copy,
  keeps the contract, and records which edits still get past the verifier.
- [rattle-audit](https://github.com/dhruvildarji/rattle-audit) lists what a reviewer still has to read in a
  proved Rattle program. Its own `rattle-mutate` changes one thing at a time in a function body and asks
  Rattle to prove the result; each passing change is "a trial and no verdict".
- [Guarantee Lab](https://github.com/trapperl/guarantee-lab) also finds calls where a Rattle contract allows
  two answers. Its scanner searches number and bool inputs and results, and reports a pair the contract
  accepts. It checks a small fragment exactly; elsewhere a search that finds no pair stays unresolved. In one
  public case, native Rattle proofs confirmed both answers. It also generates other function bodies that keep
  the written contract.
- For Verus, [specdet](https://github.com/q5438722/spec-completeness-checking) does the same kind of check. It
  proves a contract allows one output per input, or gives an input and two outputs that Verus confirms.
- [rattle-witness](https://github.com/burhankhatri/rattle-witness) checks contracts against concrete
  examples, with no proof checking.
- [rattle-scan](https://github.com/gsing120/rattle-scan) flags weak-looking contracts from their text
  ("Heuristics only").
- For Dafny, [DafnyCert](https://arxiv.org/abs/2611.15548) asks the same uniqueness question, with
  certificates both ways. Also MutDafny (arXiv 2511.15403) for Dafny specs, and SpecAgent (arXiv
  2610.05132), whose completeness probe checks that a C postcondition fixes the result.

Couplet is a second opinion from outside the compiler. AnTT proves that at most one answer passes, for every
input, or Couplet shows an input with two results, and Rattle verifies a body that returns each one. It also
compares two versions of a contract, and keeps a list of contracts that are loose on purpose. On the Foundation's
crypto code it found [21 loose contracts](https://github.com/rattle-foundation/rattle/issues/801) that
`cargo rattle strength` left open in Preview 4.

## Tests

```
tests/run.sh
```

It checks the cases and examples listed in [tests/expected.txt](tests/expected.txt), then runs the
command-line tests, and fails if any verdict changes. It also compares the two editions in `cases/` with
[tests/expected_changes.txt](tests/expected_changes.txt). `cases/decoy_module` has no functions to list and
`cases/shut_spec` needs saved attempts, so the command-line tests check those two. It takes about 31
minutes on a laptop.

## License

Apache-2.0, the same as Rattle. See [LICENSE](LICENSE) and [NOTICE](NOTICE): if you redistribute Couplet,
keep the NOTICE.

Made by Angel Linares (notrabbits).
