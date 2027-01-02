# JSON and exit codes

Run `./couplet check --json examples/bigger_weak`. Progress goes to stderr.
The report goes to stdout, even when a verdict makes the command fail.

| Exit | When |
| --- | --- |
| 2 | A command error, a skipped crate, DRAFT, WRITER'S BLOCK, or a public function Couplet didn't read |
| 1 | COUPLET or REVISED |
| 0 | Only ONE-LINER or FREE VERSE, or nothing to check |

The highest code wins. REVISED means the old acceptance no longer covers the loose contract.
`--no-fail` gives every verdict exit 0. A skipped crate or command error still exits 2.
After argument parsing, a command error produces an `error` string and an empty `crates` array.
Invalid command syntax and interrupted runs can stop before writing JSON.

## In CI

Run [examples/ci.sh](../examples/ci.sh) from a writable job folder in a built Rattle checkout.
With Couplet in `rattle/playground/couplet`, try these from the checkout root in separate jobs.

```bash
rattle/playground/couplet/examples/ci.sh examples/bigger_fixed  # exits 0
rattle/playground/couplet/examples/ci.sh examples/bigger_weak   # exits 1
```

Replace the example path with your crate folders. Keep `couplet.json` as an artifact
even on failure. The script saves the status before reading the report, prints the
functions that need attention and returns the same status. It uses `--no-witness`
to leave witness details out of the report.

On GitHub, [the action](../README.md#on-github) checks crates without a checkout. Which verdicts make it fail depends
on its `fail-on` setting, not on the table above. A crate that Couplet can't even start on always does.

## As a gate for other people's crates

Couplet judges the contract, not the person who wrote it. If a crate comes from someone you don't know:

- Run Couplet in a sandbox, and write your own `BUILD.bazel`. A build file can run commands. Couplet stops on one
  that picks its own files, leaves proofs out, or could mean something else in the folder of Couplet's copy.
- Point `COUPLET_LEDGER` at a file you control. An author can accept their own loose contract.
- Pass only on ONE-LINER, or on FREE VERSE from your own ledger. Count DRAFT, `unread_public` above 0, a
  crash, a timeout and an empty `functions` array as not checked, never as a pass. Exit 0 can mean that
  there was nothing to check, and `--no-fail` always hides the verdict from the exit code.
- FREE VERSE covers the crate's own files. If a crate or an AnTT library it depends on changes, accept again.

## Schema 1

`schema_version` is the number 1. `version` is Couplet's version string. `exit_code` is the integer the command
returns, including the effect of `--no-fail`. `crates` is an array. Each crate has a path in `crate` and a
`functions` array. A skipped crate has `skipped` with a reason and an empty array. A crate error uses `error`. A
checked crate has `unread_public`, the number of public functions in its `src/` that aren't in `functions`: those
in a `mod` block, a trait, a trait impl, an unsupported impl header or a file the crate doesn't declare.
Methods in a simple generic impl like `impl<T> Wrapper<T>` get `unknown` entries with reason `unsupported`, one
per name. Only `compare` still counts them as unread. A macro call
outside a function body counts as one, and so does a derive that isn't Rattle's, since either may write a function.
The count can be too high. It leaves out functions that `pub use` passes on from another crate: check those in the
crate they come from. A crate from `check` includes its `target` and elapsed `seconds`. `checker` says which build of
Rattle judged it: the checkout around Couplet, or the version that `cargo-rattle` gives. Look for `final_build`
(`passed` or `FAILED`) when Couplet reached the final build, or `log` for a failed probe.

Each function has a `function` path, a plain `verdict` and a display `name`, even with `--plain`. `detail` is the
line that the report shows next to the verdict, except for a ONE-LINER on the card of `read`.

| verdict | name | Details |
| --- | --- | --- |
| `tight` | ONE-LINER | `strategy` names the uniqueness proof. `allowed_input` is one input AnTT confirmed `requires` allows; it's left out when there is no `requires`, and no ghost field in what comes in. `answer` is one of the inputs where AnTT confirmed that a result passes, with that `result`; it's left out if only Rattle's proof says so. `existence` begins with "total and verified; " for a `#[total]` function. |
| `loose` | COUPLET | `strategy` and `counterexample` show how two results pass. `keep_error` appears if a ledger `keep` failed. |
| `accepted` | FREE VERSE | Same as loose, plus the reason in `why`, and `keep` if accepted with `--keep`. |
| `changed` | REVISED | Same as loose, plus the change in `why`. |
| `unknown` | DRAFT | `why` explains the `reason` code below. |
| `impossible` | WRITER'S BLOCK | `strategy` and `why`, with an input in `example` unless no input is allowed. |

DRAFT has one of six reasons. `unsupported` means Couplet can't read or check this signature or contract. `build`
means a build failed or didn't give a usable answer. `timeout` means the crate's time was up before Couplet was done
with this function. `undecided` means the checks ran without settling the question. `no_input` means at most one
result passes, but Couplet found no input that `requires` and the ghost fields allow, so the promise may cover
nothing; `allowed_input` is `null` there.
`no_answer` means at most one result passes, but at the input in `example` Couplet found no result that does, so the
contract may be impossible there. When Couplet can't try the input that AnTT names, there is no `example`, and `why`
names it.
There is none either when every input Couplet tried has a result, but the function has a type like `Option`, `Vec`
or `struct Wrap(u8)`, a struct from another crate, a signed number, a `u128`, a `char`, a text or a reference other
than `&[u8]`, and nobody has proved that every allowed input has one: AnTT couldn't, and Rattle's proof of `#[total]`
isn't there or doesn't count. None of these is a pass.

For `tight`, `equality` is `exact` for equality of the result and changed arguments, or `model` if
any part of that outcome uses a model. In the latter case `as_modeled` names the types. Two different
representations can have the same model. A gate that needs exact equality should require both
`verdict == "tight"` and `equality == "exact"`. A `Vec` and a `String` count as exact: by their items
and their text, not by how much room they hold. Older reports can lack `equality`.
`equality` doesn't affect the verdict, the ledger hashes or the Action's exit rules.

A `counterexample` has an `inputs` object and two results, `r` and `s`. Numbers are integers, booleans are the
strings `"true"` and `"false"`, and structs are objects keyed by field. A `char` or a text is a string that holds
it the way Rust writes it, quotes included, such as `"'a'"` and `"\"ab\""`. A slice, an array and a `Vec` are
arrays, and so is a tuple. `Some(3)` is `{"Some": [3]}`, `None` is `{"None": []}`, and your own enums look the
same, with their fields in order. `()` is `[]`. If the function has `&mut` parameters, `changes` lists their names,
and `r`, `s` and `result` are objects: each of those names with the value it's left with, and `result` with what
the function returns, if it returns something. An `answer` has the same `inputs` and one `result`, or `null` when
AnTT confirmed that a result passes without Couplet knowing which. When requested, `witness` maps each printed
result to `accepted` or `refused` for the patched body. COUPLET requires the confirming lemma and both verified
bodies, even with `--no-witness`. That option omits the `witness` field and its sentence in `detail`.
The pair remains in `counterexample`, and progress on stderr still includes the witness results.

In these values, a struct whose fields have no names, like `struct Wrap(u8)`, is an array, as a tuple is. One without
fields is its name, `"Full"`. Two more kinds of strings can stand where a value would. `"any Clock"` is an input of a
type that hides its insides: what the entry says holds for every value of it. `"[0; 1048577]"` is a list that's too long
to write out, the item and how many times it's in there. A text that long is `"&\"a\".repeat(1048577)"`. A function that
Couplet didn't check has no `changes`.

A function can also have `contract`, its `hash`, `hash_error`, notes on `strategies` tried and an `existence`
note. `contract` is the full unfolded contract when Couplet could read it whole, or what the probe printed when
it couldn't. For a ONE-LINER, `existence` says how sure it is that a result exists: "a result exists for every
allowed input" when AnTT proved that, or "a result confirmed at every allowed input tried, other inputs weren't
checked". A function that makes a list longer has "a result exists for every allowed input with lists of up to
a million items, longer ones weren't checked". For a `#[total]` function it can be "a result exists for every
allowed input unless the code runs out of room, by Rattle's proof of #[total]". `as_modeled` lists the types
with a model in what the function gives back. Two answers that look alike in the model are one answer there.
`made_inside` lists the crate's own types with a private field among the parameters of a COUPLET. Only the
crate's own code can make such an input, so check that some of it does. `too_big` is `true` if no computer has
room for the input of a COUPLET, a list of more than 2^56 bytes.

`hash` is `full2-` followed by 32 hex digits of SHA-256, or `null` if the contract couldn't be read whole
(`hash_error` gives one line on why). It covers the full contract, the signature's types, and the crate's files that
can change what the contract means, not other crates. Use `verdict` for the decision. Ignore fields you don't recognize.

`work/last_run.json` holds the array of crates. Each file under `work/reports/` holds one checked crate. Both use
the same entries as stdout, and in the first one a crate outside a checkout has its `folder` too. `work/` is in
Couplet's own folder: the clone, or `~/.cache/couplet` for an installed copy.

## Reading a contract

`read CRATE FUNCTION --json` checks one function and adds `reading` to its entry. `written` is the contract as it
stands in the source, and `specs` has the definitions it names, as they stand in `specs/`. Couplet can miss one, for
example in another crate or inside a `mod` block, and then says so there. `inputs` has a few inputs that `requires`
allows, each with the results AnTT confirmed as `allowed` and as `refused`, and `unsettled` for those it couldn't
tell. If `inputs` is empty, `why` says why, here or in the function's entry.

It exits 0 when AnTT settled at least one result, or proved that nothing can pass. It exits 2 otherwise.

## Two versions

`compare OLD NEW --json` and `compare --since REF CRATE --json` give one crate, the new one, with `compared_with`
for the old. Each public function has a `change` in place of a `verdict` and a `name`:

| `change` | Meaning |
| --- | --- |
| `weaker` | It asks for more, promises less, lost a mark such as `#[total]`, or gained `#[unconfined]`. |
| `gone` | The new version doesn't have it, or its module is private now. With a `why`, a `pub use` may still bring it out. |
| `retyped` | Its signature or one of its types changed. |
| `unknown` | Couplet couldn't tell. `why` says what stopped it. |
| `stronger` | No old caller can break, and AnTT confirmed an example of what is better, or its marks promise more now. |
| `safe` | No old caller can break. |
| `new` | The old version didn't have it. |
| `same` | The contract means the same. `how` is there when AnTT wasn't needed, because no file outside `proofs/` changed. Without `how`, AnTT proved it. |
| `bare` | Neither version has a contract, so there was nothing to compare. |

`asks` compares `requires` (`same`, `less`, `no more`, `more` or `unknown`), and `promises` compares `ensures`
(`same`, `more`, `no less`, `less` or `unknown`). `asks_example` and `promises_example` hold the input that shows
it, and for a promise the result. `marks` compares the marks (`same`, `more`, `less` or `unknown`), and `marks_why`
says what is more or less. `exports_changed` is true if a `pub use` is gone, leads elsewhere or stands in a
private module now. If the crate has one that ends in `*`, a new `pub use` counts too. So does a new name in that
one's file if it's in a function's path, like `g` in `inner::g`, since it may hide what the `*` brings out. With two
of those, a public name like that counts in any file, since both may bring it out. Then a name can lead to another
function, or to none, and Couplet goes by where each one is written.

| Exit | When |
| --- | --- |
| 1 | A function is `weaker` or `gone` |
| 2 | Otherwise, one is `unknown` or `retyped`, `exports_changed` is true, or a file changed and Couplet didn't read a public function |
| 0 | Otherwise |

## Stronger contracts

`strengthen CRATE FUNCTION --ensures EXPR --json` checks one function. The function
entry describes the original contract, before any ledger entry. The crate's `proposal`
contains the added `ensures`, the original pair's fate in `case` (`excluded`, `remains`
or `unknown`), and `uniqueness` (`proved`, `refuted` or `unknown`). A `survivor` is
a result AnTT checked at that input against both the old and new conditions.
The command leaves the ledger and `work/last_run.json` alone.

| Exit | What AnTT checked |
| --- | --- |
| 0 | At most one answer for every allowed input, plus a surviving answer at the old input. |
| 1 | Both original answers still pass. |
| 2 | Anything else, including just ruling out the old pair, or a command error. |

The extra clause applies to the contract alone. Exit 0 gives no guarantee that the
implementation meets it, or that an answer exists at every other input.

## Suggested contracts

`suggest CRATE FUNCTION --json` checks one function and adds a `suggestion` to its crate. `ensures` is the clause to add,
or `null`. With a clause, `from` says where the idea came from, `contract` or `body`, and `note` is the reminder to check
that it's what you want. `proved` has what holds with the clause in place: `one_answer` (exactly one, at every allowed input) and `body` name who proved it,
`still_passes` is the input where two answers passed before with one that still does, and `examples` counts yours.
Without a clause, `why` gives the reason. `written` is the contract as it stands in the source. `tried` lists the ideas
Couplet got to, each with what was `found`. The function entry describes the contract as it is, before any ledger entry.
The command leaves the crate, the ledger and `work/last_run.json` alone.

| Exit | When |
| --- | --- |
| 0 | There is a suggestion, and every proof behind it holds. |
| 2 | Anything else: no idea, no proof, a contract that isn't loose, a function that isn't covered yet, or a command error. |

Exit 0 says that the clause fits the code. It doesn't say that the code is right.

## A quick look

`skim --json CRATE...` gives the same outline as `check`: `crates`, each with its `functions`. But a function has a
`guess` in place of a `verdict`: `likely loose`, `likely tight`, `likely impossible` or `can't tell`. `why` says what
it rests on. `pair` holds an input with two results that pass, and `at` an input where nothing does. Both look like
a `counterexample` and an `example` in `check`, and `changes` is there for the same functions. It exits 2 if it
couldn't read a crate, and 0 otherwise, so never use it as a gate.

## Plot holes

`hunt --json CRATE` gives the same outline for one crate. A function's `found` is `hole`, `nothing` or `not run`, and then
`why` says why not. `inputs` counts the inputs it ran on, and `ensures` says whether it has an `ensures` at all. A `hole`
holds:

- `kind`: `fault` for a step that fails, `panic` for a panic in a function that promises never to, `answer` for an answer
  that `ensures` refuses, or `impossible` if AnTT proved that no answer meets `ensures` there.
- `inputs`: the simplest input that breaks it. `what`: what happens there, in words.
- `in`: the function where it happens, which can be one that this one calls. `place`: the file and line, if Rattle names one.
- `answer`: what it returned, and `other`: an answer that would pass, if Couplet knows one. For a function that changes a
  `&mut` parameter, both give each value after the call by name, and the function has `changes`, as in `check`.

`requires` is the clause that would rule the hole out, if a simple one does. If AnTT couldn't judge some of the answers
behind it, `note` says how many. Without a `requires`, `note` tells of an input where the function panics or doesn't
end and that isn't a hole, or one that only breaks it after other calls, of answers that nobody compared with
`ensures`, of inputs that Hunt left out, or of a hole that AnTT had no time left to check a `requires` for. If the
crate can't be read or run, there is an `error` and no `functions`. It exits 1 for a hole, 2 for an error or if not one
function ran, and 0 otherwise. A 0 only says that nothing turned up.
