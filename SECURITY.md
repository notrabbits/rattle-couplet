# Security

## Report a problem

Please don't open a public issue for it. Go to the repo's
[Security tab](https://github.com/notrabbits/rattle-couplet/security) and choose "Report a vulnerability". The report
stays private. Say what you ran, what happened, and which version of Couplet it was. `--version` prints it.

A wrong verdict isn't a secret. It goes in a normal issue, and it's very welcome there.

## What Couplet runs

- `check` builds a copy of your crate, with `bazel` in a Rattle checkout and with `cargo-rattle` anywhere else.
- `hunt` also runs the crate's functions on small inputs, in the interpreter that comes with Rattle's compiler.
- `compare --since` asks `git` for the older version of a crate.
- `couplet setup` and the GitHub Action download the Rattle Foundation's compiler. They check the file's SHA-256
  before they unpack it, and stop if it's another file. `setup` asks before it downloads, unless you add `--yes`.
  Nobody has audited that compiler.

## What Couplet writes

Copies, logs and reports go in `work/`, in Couplet's own folder. That's the clone, or `~/.cache/couplet` if you
installed Couplet or run it with `uvx`. `setup` keeps the compiler in `~/.local/share/couplet`. `accept` writes your
reasons to a ledger file, and [the README](README.md#usage) says where that is. `compare --since` can put the older
version in your system's temp folder while it runs. The Action keeps the compiler in `~/.cache/couplet-action` and
unpacks it in the runner's temp folder. Couplet doesn't edit the crate's source. Bazel and the compiler can keep files
of their own in other places.

## Crates from strangers

A build can run commands. A `BUILD.bazel` can start a program, and then it runs as you, with your files and your
keys in reach. Couplet stops on some build files that it can't trust to mean the same in its copy. That protects the
verdict. It doesn't protect your computer, and Couplet has no sandbox of its own.

So put a stranger's crate in a sandbox, without tokens or keys, and write the `BUILD.bazel` yourself.
[As a gate for other people's crates](docs/json.md#as-a-gate-for-other-peoples-crates) has the rest, like which
verdicts may count as a pass.
