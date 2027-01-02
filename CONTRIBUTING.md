# Helping out

The most useful thing you can send is a contract where Couplet's verdict is wrong. A ONE-LINER that two results
satisfy is the worst mistake Couplet can make, so that one comes first. A small function is enough. There is
[a form for it](https://github.com/notrabbits/rattle-couplet/issues/new/choose).

A DRAFT isn't a wrong verdict. It means Couplet doesn't know. If you think it should, there's a form for that too.

## Run the tests

The quick ones need Python 3.11 or newer, and no Rattle:

```
python3 -m unittest discover -s tests
```

The full ones need Couplet inside a built Rattle checkout, as in [Install](README.md#in-a-rattle-checkout). They take
about half an hour on a laptop:

```
tests/run.sh
```

GitHub runs the quick tests and two small examples on each pull request. It doesn't run the full ones.

## Send a change

Small is good: one change, and a case in `cases/` that shows it. If a verdict in `tests/expected.txt` changes, say
why in one sentence. Please don't change an expected answer only to make a test pass.

A pull request is read first and run second. [Reviewing a pull request](docs/reviewing-pull-requests.md) says how.
If you add a workflow, a build file or a dependency, say what it's for, because that gets asked first.

Found something that could hurt the person who runs Couplet? That goes through [SECURITY.md](SECURITY.md).
