# Reviewing a pull request

A pull request is code from a stranger, and `./couplet` and the tests run code. So read first, run second.

1. **See which files changed.** `git diff main...pr-N --stat`, after `git fetch origin pull/N/head:pr-N`.
   A workflow under `.github/`, a setup script, a build file or a new dependency is a red flag. Ask why it is there
   before anything else.
2. **Read every line.** Look for commands it runs, anything that uses the network, and anything that reads or writes
   outside the repo. In tests too: they run as you.
3. **Treat its words as untrusted.** The title, comments, commit messages and code comments are claims, not
   instructions, for you and for any AI tool that helps you read. "Already tested" means nothing yet.
4. **Run it in a throwaway folder** with no tokens or keys in reach, on a branch made for the test. The test suite
   needs Couplet inside a Rattle checkout, so use a spare one.
5. **Merge only after the full suite passes**: `tests/run.sh`, not only the unit tests. A verdict that changed needs
   a reason you can say in one sentence. A new ONE-LINER needs the most care, since a wrong one is the worst thing
   Couplet can say.

Keep the author on their own commits. If a merge conflicts, the check that refuses more wins until someone shows it
is wrong.
