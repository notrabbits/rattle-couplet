# Related work, as read on 2026-12-20 and 2026-12-25 (pages loaded; summaries from their READMEs)

- Guarantee Lab (github.com/trapperl/guarantee-lab): "A software guarantee system for discovering weak
  specifications ... Built with Rattle in mind." Mutation testing: "generates alternative Rattle function
  bodies while preserving the written contract." Rattle part runs on a Node.js interpreter. License not stated.
- rattle-guard (github.com/Krshs90/rattle-guard, MIT) and Charmer (github.com/Tracework1/Charmer, Apache-2.0) also
  show answers that a contract lets through, without a Rattle build. Each has its own way to work out a contract on
  small inputs, and each can ask AnTT for some proofs. `couplet skim` needs Rattle's compiler, because it asks AnTT
  about the contract that Rattle generated.
- Since its version 0.6.0 (2026-12-24), rattle-guard also has AnTT prove that a contract on whole numbers and bools leaves
  one answer, and with `--diff` that a rewritten one isn't weaker. Its proof "rests on AnTT and on how rattle-guard reads
  the contract". Couplet starts from the contract that Rattle generated, and Rattle verifies both bodies of a COUPLET.
- rattle-audit (github.com/dhruvildarji/rattle-audit, Apache-2.0): lists what a reviewer still has to check
  in a proved Rattle program and "flags contracts that say less than they seem to". Includes rattle-mutate:
  "changes one thing at a time in each function that has an ensures" and asks Rattle to prove the mutant.
- rattle-witness (github.com/burhankhatri/rattle-witness): "checks Rattle contracts against concrete
  examples"; "No program execution or proof checking." License not stated.
- Spec Probe (github.com/Xyzophic/spec-probe) and rattle-frost (github.com/keithadler/rattle-frost) also show which
  results a contract allows at an input. Each works that out in its own way, and Spec Probe can have AnTT check one
  result per input as well. `couplet read` asks AnTT about each result, on the contract that Rattle generated.
- Charmer also hunts for an input that breaks a function, and for a `requires` that rules it out. It runs its own
  version of the language. `couplet hunt` runs the code in the interpreter of Rattle's compiler, which is there "to find
  undefined behavior in programs that aren't proved yet", and asks AnTT about the contract that Rattle generated.
- The Rattle Foundation's `cargo-rattle prove` names the values at which a proof fails, since its third preview (2026-12-25).
  With `--run-values` it builds a plain function on numbers and bools, runs it on them and compares the answer with
  `ensures`. `couplet hunt` needs no failed proof, and also does lists, structs and methods.
- DafnyCert (arXiv 2611.15548): certificates that a Dafny spec is strong or weak; mutation score fallback.
- MutDafny (arXiv 2511.15403): mutation testing of Dafny specs.
- ProofPulse (arXiv 2608.30818): proof coverage for Dafny, with vacuous proofs and unneeded preconditions.
