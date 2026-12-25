# Related work, as read on 2026-12-20 and 2026-12-25 (pages loaded; summaries from their READMEs)

- Guarantee Lab (github.com/trapperl/guarantee-lab): "A software guarantee system for discovering weak
  specifications ... Built with Rattle in mind." Mutation testing: "generates alternative Rattle function
  bodies while preserving the written contract." Rattle part runs on a Node.js interpreter. License not stated.
- rattle-guard (github.com/Krshs90/rattle-guard, MIT) and Charmer (github.com/Tracework1/Charmer, Apache-2.0) also
  show answers that a contract lets through, without a Rattle build. Each has its own way to work out a contract on
  small inputs, and each can ask AnTT for some proofs. `couplet skim` needs Rattle's compiler, because it asks AnTT
  about the contract that Rattle generated.
- rattle-audit (github.com/dhruvildarji/rattle-audit, Apache-2.0): lists what a reviewer still has to check
  in a proved Rattle program and "flags contracts that say less than they seem to". Includes rattle-mutate:
  "changes one thing at a time in each function that has an ensures" and asks Rattle to prove the mutant.
- rattle-witness (github.com/burhankhatri/rattle-witness): "checks Rattle contracts against concrete
  examples"; "No program execution or proof checking." License not stated.
- Spec Probe (github.com/Xyzophic/spec-probe) and rattle-frost (github.com/keithadler/rattle-frost) also show which
  results a contract allows at an input. Each works that out in its own way, and Spec Probe can have AnTT check one
  result per input as well. `couplet read` asks AnTT about each result, on the contract that Rattle generated.
- DafnyCert (arXiv 2611.15548): certificates that a Dafny spec is strong or weak; mutation score fallback.
- MutDafny (arXiv 2511.15403): mutation testing of Dafny specs.
- ProofPulse (arXiv 2608.30818): proof coverage for Dafny, with vacuous proofs and unneeded preconditions.
