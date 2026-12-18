# Changelog

## 1.2.0
- Bound improved from ⌈16k/19⌉ to ⌈37k/44⌉ (`erdos644_bound_37_44`). The 1.1.0 Lean development is kept verbatim and extended by lines 6,147–13,122.
- The new step rests entirely on the Lean kernel check of a machine-generated case analysis (`FourTests.impossible`; 1,101 cases; 292 `omega`-proved lemmas; `maxHeartbeats 20000000`). There is no separate hand proof; see README, "Basis of the new step".
- Verifier: 125 audited theorems. The `Lean.` namespace check now runs on code with comments removed, and an eighth negative control was added.
- Records of official Lean 4.37.0 checks on x86_64 and aarch64.
- Mutation (anti-vacuity) test of the new part summarised in `mutant-triage/`: 84 mutants, 73 killed, 9 survived (8 expected; 1 slack internal inequality, explained), 2 unresolved at the time limit.

## 1.1.0
- Bound improved from ⌈(59k + 2(k mod 2))/70⌉ to ⌈16k/19⌉ (`erdos644_bound_16_19`); the rank k = 19 is closed separately (`Nineteen.exactCap`).
- Erdős's question is stated as f(k,7) = (3/4 + o(1))k, correcting the form in the 1.0.0 manuscript.

## 1.0.0
- f(k,7) ≤ ⌈(59k + 2(k mod 2))/70⌉ (`erdos644_bound_59_70`), with the intermediate ⌈27k/32⌉ in the same file.
