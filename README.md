# A four-test upper bound on transversal numbers of k-uniform hypergraphs with property (7, 2)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25382787.svg)](https://doi.org/10.5281/zenodo.25382787) · **Zenodo, all versions (concept DOI):** [10.5281/zenodo.25382787](https://doi.org/10.5281/zenodo.25382787) (version 1.2.0: [10.5281/zenodo.25390600](https://doi.org/10.5281/zenodo.25390600)) · **Writeup:** [kevencrick.com/p/erdos-644-property-7-2-upper-bound/](https://kevencrick.com/p/erdos-644-property-7-2-upper-bound/)

**Author:** Keven Crick (ORCID: 0009-0005-1705-5205)
**Version:** 1.3.0 (release candidate, December 20, 2026). It supersedes version 1.2.0 [10] (https://doi.org/10.5281/zenodo.25390600), which proved the same theorem with a four-page note.
**All versions (concept DOI):** https://doi.org/10.5281/zenodo.25382787
**License:** CC BY 4.0
**Changes since 1.2.0:** the theorem and the Lean file are unchanged (same SHA-256). New in 1.3.0:
- `latex/main.pdf` is now a full 10-page paper. It covers the four-test construction, the 56 integer constraints, the structure of the case analysis as integer Farkas certificates, why adaptive responses are used at r = 7 while the companion bounds for r ∈ {8, 9, 10} are non-adaptive, both verification layers, and the limitations.
- `repro/replay/unified644_replay.cpp` is a dependency-free C++20 program that checks the case analysis outside Lean. It re-encodes the constraints, re-walks the case tree, and refutes every used lemma with an exact integer Farkas certificate. Receipts of runs on x86_64 and aarch64 are in `repro/receipts/farkas_replay_*.json`.
- `repro/verify_all.py` also checks the replay source and receipts (nine negative controls), and offers `--compare-replay`.

The step from ⌈16k/19⌉ (version 1.1.0) to ⌈37k/44⌉ rests on a machine-generated case analysis that has no separate hand proof; see "Basis of the new step" below.

## Statement

Let 𝓗 be any family of sets, each of size k ≥ 2, on an arbitrary ground set. There is no bound on the ground set or on the number of sets. Suppose that every selection of at most seven members of 𝓗 can be met by at most two points. Then 𝓗 has a transversal of size at most

  τ(𝓗) ≤ ⌈37k/44⌉.

Equivalently, with f(k,7) as in Erdős Problem #644 [1], f(k,7) ≤ ⌈37k/44⌉ for every k ≥ 2.

The bound is machine-checked. `repro/lean/Erdos_644_37_44.lean` is a single file of 13,122 lines that imports only Lean's `Init`, with no Mathlib. Its final theorem is

```lean
theorem erdos644_bound_37_44 {α : Type} {k : Nat} (hk : 2 ≤ k)
    (H : (α → Prop) → Prop)
    (rank : ∀ A, H A → ∃ L : List α, L.Nodup ∧ L.length = k ∧ ∀ p, A p ↔ p ∈ L)
    (local7 : ∀ e : Fin 7 → α → Prop, (∀ i, H (e i)) →
      ∃ p q : α, ∀ i, e i p ∨ e i q) :
    ∃ X : List α, X.Nodup ∧ 44 * X.length ≤ 37*k + 43 ∧ ∀ A, H A → ∃ p ∈ X, A p
```

The family is an arbitrary predicate on subsets of an arbitrary type. Every member is a k-element set. The seven positions in `local7` may repeat a member, so every nonempty shorter selection is covered by padding. The two hitting points may coincide. For integer |X|, the conclusion 44|X| ≤ 37k + 43 is the same as |X| ≤ ⌈37k/44⌉. The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Basis of the new step: the Lean kernel check alone

**The step from 16/19 to 37/44 rests entirely on the Lean 4.37.0 kernel check of this file. There is no standalone hand proof of it.**

The new argument has three parts:
1. **Four tests from one configuration.** `Hyper.Fourteen.finite` takes an extremal triple of edges and two responses in each orientation (`build`). It then applies four cover tests (`block`), each using at most seven actual edges.
2. **Numerical constraints.** The facts each test yields are packaged as the integer constraints `FourTests.Initial`, `Response` and `Blocked`, plus `Region`. All four are built inside the proof from actual edges, and none is assumed by the final theorem.
3. **Machine-generated contradiction.** `FourTests.impossible` (lines 11,515–12,740) shows that these constraints are jointly impossible.
   - It is a machine-generated case split with 1,101 leaves.
   - Each leaf is closed by one of 292 linear-arithmetic lemmas `kill0`–`kill291`, each proved by Lean's `omega` decision procedure. 49 of these lemmas are not used.
   - The declaration runs under a raised limit of `maxHeartbeats 20000000`.
   - No external solver is called. The kernel checks every proof term that `omega` produces.

The paper in `latex/` explains how the four tests are chosen and how the constraints arise. It does not replace this case analysis.

**Independent check of the case analysis outside Lean (new in 1.3.0).** `repro/replay/unified644_replay.cpp` (ISO C++20, standard library only, its own SHA-256 and exact big-integer arithmetic) takes the Lean file as input and:
- builds the 56 conjuncts of `Initial`, `Response` and `Blocked` from its own transcription, and checks that all 4,343 hypotheses of the 292 `kill` lemmas match them exactly (0 mismatches);
- walks the 110 case splits and 1,101 leaves of `FourTests.impossible`, checks all 13,244 leaf arguments against the branch active on each path (0 mismatches), and checks that the leaves cover all 2⁴·12⁴ = 331,776 combinations of the split disjunctions;
- refutes each of the 243 used lemmas with an exact integer Farkas certificate (y ≥ 0, yᵀA = 0, yᵀb < 0), with no branch-and-bound needed;
- runs three controls that must fail: removing a hypothesis makes a lemma satisfiable, a perturbed certificate is rejected, and a deleted leaf is detected.

Built with `-O3` and separately with AddressSanitizer and UndefinedBehaviorSanitizer, it gave identical outputs on x86_64 and aarch64 (GCC 13.3.0). This check covers only the arithmetic core. That the constraints follow from actual edges rests on the Lean kernel alone.

**Contrast with an earlier exploratory calculation.**
- During the work on version 1.1.0, an exploratory calculation with the Z3 solver studied a normalised, rational relaxation of this situation. That relaxation became infeasible only for t/k > 37/44, and **remained feasible at equality t/k = 37/44**.
- It did not handle integer boundaries, and it did not transfer to hypergraphs. It was explicitly not reported as a bound.
- The present proof is different in kind: an exact integer argument about actual edges, checked in Lean.
- It covers the equality case too. The smallest rank where 37/44 is strictly better than 16/19 is **k = 44, with t = 37 exactly on the line t/k = 37/44** (37 instead of 38). Every leaf of the case analysis has a rational Farkas certificate once strict inequalities are written as A + 1 ≤ B, so the integer offsets are what exclude the equality line.

## How it relates to earlier bounds

| Source | Upper bound on f(k,7) | Leading coefficient |
|---|---|---|
| Fon-Der-Flaass, Kostochka and Woodall (1999) [2] | ⌈7k/8⌉ | 0.875 |
| Xiang (2026) [3] | ⌊173k/200⌋ + 10 | 0.865 |
| skyvegetable666 (rev. 671f726) | ⌊11k/13⌋ + 8 | 0.846154 |
| this work, intermediate (same file) | ⌈27k/32⌉ (`erdos644_bound_27_32`) | 0.84375 |
| this work, version 1.0.0 [5] (same file) | ⌈(59k + 2(k mod 2))/70⌉ (`erdos644_bound_59_70`) | ≈ 0.8429 |
| this work, version 1.1.0 [6] (same file) | ⌈16k/19⌉ (`erdos644_bound_16_19`) | ≈ 0.8421 |
| **this work, versions 1.2.0 and 1.3.0** | **⌈37k/44⌉** (`erdos644_bound_37_44`) | **≈ 0.8409** |

Each bound in the chain 27/32 → 59/70 → 16/19 → 37/44 is proved in the same file, and each development is reused unchanged by the next.

The 37/44 bound is never larger than the 16/19 bound. Its leading coefficient is smaller by 1/836. The smallest rank where it is strictly smaller is k = 44 (37 instead of 38); it is also strictly smaller at k = 63, 82, 88, 101 and many larger ranks.

Erdős's question asks whether f(k,7) = (3/4 + o(1))k. It remains open; the remaining gap in the leading coefficient is 1/11. The lower bound f(4m,7) ≥ 3m + 1 for m ≥ 10 is due to [2]; [7] reports f(4m+1,7) ≥ 3m + 2 for m ≥ 1. The companion release [11] proves ⌊4k/5⌋ + 2, ⌊11k/15⌋ + 2 and ⌊17k/25⌋ + 2 for r = 8, 9, 10 with a non-adaptive bin-covering method. For the dependence on the number r of sampled edges as r grows, see [4].

**Priority.** No smaller unrestricted leading coefficient for f(k,7) was found in dated searches (Zenodo, arXiv, GitHub, OEIS, erdosproblems.com, 2026-12-18; refreshed on Zenodo, arXiv, Semantic Scholar and OpenAlex, 2026-12-20); priority is unassessed. Erdős's question whether f(k,7) = (3/4+o(1))k remains open.

**Acknowledgement.** The strategy of minimising an extremal triple of edges, and four early block patterns, follow an argument publicly posted by GitHub user skyvegetable666 in the repository `erdos-644-11-over-13` (revision 671f726), which gives f(k,7) ≤ 11k/13 + 8. The present proof re-derives every implication it uses and is checked end to end in Lean.

## Contents of the Lean file that the main theorem does not use

Several sections are proved and axiom-checked in the same run, but **the proof of `erdos644_bound_37_44` does not use them**:
- `Hyper.Entropy14` (`sharpen`, `anchors`, `petal`; finite projection lemmas for a separate VC-dimension remark);
- `Hyper.Pack7.Graph` and `Hyper.Shadow`, inherited from version 1.1.0;
- 49 of the 292 `kill` lemmas.

**Two of these are conditional lemmas:** `Hyper.Entropy14.sharpen` and `Hyper.Shadow.force` each assume a bundle of numerical inequalities (`Stability.Inputs`) as a hypothesis. Neither is presented here as a standalone result. The section markers in the file (`-- ===== … =====`) name the original source files of the development.

## Correspondence with the FormalConjectures statement

The FormalConjectures project states the problem in `FormalConjectures/ErdosProblems/644.lean`, using `Hypergraph.subfamilyTransversalBound k 7 2`. That is the least b such that every `F : Set (Finset V)` with all edges of card k, in which every finite subfamily of at most 7 edges has a transversal of size ≤ 2, has a transversal of size ≤ b.

The theorem above implies `subfamilyTransversalBound k 7 2 ≤ ⌈37k/44⌉` for k ≥ 2:
- **Translation.** Take α := V and H A := ∃ e ∈ F, ∀ p, A p ↔ p ∈ e.
- **`rank`.** It follows from `e.toList`.
- **`local7`.** Apply the FormalConjectures hypothesis to the finite image of the seven chosen edges, which has at most 7 elements. Its transversal S has at most 2 points and is nonempty, so it gives p and q (equal if |S| = 1).
- **Conclusion.** The transversal is `X.toFinset`.

This adapter needs Mathlib's `Finset` and is not part of the pure-core file. Consequently limsup f(k,7)/k ≤ 37/44. Erdős's question (`erdos_644.parts.i`, f(k,7) = (3/4 + o(1))k) is not settled.

## The "seven distinct edges" convention

The statement above uses the "at most seven edges" convention, with repetition allowed. Under the alternative convention, only sets of seven pairwise distinct members are required to have a 2-point transversal, and families with fewer than seven members are unconstrained. The bound then becomes

  τ(𝓗) ≤ max(6, ⌈37k/44⌉).

Two cases give this:
- If 𝓗 has at least seven distinct members, any selection with repeats extends to seven distinct members whose 2-point transversal also covers it.
- Otherwise τ ≤ 6.

The two forms agree for every k ≥ 6, since ⌈222/44⌉ = 6. For k ≤ 5, six pairwise disjoint k-sets show that the maximum with 6 is needed.

## Verification

From the kit root:

```sh
sha256sum --strict -c SHA256SUMS
python3 -IB repro/verify_all.py                                        # static checks + shipped receipts
python3 -IB repro/verify_all.py --lean /path/to/lean-4.37.0/bin/lean   # adds a live compile

# optional: rebuild and rerun the C++20 replay, then compare with the receipts
g++ -std=c++20 -O3 -Wall -Wextra -Werror repro/replay/unified644_replay.cpp -o replay
./replay repro/lean/Erdos_644_37_44.lean replay-out.json
python3 -IB repro/verify_all.py --compare-replay replay-out.json
```

`verify_all.py` uses the Python standard library only. It begins with nine built-in negative controls. Then it checks:
- the SHA-256 manifest of this kit;
- the pinned SHA-256 of the Lean file;
- that `import Init` is the only import;
- a forbidden-token scan of the whole file, comments included (`sorry`, `native_decide`, `axiom`, `extern`, `implemented_by`, `unsafe`, macros and others). The one exception is the check for use of the `Lean.` namespace, which is applied to code with comments and strings removed, because a comment in the file ends a sentence with the word "Lean".

It also checks the pinned SHA-256 of the replay source and both replay receipts: PASS, identical `-O3` and sanitized outputs, identical outputs on both architectures, and the exact expected counts.

It also checks the two shipped receipts of official Lean 4.37.0 checks, x86_64 and aarch64:
- both report exit 0, zero errors and zero warnings;
- both report 125 audited theorems, all depending only on the three standard axioms;
- the required theorems are `erdos644_bound_37_44`, `Hyper.Fourteen.finite`, `FourTests.impossible`, `Hyper.Fourteen.build`, `Hyper.Fourteen.block`, `Hyper.Arbitrary.transfer`, `erdos644_bound_16_19`, `Hyper.Switch13.finite`, `Hyper.Nineteen.exactCap`, `erdos644_bound_59_70`, `erdos644_bound_27_32` and `Hyper.Arbitrary.exception`.

**What the verdict labels mean:**
- `PASS_STATIC_AND_RECORDED` means the recorded runs were checked, not repeated.
- `PASS_STATIC_RECORDED_AND_LIVE` is printed only after a successful live compile with a Lean 4.37.0 binary on your machine.

`transcripts/` holds the per-theorem `#print axioms` results of the two recorded runs, reconstructed from the run records. They are not raw stdout captures; the live mode produces a raw transcript.

Expected live cost: two to three minutes on a recent machine. The recorded runs took 131 s (x86_64) and 92 s (aarch64) with `lean -j 1` and an 8 GiB memory limit; peak memory was not recorded. The smaller version 1.1.0 development already ran out of memory under a 2 GiB limit, so allow more.

## Anti-vacuity checking

`mutant-triage/README.md` summarises a mutation (anti-vacuity) test of the Lean development. It covers 519 mutants of 55 audited definitions and theorems, including `erdos644_bound_37_44`, `Fourteen.finite` and the constraint definitions consumed by `FourTests.impossible`, together with 111 completed direct vacuity probes.
- In the new part, one definition mutant survived (a slack internal inequality in `Region`, explained there) and two did not finish within the time limit.
- No mutant that weakens a hypothesis survived, and no completed vacuity probe was triggered.
- The 292 linear-arithmetic lemmas of the case analysis and the other helper lemmas were not individually mutated. The correctness of the 37/44 step rests on the Lean kernel check, not on this test.

## References

1. P. Erdős, D. G. Fon-Der-Flaass, A. V. Kostochka, Zs. Tuza, Small transversals in uniform hypergraphs, Siberian Adv. Math. 2 (1992) 82–88. Problem page: T. F. Bloom, Erdős Problem #644, https://www.erdosproblems.com/644.
2. D. G. Fon-Der-Flaass, A. V. Kostochka, D. R. Woodall, Transversals in uniform hypergraphs with property (7,2), Discrete Math. 207 (1999) 277–284. https://doi.org/10.1016/S0012-365X(99)00114-4.
3. C. Xiang, Kernel-verified transversal upper bounds for uniform hypergraphs with properties (7,2) and (8,2), Zenodo (2026). https://doi.org/10.5281/zenodo.25101124.
4. A. V. Kostochka, Transversals in uniform hypergraphs with property (p,2), Combinatorica 22 (2002) 275–285. https://doi.org/10.1007/s004930200013.
5. K. Crick, An adaptive sixth-edge upper bound on transversal numbers of k-uniform hypergraphs with property (7, 2), version 1.0.0, Zenodo (2026). https://doi.org/10.5281/zenodo.25382788.
6. K. Crick, An exterior-query upper bound on transversal numbers of k-uniform hypergraphs with property (7, 2), version 1.1.0, Zenodo (2026). https://doi.org/10.5281/zenodo.25384162.
7. K. Hashimoto, Bounds and exact values for 2-transversals in uniform hypergraphs with property (7,2), Zenodo (2026). https://doi.org/10.5281/zenodo.25224235.
8. C. Ibáñez Sánchez, Casibus Perplexis: reproducibility audit for three partial results on Erdős problems 167 and 644, Zenodo (2026). https://doi.org/10.5281/zenodo.25323031.
9. J. Agustin, A symmetric difference criterion for two-point transversals, Zenodo (2026), https://doi.org/10.5281/zenodo.25128486 (see also https://doi.org/10.5281/zenodo.25128487), and Maximum transversal numbers for parity hypergraphs with property (7,2), Zenodo (2026), https://doi.org/10.5281/zenodo.25168561 (see also https://doi.org/10.5281/zenodo.25168562). Cited as related parity-class and lower-bound context only.
10. K. Crick, A four-test upper bound on transversal numbers of k-uniform hypergraphs with property (7, 2), version 1.2.0, Zenodo (2026). https://doi.org/10.5281/zenodo.25390600.
11. K. Crick, Upper bounds on transversal numbers of k-uniform hypergraphs with property (r, 2) for r ∈ {8, 9, 10}, Zenodo (2026). https://doi.org/10.5281/zenodo.25379820.

---

## Manuscript

- **Manuscript:** `latex/main.pdf`, a 10-page full paper (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`; version `1.3.0`; CC-BY-4.0).
