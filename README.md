# An Exterior-Query Upper Bound on Transversal Numbers of $k$-Uniform Hypergraphs with Property $(7, 2)$

- **Author:** Keven Crick (Independent Researcher, `kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))
- **Version:** `v1.1.0` (December 18, 2026; Concept DOI: [10.5281/zenodo.25382787](https://doi.org/10.5281/zenodo.25382787); supersedes `v1.0.0` [10.5281/zenodo.25382788](https://doi.org/10.5281/zenodo.25382788))
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE`)
- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`)
- **Formalization & Verification Kit:** `repro/lean/Erdos_644_16_19.lean` (`6,139` lines, pure Lean `4.37.0` `Init`, zero Mathlib, zero `sorry`, zero `native_decide`, `117` audited theorems using strictly standard axioms `{propext, Classical.choice, Quot.sound}`), `repro/receipts/`, `transcripts/`, `mutant-triage/README.md`, and fail-closed zero-dependency verifier `repro/verify_all.py`.

---

## 1. Main Theorem & Changes Since `v1.0.0`

Let $\mathcal{H}$ be any (finite or infinite) family of $k$-element sets ($k \ge 2$) on an arbitrary ground set in which every selection of at most seven edges admits a $2$-element transversal (property $(7, 2)$, Erdős Problem #644). Then

$$\tau(\mathcal{H}) \;\le\; \left\lceil \frac{16k}{19} \right\rceil.$$

The definition-unfolded final theorem in `repro/lean/Erdos_644_16_19.lean` is:

```lean
theorem erdos644_bound_16_19 {α : Type} {k : Nat} (hk : 2 ≤ k)
    (H : (α → Prop) → Prop)
    (rank : ∀ A, H A → ∃ L : List α, L.Nodup ∧ L.length = k ∧ ∀ p, A p ↔ p ∈ L)
    (local7 : ∀ e : Fin 7 → α → Prop, (∀ i, H (e i)) →
      ∃ p q : α, ∀ i, e i p ∨ e i q) :
    ∃ X : List α, X.Nodup ∧ 19 * X.length ≤ 16*k + 18 ∧ ∀ A, H A → ∃ p ∈ X, A p
```

| Source | Upper Bound on $f(k, 7)$ | Leading Coefficient |
|---|---|---:|
| EFKT (1992); Fon-Der-Flaass, Kostochka & Woodall (1999) | $\lceil 7k/8 \rceil$ | `0.8750` |
| Xiang (2026, `10.5281/zenodo.25101124`) | $\lfloor 173k/200 \rfloor + 10$ | `0.8650` |
| `skyvegetable666` (GitHub rev. `671f726`, plain acknowledgement) | $\lfloor 11k/13 \rfloor + 8$ | `0.8462` |
| This work, intermediate (`erdos644_bound_27_32`, same file) | $\lceil 27k/32 \rceil$ | `0.8438` |
| This work, `v1.0.0` (`erdos644_bound_59_70`, `10.5281/zenodo.25382788`, same file) | $\lceil (59k + 2(k \bmod 2))/70 \rceil$ | `0.8429` |
| **This work, `v1.1.0` (`erdos644_bound_16_19`)** | **$\lceil 16k/19 \rceil$** | **`0.8421`** |

- **Upgrade & Erratum Since `v1.0.0`:** Improves `v1.0.0` by `1/1330` in the leading coefficient (first strict improvement at `k = 19`, giving `16` vs. `17` via `Hyper.Nineteen.exactCap`; no equality claimed; never larger for any `k ≥ 2`, strictly tighter for all `k ≥ 1,261`) by bypassing the six-anchor static barrier at `59/70` with exterior-point queries. Also corrects a prose wording inaccuracy in `v1.0.0` (`f(k, 7) = (3/4 + o(1))k` rather than `3k/4 + O(1)` for the open Erdős #644(i) question; `v1.0.0` theorems unaffected).
- **Priority & Scope:** To our knowledge, this is the sharpest unrestricted upper bound for $f(k, 7)$ as of December 18, 2026 (zero rival hits across Zenodo, arXiv, GitHub, OEIS, `erdosproblems.com/644`, `openproofnetwork.org`, and `hexagonmath.org`; absence of a search hit does not prove global priority). Erdős's asymptotic $3/4$ question remains open (gap $7/76$).
- **Conventions, `FormalConjectures` Bridge & Ancillary Disclosure:** Under `PropRDist`, $\tau(\mathcal{H}) \le \max(6, \lceil 16k/19 \rceil)$, coinciding for all $k \ge 6$. Desk mapping to `FormalConjectures/ErdosProblems/644.lean` (`cf95275a`) gives $\limsup f(k, 7)/k \le 16/19$ (does not settle `erdos_644.parts.i`). Ancillary sections `Hyper.Pack7.Graph` and `Hyper.Shadow` (including conditional lemma `Hyper.Shadow.force`) are not used by `erdos644_bound_16_19`.

---

## 2. Independent Verification & Anti-Vacuity Audit

```sh
sha256sum --strict -c SHA256SUMS
(cd repro && sha256sum --strict -c SHA256SUMS)
python3 -IB repro/verify_all.py                                       # VERDICT: PASS_STATIC_AND_RECORDED (live Lean: NOT RUN)
python3 -IB repro/verify_all.py --lean /path/to/lean-4.37.0/bin/lean  # VERDICT: PASS_STATIC_RECORDED_AND_LIVE
```

- **Dual-ISA Kernel Checks (`lean -j 1`, peak memory not recorded):** `x86_64` (`89.62 s`) and `aarch64` (`58.05 s`) both pass with `0` errors, `0` warnings, and `117 / 117` audited theorems strictly on `{propext, Classical.choice, Quot.sound}`. Files in `transcripts/` are reconstructed per-theorem axiom summaries from the run records (not raw stdout captures; live mode emits raw stdout).
- **Anti-Vacuity Mutation Audit (`mutant-triage/README.md`):** Cumulative `28 / 28` clean slices `PASS` across `46` audited declarations (`5` Round-13 delta + `41` byte-identical `v1.0.0` prefix; `435` mutants: `FA 91/91`, `HW 131/131`, `def_full_module 40/40` killed; `81 / 81` vacuity probes `CLEAR`; `0` falsifying, weakening, or definition survivors; `49` benign control survivors). Ancillary modules and intermediate internal helpers are transparently disclosed as excluded from individual mutation.
