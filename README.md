# An Adaptive Sixth-Edge Upper Bound on Transversal Numbers of $k$-Uniform Hypergraphs with Property $(7, 2)$

- **Author:** Keven Crick (Independent Researcher, `kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))
- **Version:** `v1.0.0` (December 18, 2026)
- **License:** Creative Commons Attribution 4.0 International (`CC-BY-4.0`, see `LICENSE`)
- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`)
- **Formalization & Verification Kit:** `repro/lean/Erdos_644_59_70.lean` (`3,982` lines, pure Lean `4.37.0` `Init`, zero Mathlib, zero `sorry`, zero `native_decide`, `74` audited theorems using strictly standard axioms `{propext, Classical.choice, Quot.sound}`), `repro/receipts/`, `transcripts/`, `mutant-triage/README.md`, and fail-closed zero-dependency verifier `repro/verify_all.py`.

---

## 1. Main Theorem

Let $\mathcal{H}$ be any (finite or infinite) family of $k$-element sets ($k \ge 2$) on an arbitrary ground set in which every selection of at most seven edges admits a $2$-element transversal (property $(7, 2)$, Erdős Problem #644). Then

$$\tau(\mathcal{H}) \;\le\; \left\lceil \frac{59k + 2(k \bmod 2)}{70} \right\rceil.$$

The formula equals $\lceil 59k/70 \rceil$ except when $k \equiv 51 \pmod{70}$ (where it is one larger). For $k = 1$, the sharp universal bound is $2$ (`Hyper.Arbitrary.round11All`). The definition-unfolded final theorem in `repro/lean/Erdos_644_59_70.lean` is:

```lean
theorem erdos644_bound_59_70 {α : Type} {k : Nat} (hk : 2 ≤ k)
    (H : (α → Prop) → Prop)
    (rank : ∀ A, H A → ∃ L : List α, L.Nodup ∧ L.length = k ∧ ∀ p, A p ↔ p ∈ L)
    (local7 : ∀ e : Fin 7 → α → Prop, (∀ i, H (e i)) →
      ∃ p q : α, ∀ i, e i p ∨ e i q) :
    ∃ X : List α, X.Nodup ∧ 70 * X.length ≤ 59*k + 69 + 2*(k%2) ∧ ∀ A, H A → ∃ p ∈ X, A p
```

| Source | Upper Bound on $f(k, 7)$ | Leading Coefficient |
|---|---|---:|
| EFKT (1992); Fon-Der-Flaass, Kostochka & Woodall (1999) | $\lceil 7k/8 \rceil$ | `0.8750` |
| Xiang (2026, `10.5281/zenodo.25101124`) | $\lfloor 173k/200 \rfloor + 10$ | `0.8650` |
| `skyvegetable666` (GitHub rev. `671f726`, plain acknowledgement) | $\lfloor 11k/13 \rfloor + 8$ | `0.8462` |
| This work, intermediate (`erdos644_bound_27_32`, same file) | $\lceil 27k/32 \rceil$ | `0.8438` |
| **This work (`erdos644_bound_59_70`)** | **$\lceil (59k + 2(k \bmod 2))/70 \rceil$** | **`0.8429`** |

- **Scope & Priority:** To our knowledge, this is the sharpest unrestricted upper bound for $f(k, 7)$ as of December 18, 2026 (zero prior hits across Zenodo, arXiv, GitHub, OEIS, `erdosproblems.com/644`, and `openproofnetwork.org`; absence of a search hit does not prove global priority). Erdős's $3k/4$ conjecture remains open (gap $13/140$).
- **Attribution:** The extremal-triple strategy and four initial support patterns draw on `skyvegetable666` (`erdos-644-11-over-13`, rev. `671f726`); all required implications are proved end-to-end in pure Lean `4.37.0`.
- **Conventions & `FormalConjectures` Bridge:** Under the $7$-distinct-edges convention (`PropRDist`), $\tau(\mathcal{H}) \le \max(6, t(k))$, coinciding with $t(k)$ for all $k \ge 6$. Desk mapping to `FormalConjectures/ErdosProblems/644.lean` (`cf95275a`) gives $\limsup f(k, 7)/k \le 59/70$ (does not settle `erdos_644.parts.i`).
- **Static-Finishing Barrier Remark:** An explicit $6$-set configuration of rank $70m$ shows that static finishing queries on these six anchors alone cannot cross $59/70$ (written analysis, not formalized in Lean; not a counterexample to Erdős #644).

---

## 2. Independent Verification & Anti-Vacuity Audit

```sh
sha256sum --strict -c SHA256SUMS
(cd repro && sha256sum --strict -c SHA256SUMS)
python3 -IB repro/verify_all.py                                       # VERDICT: PASS_STATIC_AND_RECORDED (live Lean: NOT RUN)
python3 -IB repro/verify_all.py --lean /path/to/lean-4.37.0/bin/lean  # VERDICT: PASS_STATIC_RECORDED_AND_LIVE
```

- **Dual-ISA Kernel Checks (`lean -j 1`, peak memory not recorded):** `x86_64` (`48.42 s`) and `aarch64` (`31.98 s`) both pass with `0` errors, `0` warnings, and `74 / 74` audited theorems strictly on `{propext, Classical.choice, Quot.sound}`. Files in `transcripts/` are reconstructed per-theorem axiom summaries from the run records (not raw stdout captures; live mode emits raw stdout).
- **Anti-Vacuity Mutation Audit (`mutant-triage/README.md`):** `23 / 23` clean slices `PASS` across `41` audited declarations (`372` specification mutants: `FA 66/66`, `HW 116/116`, `def_full_module 22/22` killed; `72 / 72` direct vacuity probes `CLEAR`; `0` falsifying, hypothesis-weakening, or definition survivors; `41` benign control survivors). Intermediate internal helper lemmas (`162` in the shared `27/32` prefix + `26` in the Round-11 delta) are not individually mutated and are transparently disclosed as Tier-1 scope exclusions.
