# Anti-Vacuity Specification Mutation Audit Summary (`v1.0.0`)

- **Target Module:** `repro/lean/Erdos_644_59_70.lean` (`SHA-256: 8a2e31579a5f902f087f85cad72ecc85939d65e6ff8f2035800b46b39873ffb9`, `3,982` lines, pure Lean `4.37.0` `Init`)
- **Shared Prefix Equivalence:** Lines `11–3,050` are byte-identical (`SHA-256: d465baeea69948005f5e3c7d38a819d15794474f33aa271b9d6cdfb22765c11e`) to the intermediate `27/32` development. Because any prefix mutation that fails elaboration in the prefix file also fails elaboration when lines `3,051–3,982` are appended, surviving prefix mutants of `59/70` form a subset of surviving prefix mutants of `27/32`.

## 1. Audited Results (`23 / 23` Slices `PASS`, `0` Falsifying / Weakening / Definition Survivors)

| Component | Audited Declarations | Clean Slices (`PASS`) | Total Mutants | Falsifying Alarms (`FA`) Killed | Unused-Hyp Weakening (`HW`) Killed | Whole-File Def Mutants Killed | Direct Vacuity Probes (`CLEAR`) | Timeouts / Resource / Errors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Round-11 `59/70` delta** (`L3,052–3,982`) | `14` | `7 / 7` | `142` | `24 / 24` | `27 / 27` | `8 / 8` | `19 / 19` | `0 / 0 / 0` |
| **Shared `27/32` prefix** (`L11–3,050`) | `27` | `16 / 16` | `230` | `42 / 42` | `89 / 89` | `14 / 14` | `53 / 53` | `0 / 0 / 0` |
| **Combined Tier-1 Audit** | **`41`** | **`23 / 23`** | **`372`** | **`66 / 66`** | **`116 / 116`** | **`22 / 22`** | **`72 / 72`** | **`0 / 0 / 0`** |

- **Audited Round-11 (`59/70`) Declarations (`14`):** All `8` new definitions (`A`, `J`, `K`, `N`, `Split`, `L1`, `L2`, `L4`), `Round11.rounding`, and all `5` public/headline theorems (`Round11.unrestricted`, `Round11.allRanks`, `Arbitrary.round11`, `Arbitrary.round11All`, and `erdos644_bound_59_70`).
- **Audited Shared Prefix (`27/32`) Declarations (`27`):** Core & arbitrary-family definitions (`Uniform`, `Local`, `Bound`, `Miss`, `Avoid`, `LocalSets`, `TauLE`, `Rank`, `Seven`, `Transversal`, `Sub`, `units`; `14/14` whole-file definition mutants killed) plus key reduction, compactness, transfer, and headline theorems (`avoid_of_not`, `reduction`, `twoEdges`, `close`, `Round10.unrestricted`, `Round10.allRanks`, `collect`, `someEdge`, `finiteWitness`, `toLocal`, `transfer`, `Arbitrary.unrestricted`, `Arbitrary.allRanks`, `erdos644_bound_27_32`, `exception`).
- **Benign Control Survivors (`41` total, `0` specification gaps):** `18` equivalent `M4a` duplicate-hypothesis controls + `23` `tightness_strengthening` controls (expected benign survivors; zero `FA`, `HW`, or definition-level survivors).

## 2. Explicit Scope Disclosure & Exclusions

- **Not Individually Mutated (Tier-1 Scope):** `162` intermediate internal helper lemmas in the shared `27/32` prefix (`L39–1,851` and `L1,880–2,726`) and `26` intermediate internal Round-11 helper lemmas (`L3,051–3,900`: `base`..`traceH` and `masks`..`close`) were **not** individually mutated. They are exercised transitively as proof dependencies of the mutated definitions and headline theorems; no claim of individual mutant coverage or `"zero gaps"` is made for those unmutated internal helpers.
