# Anti-Vacuity Specification Mutation Audit Summary (`v1.1.0`)

- **Target Module:** `repro/lean/Erdos_644_16_19.lean` (`SHA-256: 860cef7df39cdccd2cc49c84e37d8a454c83238de0d0a14f8565d95e44f420e4`, `6,139` lines, pure Lean `4.37.0` `Init`)
- **Shared Prefix Equivalence:** Lines `16–3,987` are byte-identical (`SHA-256: 24ce21114ba654e5af493e1a028176151986bf4a8f4cde8ccd3bed3d0bce9756`) to lines `11–3,982` of the `v1.0.0` (`59/70`) file (`10.5281/zenodo.25382788`), whose lines `11–3,050` are byte-identical (`d465baee…`) to the intermediate `27/32` file. Any prefix mutation failing elaboration in the prefix file also fails when later lines are appended, so prefix survivors of `16/19` are a subset of prefix survivors already cleared in `v1.0.0`.

## 1. Audited Results (`28 / 28` Clean Slices `PASS`, `0` Falsifying / Weakening / Definition Survivors)

| Component | Audited Declarations | Clean Slices (`PASS`) | Total Mutants | Falsifying Alarms (`FA`) Killed | Unused-Hyp Weakening (`HW`) Killed | Whole-File Def Mutants Killed | Direct Vacuity Probes (`CLEAR`) | Timeouts / Resource / Errors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Round-13 `16/19` delta** (`L3,988–6,139`) | `5` | `5 / 5` | `63` | `25 / 25` | `15 / 15` | `18 / 18` | `9 / 9` | `0 / 0 / 0` |
| **Shared `v1.0.0` prefix** (`27/32` + `59/70`) | `41` | `23 / 23` | `372` | `66 / 66` | `116 / 116` | `22 / 22` | `72 / 72` | `0 / 0 / 0` |
| **Cumulative Tier-1 Audit** | **`46`** | **`28 / 28`** | **`435`** | **`91 / 91`** | **`131 / 131`** | **`40 / 40`** | **`81 / 81`** | **`0 / 0 / 0`** |

- **Audited Round-13 (`16/19`) Delta Declarations (`5`):** Core Round-13 definitions `Hyper.Switch13.OK` and `Hyper.Back.Weak` (`18/18` whole-file definition mutants killed) plus the three key/headline theorems `Hyper.Nineteen.exactCap` (`k = 19`), `Hyper.Switch13.finite`, and `erdos644_bound_16_19`.
- **Benign Control Survivors (`49` cumulative: `8` delta + `41` prefix; `0` specification gaps):** Delta survivors are strictly `2` planted duplicate-hypothesis controls (`M4a`) + `6` `tightness_strengthening` controls; prefix survivors are `18` `M4a` + `23` `tightness_strengthening`. Zero `FA`, `HW`, or definition-level survivors occurred in any audited slice.

## 2. Explicit Scope Disclosure & Exclusions

- **Ancillary Modules (Unused by `erdos644_bound_16_19`, Not Individually Mutated):** `Hyper.Pack7.Graph` (`L5,420–5,661`) and `Hyper.Shadow` (`L5,662–5,741`, including conditional lemma `Hyper.Shadow.force`) do not enter the proof of `erdos644_bound_16_19` and are excluded from mutation claims.
- **Intermediate Internal Helpers (Not Individually Mutated — Tier-1 Scope):** Intermediate Round-13 helper lemmas (`L3,989–6,063` outside `OK`/`Weak`) and intermediate prefix helpers (`162` in `27/32` + `26` in `59/70`) are exercised transitively as proof dependencies of the mutated definitions and headline theorems; no claim of individual mutant coverage or `"zero gaps"` is made for those unmutated internal helpers.
