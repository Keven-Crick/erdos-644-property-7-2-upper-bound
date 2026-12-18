# Mutation (anti-vacuity) test: summary

This file summarises a mutation test of `repro/lean/Erdos_644_37_44.lean`. The test asks whether the Lean statements are vacuous or loose in ways a reader might miss. Examples are hypotheses that are never used, a conclusion that would hold for a trivial reason, or definitions whose exact form does not matter. It complements, and does not replace, the kernel check recorded in `repro/receipts/`.

## Method

Each audited declaration was copied, changed in one small, deterministic way (a *mutant*), and re-checked with the official Lean 4.37.0 x86_64 binary under an 8 GiB memory limit. A mutant is *killed* if Lean rejects it, *survives* if Lean accepts it, and is *unresolved* if the check did not finish within the per-mutant time limit. Unresolved mutants are not counted as killed.

The operators are:
- swap or flip an inequality;
- drop or negate a hypothesis;
- perturb a numeric constant;
- negate a conclusion;
- replace a definition by a constant predicate, or perturb its arithmetic;
- add a duplicate hypothesis, which is a planted control that should survive.

Mutants of definitions were checked by re-elaborating the whole file. Mutants of theorem statements were checked on the file truncated after the mutated theorem.

Four direct vacuity probes were also run on audited theorems:
- **V1:** try to derive `False` from its hypotheses.
- **V2:** try to prove its conclusion automatically after removing its propositional hypotheses.
- **V3:** look for hypotheses the proof does not use.
- **V4:** check axiom hygiene.

A probe is *triggered* if any of these succeeds.

**Earlier parts.** Lines 8–6,146 of this file are byte-identical to the development of version 1.1.0 (⌈16k/19⌉), which in turn contains those of versions 1.0.0 and the ⌈27k/32⌉ development. Those parts were mutated in the earlier files:
- A statement mutant there is checked on the same truncated text as it would be here, apart from header comments.
- A definition mutant that fails there also fails here, since this file only adds code after the inherited part.

## Scope

The following declarations were mutated:
- **Earlier parts (46 declarations):** as listed in the mutation summary of version 1.1.0, covering the ⌈27k/32⌉, ⌈(59k + 2(k mod 2))/70⌉ and ⌈16k/19⌉ parts.
- **New ⌈37k/44⌉ part, lines 6,147–13,122 (9 declarations):**
  - the constraint definitions `FourTests.Initial`, `FourTests.Response`, `FourTests.Blocked` and `Hyper.Fourteen.Region`;
  - the case analysis `FourTests.impossible`;
  - the steps `Hyper.Fourteen.build` and `Hyper.Fourteen.block`;
  - `Hyper.Fourteen.finite`;
  - `erdos644_bound_37_44`.

**Coverage of the case analysis, stated plainly.**
- `FourTests.impossible` itself received only one statement mutant, which was killed, and no vacuity probe.
- It is exercised mainly through the 20 whole-file mutants of the four constraint definitions it consumes.
- The 292 linear-arithmetic lemmas `kill0`–`kill291` were not individually mutated.
- As the README explains, the correctness of this step rests on the Lean kernel check, not on this test.

**Not individually mutated:**
- the 292 `kill` lemmas;
- the other intermediate helper lemmas of all parts;
- the ancillary sections `Hyper.Entropy14`, `Hyper.Pack7.Graph` and `Hyper.Shadow`, which the main theorem does not use. Among them, `Entropy14.sharpen` and `Shadow.force` are conditional lemmas.

**No claim is made about these.**

## Results

| | Earlier parts (v1.1.0 summary) | New ⌈37k/44⌉ part | Total |
|---|---:|---:|---:|
| Mutants | 435 | 84 | **519** |
| Killed | 386 | 73 | **459** |
| Survived | 49 | 9 | **58** |
| Unresolved (time limit) / out of resources / syntactically invalid | 0 / 0 / 0 | 2 / 0 / 0 | **2 / 0 / 0** |
| Mutants designed to make the statement false: killed | 91 / 91 | 27 / 30 (1 survived, 2 unresolved) | **118 / 121** |
| Mutants that weaken a hypothesis: killed | 131 / 131 | 33 / 33 | **164 / 164** |
| Definition mutants: killed | 40 / 40 | 17 / 20 (1 survived, 2 unresolved) | **57 / 60** |
| Vacuity probes triggered | 0 / 81 | 0 / 30 (1 more not completed; see below) | **0 / 111** |

## Mutants in the new part that were not killed

**One surviving definition mutant, explained.**
- In `Hyper.Fourteen.Region`, the second disjunct's bound `2(y − x) ≤ 6t − 5k` was made strict.
- `Region` is only ever *assumed* by the lemmas that use it. It is *established* in exactly two places, and both still go through with the strict form:
  - the first disjunct, in `Fourteen.finite`;
  - by `omega`, in `reverse`.
- So this mutant narrows an internal invariant that is not tight. It changes no public statement, and the whole file, including `erdos644_bound_37_44`, still checks.
- This shows that one inequality in that internal invariant has slack. It does not show that a hypothesis of the main theorem is unused or that its conclusion is trivial.

**Two unresolved definition mutants.**
- `FourTests.Response` (a constant 2 changed to 1) and `FourTests.Blocked` (a constant 1 changed to 0) did not finish re-elaboration within the 480 s per-mutant limit.
- They are neither killed nor survived. No conclusion is drawn from them.

**One vacuity probe not completed.**
- An unused-hypothesis probe for one hypothesis of `Hyper.Fourteen.block` did not finish within the run's time limit.
- The same hypothesis is shown to be needed by two killed mutants, one that reverses it and one that drops it.
- The other twelve probes on `block` (including V1 and V2) are clear.

**Expected survivors (8).**

| Declaration | Survivors | Why each is implied by the original |
|---|---:|---|
| `erdos644_bound_37_44` | 1 control + 3 | duplicate hypothesis; conclusion `44·\|X\| ≤ 37k + 43` weakened to `43·\|X\|`, `38k` or `+44` |
| `Hyper.Fourteen.finite` | 1 control + 3 | duplicate hypothesis; hypothesis `37k ≤ 44t` strengthened to `37k < 44t`, `38k ≤ 44t` or `37k ≤ 43t` |

The survivors of the earlier parts (49) are listed in the version 1.1.0 summary, and all are controls or strengthened hypotheses or weakened conclusions.

**Conclusion.** Within the scope above:
- no mutant that weakens a hypothesis survived;
- every completed vacuity probe stayed clear;
- the only surviving mutant designed to make a statement false is the slack internal invariant in `Region` explained above;
- two definition mutants are unresolved.

This is evidence that the audited statements use their hypotheses and that their conclusions are not trivially true. It is not a proof of that, and it says nothing about the declarations listed as not individually mutated.
