# VERDICT: PASS_I3_HARDENED

B1, B2 and B3 are refused by `claims-lock verify --satisfiable-hypotheses lean` and by `audit-check --claims-lock LOCK --satisfiable-hypotheses lean`. This is my own result and has not been audited independently.

**Condition of the verdict (B3).** A forged lock with the I3 field removed still gets PASS from a `verify` run *without* the flag. The lock hash has no key, so the verifier cannot detect this. CI has to pass the flag, from a workflow that the authors of the tree cannot change.

**Found while finishing, both resolved:**
1. The first real-Lean run failed 1 of 40 tests, `test_the_proposed_statement_is_accepted`. The test was wrong, not I3: under `include h`, a companion pasted into the same section gets `h` as its own binder, so refusing it is right. The test now writes `omit h in`.
2. I found four more silent bypasses in `lean` mode, of the same kind as B1. They are fixed and tested (section 3).

## 1. Root causes and fixes

| | Cause | Fix (`aletheia/hypothesis_witness.py` unless noted) |
|---|---|---|
| B1 | `isOwn` only opened definitions of the audited directory | `Job.opened` opens every definition outside the libraries, irreducible ones included. `libraryModules` and `_library_packages` identify a library by the directory it is loaded from and its git URL in `lake-manifest.json`, not by name, so a project module called `Mathlib.X` is opened. `source`: a file that imports from outside the tree is `I3_UNDECIDED` (`_imports_from_outside`) |
| B2 | Inner premises were listed, not refused | `judged` / `scan` / `parts` walk the conclusion through `∧ ∨ ¬ ↔ ∃ if let`, structures, instances and `decide`. Each premise list needs its own witness `t_satisfiable_witness_1`, `_2`, ...; otherwise `I3_INNER_PREMISES`. `source` refuses any inner `∀` or `→` |
| B3 | `verify` accepted any recorded mode, private theorems were not read, `generate --force` could lower the mode | `policy_findings`: `I3_LOCK_MODE_MISSING`, `I3_POLICY_DOWNGRADE`. `regeneration_findings` stops `--force` from lowering the mode. Private theorems are checked. `verify_lock` runs the stronger of the two modes and reports `i3_policy`. The trust model is in the docstring of `claims_lock.py` and in the CLI help |

## 2. Before and after, the auditor's vectors

Byte-identical copies of the probes, Lean 4.36.0. "Before" is the auditor's own result file; the originals are unchanged (SHA-256 checked).

| Vector | Before | After |
|---|---|---|
| **B1** ExternalDef | PASS | `I3_WITNESS_MISSING` |
| **B2** InnerConjunction | PASS | `I3_INNER_PREMISES` |
| **B3** A1 naive strip | `LOCK_INVALID` | `LOCK_INVALID` |
| **B3** A2 stripped and rehashed, with flag | `I3_WITNESS_MISSING` | `I3_LOCK_MODE_MISSING`, `I3_WITNESS_MISSING` |
| **B3** A2, **without flag** | PASS | **PASS (limit, see above)** |
| **B3** A3 `lean` lowered to `source`, no flag | PASS | `I3_UNDECIDED` |
| **B3** A4 private rename | PASS | `DROPPED_DECLARATION`, `I3_WITNESS_MISSING`, `UNLOCKED_DECLARATION` |
| **B3** A5 rename in tree only | FAIL | FAIL, also `I3_WITNESS_MISSING` |
| SelfNamedCompanion | PASS | `I3_WITNESS_MISSING` |
| AutoBoundLongName (`source`) | PASS | `I3_UNDECIDED` |
| Let, Abbrev, Irreducible, EmptyStructure, Private- and OuterCompanion | `I3_WITNESS_MISSING` | same |
| ShadowReorder | `I3_WITNESS_MISMATCH` | same |
| CustomAxiom, Sorry witness | `I3_WITNESS_UNTRUSTED` | same |
| ClassicalAxioms, ChoiceWit, ShadowAlpha, PropParamTrue (honest) | PASS | PASS |

The auditor's A4 now fails partly because the old lock is still there. An attacker would delete it first, so I tested that too (`extra/forged_locks.py`): 3 bad trees and 1 honest tree, each with a lock recording off, `source` or `lean`. With `lean` required, `verify` and `audit-check` refuse all 11 bad combinations and accept only the honest tree with a `lean` lock. With no flag, the three bad trees whose lock says "off" pass.

## 3. Four further bypasses, found and closed

Each passed `lean` mode silently before this session's fix (`extra/before.txt`) and gives `I3_INNER_PREMISES` now (`extra/after.txt`). The contradictory proposition was hidden behind:

1. an `opaque` constant
2. `Classical.choose ex`
3. `(Classical.choice ne).P`
4. the index of an inductive constructor

What cannot be opened is now read through its type, its value and the statement of the proof it comes from. `source` covers the same constructs (`_hiding`, `_telling_type`). A new cross-module test keeps the helpers outside the audited tree.

## 4. Verification of the final files

| Gate | Result |
|---|---|
| R4 `-I -B`, `-I -O -B`, `-I -B -W error` (`tests/run_all.py`) | 362 run, 0 failed, 8 skipped, in each. The 8 are the real-Lean tests, run separately below |
| Lean 4.36.0 E2E, I3 suite, `-I -B` | 40/40, 0 skipped |
| Lean 4.36.0 E2E, I3 suite, `-I -O -B` | 40/40, 0 skipped |
| `planted-faults`, `source` | 14/14 caught, 2/2 controls accepted, 0 skipped |
| `planted-faults`, `lean` | 15/15 caught (9 are I3 faults), 3/3 controls accepted, 0 skipped |
| Real Mathlib (`extra/mathlib_check.py`) | 13/13 honest claims need no witness (`Nat.Prime`, `Continuous`, `Measurable`, `Tendsto`, `IsPrime`, `Injective`, `Nodup`, ...); 3/3 vacuous claims refused |
| Hygiene of the six I3 files | 0 bare asserts, 0 home paths; nothing committed or pushed |

- The E2E runs were split into three parallel parts inside one guard slot. Together the parts cover all 40 tests.
- The Mathlib check ran the probe directly against a prebuilt Mathlib, not through a Lake project that requires it.
- Step 7: 82 `__pycache__` directories removed, all in sibling worktrees under `publish/`. They held only untracked `.pyc` files whose sources are present.

## 5. Files

| File | Lines | SHA-256 |
|---|---|---|
| `aletheia/hypothesis_witness.py` | 1133 | `60a04aafc1af581b8ff8f3a9d37be1676a1ac67356352d7c4d10a073c7e4a78c` |
| `aletheia/claims_lock.py` | 1116 | `c67e8857477c83aed498403bf1d27e1a8add793396dc8870cce388886cce1ea6` |
| `aletheia/cli.py` | 544 | `a1005f86f074c0f3de4bb3e240967c298f923eae1fdc68bb8f717795ef05148e` |
| `aletheia/audit_check.py` | 2624 | `f2668d3a9cd72116bbdca9f3c3752e58a87a2268511b1b2af1060113d5d2feb6` |
| `tests/test_hypothesis_witness_i3.py` | 750 | `bbe6515aef210a0750f193e69287b31c9191bd885b3276063e3e39d0797bbb67` |
| `tests/test_claims_lock_r5.py` | 581 | `5c49d8c4e2cd1f6fad0609ea0462298a556103828fb49616a05e08b57fc36d08` |

This session changed only `hypothesis_witness.py` and `test_hypothesis_witness_i3.py`; the other four are as the previous run left them. `claims_lock.py`, `cli.py`, `audit_check.py` and `test_claims_lock_r5.py` also carry earlier uncommitted work that is not part of I3. The other modified files in `git status` were not touched.

## 6. What I3 does not show (Law 4)

- **Intent.** It shows that the premises can hold together, not that they are the intended ones.
- **Library predicates** are taken at their word. `lean` lists claims that use one whose definition opens to a `∀` in `conclusions_with_library_premises`; a vacuous `Subrelation` claim passes and is listed.
- **Implications in disguise.** `¬ A ∨ B`, or two functions that are equal only because their domain is empty, are not recognised.
- **Coverage is by construct.** The walk over conclusions is tested, not proved complete. Section 3 shows that an audit can miss a construct, so another one may exist.
- **It can ask for too much.** Where the meaning is unclear, `lean` demands a witness that a closer reading would not need, and `source` refuses. Claims of the form `... : False` cannot have a witness; state them as `¬ B`.
- **`source` is no proof.** It relies on the tree being built elsewhere. Use `lean` for a claim that matters.
- **Macros.** Theorems produced by a macro or custom command are pinned as text and not read by I3.

Evidence is in `harden_verify/`: `summary.txt`, `r4_*.log`, `e2e_try.*.log`, `e2e_O.*.log`, `planted_*.log`, `auditor_rerun/`, `extra/`, and the first failing run in `e2e_i3_first_run_FAILED.log`.
