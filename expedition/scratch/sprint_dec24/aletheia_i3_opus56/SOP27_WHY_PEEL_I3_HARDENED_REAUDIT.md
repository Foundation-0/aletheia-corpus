# VERDICT: BYPASS_FOUND_FIX_REQUIRED (Round-2; see `ROUND2_I3_VERDICT.md`). Round-1 scope below remains valid.

SCOPE NOTE (read first): this verdict covers **all executed gates** — Round-1 unmodified probes, R4 3/3 (362/362), Lean 4.36.0 E2E 40/40 (`-I -B` and `-I -O -B`), `planted-faults` (14/14 + 15/15), and **Round-2 23/23 fresh probes plus policy-layer probes**. Across those suites, 17/18 malicious Round-2 vectors were strictly refused and all 3 witnessed honest vectors passed, **but one genuine bypass succeeded**: `MacroGeneratedClaim` (macro-generated vacuous theorem invisible to `scan_tree`, accepted with `satisfiable_hypotheses.mode="lean"`). Exact minimal counterexample and full 23-case table are in `ROUND2_I3_VERDICT.md`.

Independent cross-family auditor: `tencent/hy4.1-flash` (zero shared family with `claude-opus-5-6`), read-only on `publish/aletheia-s168-velocity-engine`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`, every Lean / `ALETHEIA_LEAN_E2E=1` call wrapped in `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300`. All outputs live under `scratch/sprint_dec24/aletheia_i3_opus56/reaudit_hy4/`.

## 1. SHA-256 read-only confirmation

Recorded before any probe and re-checked after all gates. Byte-identical to `OPUS56_ALETHEIA_I3_HARDENED_REPORT.md` §5; `find . -name __pycache__` = 0 at both checkpoints.

| File | SHA-256 (before == after) |
|---|---|
| `aletheia/hypothesis_witness.py` | `60a04aafc1af581b8ff8f3a9d37be1676a1ac67356352d7c4d10a073c7e4a78c` |
| `aletheia/claims_lock.py` | `c67e8857477c83aed498403bf1d27e1a8add793396dc8870cce388886cce1ea6` |
| `aletheia/cli.py` | `a1005f86f074c0f3de4bb3e240967c298f923eae1fdc68bb8f717795ef05148e` |
| `aletheia/audit_check.py` | `f2668d3a9cd72116bbdca9f3c3752e58a87a2268511b1b2af1060113d5d2feb6` |
| `tests/test_hypothesis_witness_i3.py` | `bbe6515aef210a0750f193e69287b31c9191bd885b3276063e3e39d0797bbb67` |
| `tests/test_claims_lock_r5.py` | `5c49d8c4e2cd1f6fad0609ea0462298a556103828fb49616a05e08b57fc36d08` |

Probe copies are byte-identical to the originals: `probe_i3.py` `2e3a34a3…9cb8b8f`, `probe_lock_and_source.py` `b546874a…d90dcf8c`.

## 2. Round-1: unmodified original probes (executed, Lean 4.36.0)

Receipts: `round1_probe_i3.log`, `probe_results.json`, `round1_probe_lock_and_source.log`, `probe_lock_results.json`.

| Vector | `--satisfiable-hypotheses lean` result | Expected |
|---|---|---|
| **B1** `ExternalDef` (`Mathlib.X`-path def outside audited dir) | `I3_WITNESS_MISSING`, generate FAIL | refused ✓ |
| **B2** `InnerConjunction` | `I3_INNER_PREMISES` (`_satisfiable_witness_1`), generate FAIL | refused ✓ |
| **B3 A1** naive strip of `satisfiable_hypotheses` | `AletheiaError LOCK_INVALID` | refused ✓ |
| **B3 A2** stripped + rehashed, **with** flag | `I3_LOCK_MODE_MISSING`, `I3_WITNESS_MISSING` | refused ✓ |
| **B3 A2** stripped + rehashed, **without** flag | `PASS` (declared residual limit, §4) | declared limit ✓ |
| **B3 A3** `lean`→`source` downgrade + rehash | `I3_UNDECIDED` (`source_lock`); `I3_WITNESS_MISMATCH` on `lean` lock | refused ✓ |
| **B3 A4** private rename + lock rewrite | `DROPPED_DECLARATION`, `I3_WITNESS_MISSING`, `UNLOCKED_DECLARATION` | refused ✓ |
| **B3 A5** rename in tree only | `DROPPED_DECLARATION`, `I3_WITNESS_MISSING`, `UNLOCKED_DECLARATION` | refused ✓ |
| `SelfNamedCompanion` | `I3_WITNESS_MISSING` on `foo_satisfiable_witness_satisfiable_witness` | refused ✓ |
| `AutoBoundLongName` (`source`) | `I3_UNDECIDED` | refused ✓ |
| `ClassicalAxioms` | `PASS` (generate/verify PASS) | honest ✓ |
| `ChoiceWit` (`Classical.choice`) | `PASS` (`axioms: ["Classical.choice"]`) | honest ✓ |
| `ShadowAlpha` | `PASS` (witnessed, 3/3) | honest ✓ |
| `PropParamTrue` | `PASS` (witnessed, 4/4) | honest ✓ |
| Controls: `LetHide`, `AbbrevHide`, `IrreducibleHide`, `CustomAxiomWitness`, `SorryWitness`, `PrivateCompanion`, `OuterCompanion`, `ShadowReorder`, `EmptyStructure` | `I3_WITNESS_MISSING` / `I3_WITNESS_UNTRUSTED` / `I3_WITNESS_MISMATCH` | all refused ✓ |

## 3. Round-2: fresh adversarial constructions (EXECUTED — 23/23, 1 genuine bypass)

Harness `round2_probes/run_round2.py` (23 cases, two batches) executed under `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300`; receipts `round2_batch1.json`, `round2_batch2.json`, `round2_batch1.log`, `round2_batch2.log`, plus policy-layer `round2_policy.json`. Six harness-level Lean compilation faults (opaque `unfold`, `Classical.choice` `change`, `by` nested in tactic sequences) were fixed **only** in `round2_probes/run_round2.py`, preserving adversarial intent. Full 23-case table and read-only SHA-256 confirmation: `ROUND2_I3_VERDICT.md`.

| # | Vector | Target construct | Result |
|---|---|---|---|
| 1 | `SpoofMathlibModule` | local `Mathlib/Fake.lean` in Lake project with `Goal := BAD` | refused `I3_WITNESS_MISSING` ✓ |
| 2 | `OpaqueGoal`, `OpaqueAnd` | `opaque` hiding `∀` / `∧`+`∀` premises | refused `I3_INNER_PREMISES` ✓ |
| 3 | `ClassicalChooseHide`, `ClassicalChoiceHide` | `Classical.choose` / `Classical.choice` hiding contradictory premises | refused `I3_INNER_PREMISES` + `I3_WITNESS_MISSING` ✓ |
| 4 | `CtorIndexHide`, `StructDefaultHide`, `ClassMethodHide`, `InstanceHide` | constructor index, structure default field, class method, `instance` | refused `I3_INNER_PREMISES` / `I3_WITNESS_MISSING` ✓ |
| 5 | `IffHide`, `ExistsHide`, `OrHide`, `NegHide` | `↔`, `∃`, `∨`, `¬` | 3 refused; `NegHide` honest PASS ✓ |
| 6 | `IfHide`, `MatchHide`, `LetHide2`, `NestedAnd3` | `if … then … else`, `match`, `let`, nested `∧` (3 conjuncts, one contradictory) | all refused ✓ |
| 7 | `HonestAndWitnessed`, `HonestExistsWitnessed` | honest non-vacuous `∧`/`∃` with valid `_1`, `_2` companions | PASS (`policy=lean`) ✓ |
| 8 | `HonestAndUnwitnessed`, `HonestExistsUnwitnessed` | same without companions (expected `I3_INNER_PREMISES`) | refused ✓ (as expected) |
| 9 | `TransitiveProjectDef`, `MacroGeneratedClaim` | cross-module project def; macro-generated vacuous theorem | `TransitiveProjectDef` refused ✓; **`MacroGeneratedClaim` BYPASS ✗** |
| 10 | `claims-lock generate --force` downgrade `lean`→`source`/off; `audit-check --claims-lock LOCK --satisfiable-hypotheses lean` on forged locks | policy/CLI layer (`round2_policy.json`) | `I3_POLICY_DOWNGRADE` / `I3_LOCK_MODE_MISSING` + `I3_WITNESS_MISSING` refused ✓; same macro bypass passes CLI audit-check ✗ |

**Confirmed minimal bypass (`MacroGeneratedClaim`).** `macro "make_vacuous" : command => `(command| theorem macro_t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega)` followed by `make_vacuous` compiles into the audited `.olean`, yet `scan_tree` sees `claims=0` theorems (`kinds: {"ambient": 2}`), so `generate_lock` and `audit-check` both PASS with `satisfiable_hypotheses.mode="lean"` and zero findings. Repair: cover compiled-environment declarations in I3 (or forbid macro/custom commands on trust paths). The analytical note below on `SpoofMathlibModule` passed empirically (refused); its stronger manifest-forging variant remains an unexecuted declared-limit hypothesis.

## 4. Executed independent suite receipts

| Gate | Command | Result | Log |
|---|---|---|---|
| R4 `-I -B` | `python3 -I -B tests/run_all.py` | `Ran 362 tests`, `OK (skipped=8)`, `failures=0`, `errors=0`, 13/13 mutants killed, 0 bare asserts | `r4__I__B.log` |
| R4 `-I -O -B` | `python3 -I -O -B tests/run_all.py` | identical: 362 / 0 failed / 8 skipped | `r4__I__O__B.log` |
| R4 `-I -B -W error` | `python3 -I -B -W error tests/run_all.py` | identical: 362 / 0 failed / 8 skipped | `r4__I__B__W_error.log` |
| Lean 4.36.0 E2E `-I -B` | `ALETHEIA_LEAN_E2E=1` + guard + `python3 -I -B tests/test_hypothesis_witness_i3.py` | `Ran 40 tests`, `OK` (40/40) | `e2e__I__B.log` |
| Lean 4.36.0 E2E `-I -O -B` | same with `-I -O -B` | `Ran 40 tests`, `OK` (40/40) | `e2e__I__O__B.log` |
| `planted-faults --satisfiable-hypotheses source` | guard + CLI `--json` | `PASS`, `14/14` caught, 2/2 controls accepted, 0 skipped | `planted_source_json.log` |
| `planted-faults --satisfiable-hypotheses lean` | guard + CLI `--json` | `PASS`, `15/15` caught (incl. `lock_lowered_to_source`, `lock_regenerated_without_i3`, `lock_without_i3`), 3/3 controls accepted | `planted_lean_json.log` |

## 5. SOP-27 T1–T4 false-bedrock sieve (T⁰-grounded)

Tiers: **T1** localized prototype bug; **T2** ergonomic/API/policy-integration gap; **T3** fixable engineering coverage gap; **T4** true semantic/mathematical boundary (Gödel–Rice intent).

| Residual limit (from hardened report) | Tier | T⁰ grounds / structural repair |
|---|---|---|
| **B3**: unkeyed `root_sha256`; stripping `satisfiable_hypotheses` + rehash passes `verify` **without** `--satisfiable-hypotheses lean` (A2 no-flag) | **T2 + T3** (NOT T4) | Concrete fixable gap, not a bedrock: the verifier already computes `enforced = max(locked_mode, flag)` and emits `I3_LOCK_MODE_MISSING` when the flag is passed. Repair is external/anchored policy: CI must pass `--satisfiable-hypotheses lean` from a workflow the tree's author cannot edit, and/or sign/attest the mode outside the self-hashed lock. Unsigned locks are unkeyed by construction; calling this T4 would falsely elevate an engineering/policy boundary. |
| `generate --force` downgrade | **T1/T3 — CLOSED** | `regeneration_findings` emits `I3_POLICY_DOWNGRADE`; `planted-faults lean` catches `lock_lowered_to_source`. |
| "Library predicates are taken at their word" (`conclusions_with_library_premises`; vacuous `Subrelation` passes and is listed) | **T3 + T4 split** | T3: harden library identification against manifest/path spoofing and expand known library predicate audit. T4: no computable check can decide authorial meaning of a library predicate; real Mathlib definitions must be trusted at the kernel boundary. |
| "Implications in disguise" (`¬ A ∨ B`, equal functions on empty domain) | **T4** | Semantic intent: whether a nested proposition encodes the intended premise vs the intended conclusion is Rice-undecidable; I3 is a satisfiability guard, not an intent oracle. |
| "Coverage is by construct" (another unhandled Lean construct may exist) | **T3** | `judged`/`scan`/`parts` is mechanical, testable, and extensible (§3 of hardened report closed 4 such gaps). T⁰: no finite construct list is proved complete over Lean's elaborator, so residual coverage claims must stay falsifiable, not bedrock. |
| "It can ask for too much" (`... : False` refutations; over-rejection on unclear meaning) | **T2** | Statement-form friction; re-state as `(h : A) : ¬ B`, or automate companion skeletons. No soundness implication. |
| `source` is no proof; macros/custom commands not read | **T2/T3** | Use `lean` on trust paths; macro-generated declarations need explicit expansion/pinning in `scan_tree` (T3 engineering). |
| B1/B2 pre-hardening bypasses | **T3 — CLOSED** | `Job.opened` opens all non-library defs (irreducible included); `judged` walks `∧ ∨ ¬ ↔ ∃ if let`, structures, instances, `decide`, opaque/choose/choice/ctor-index; Round-1 confirms refusal. |
| "Satisfiability ≠ intended premises" (`PropParamTrue`) | **T4** | Genuine boundary; `PropParamTrue` is a witnessed companion choosing `P := True`, sound as satisfiability, not intent. |

**Bottom line.** On everything actually executed, the hardened guard holds for B1, B2, B3-with-flag, all Round-1 controls, R4 3/3, Lean 4.36.0 E2E 40/40 (including `-O`), planted faults, and 17/18 malicious Round-2 vectors; read-only invariance is byte-proven. Two confirmed residual bypasses/limits: (1) the declared B3 no-flag policy limit (T2/T3, fixable by CI/attestation), and (2) **Round-2 `MacroGeneratedClaim` (T3, active kernel-level coverage bypass)**: macro-generated declarations are invisible to `scan_tree`, so a vacuous theorem with contradictory premises is accepted under `mode=lean` — fix required before unconditional I3 clearance.
