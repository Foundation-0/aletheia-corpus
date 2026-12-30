# VERDICT: I3_PASS_READY_TO_SHIP | ENTROPIC_MADELUNG_INDEP_CERTIFIED

Independent cross-family Round-3 final re-audit (Lean 4.36.0). Read-only on `publish/aletheia-s168-velocity-engine` and `lean4_pr101/`; `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`; every `lake`/`lean`/`leanchecker` invocation wrapped in `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300`; no GPU use; nothing committed or pushed. A prior run earlier today executed most of Parts 1 and 3 and was cut off before the final reports; this audit verified every check from actual execution receipts and **independently re-ran every step whose pass/fail receipt was missing or incomplete** (all Part 3 Lean gates, the axiom tally, the lock regeneration, the BEFORE/AFTER hashes, and the `SHA256SUMS` check). All receipts: `scratch/sprint_dec24/aletheia_i3_opus56/reaudit_hy4_r3/logs/`.

## 1. Read-only invariance — 6 I3 files, BEFORE == AFTER

Recorded before any test and re-checked after all gates (`logs/i3_sha256_BEFORE.txt`, `logs/i3_sha256_AFTER.txt`, byte-identical); all six match `OPUS56_I3_MACRO_PATCH_REPORT.md` §4 exactly. `find publish -name __pycache__ | wc -l` = **0** before and after.

| File | SHA-256 (before == after) |
|---|---|
| `aletheia/hypothesis_witness.py` | `1e418667bc0123a79134c0e736d47508db47fd6503451c764cfe359a401ccbeb` |
| `aletheia/claims_lock.py` | `23b2a2541ad70e55cdeb83fcd5c14d4515236265a85a9983c5b3bbf50fe4e4f2` |
| `tests/test_hypothesis_witness_i3.py` | `a153a789872182fff2a38721bbb00e612fd43419591f9d27f5f04085f13a36fc` |
| `tests/test_claims_lock_r5.py` | `b02ab934e8dbc95dfbe123f3903db15a4b72c3a2b9b7b5d37d48ecfaaa2d6f65` |
| `aletheia/cli.py` | `a1005f86f074c0f3de4bb3e240967c298f923eae1fdc68bb8f717795ef05148e` |
| `aletheia/audit_check.py` | `f2668d3a9cd72116bbdca9f3c3752e58a87a2268511b1b2af1060113d5d2feb6` |

The Round-2 harness copy used for the re-run is byte-identical to the original (`run_round2.py` SHA-256 `bae2b693…039b9f` in both trees); the original `round2_probes/` was not modified.

## 2. Part 1 — I3 gates (receipts verified; harness re-run earlier today against these exact hashes)

| Gate | Receipt | Result |
|---|---|---|
| R4 `-I -B` | `logs/r4-I_-B.log` | `Ran 368 tests`, `OK (skipped=11)`, `tests_passed: true` |
| R4 `-I -O -B` | `logs/r4-I_-O_-B.log` | `Ran 368 tests`, `OK (skipped=11)`, `tests_passed: true` |
| R4 `-I -B -W error` | `logs/r4-I_-B_-W_error.log` | `Ran 368 tests`, `OK (skipped=11)`, `tests_passed: true` |
| Round-2 23-case re-run (unmodified harness, temp copy) | `logs/round2_summary.txt`, `round2_batch{1,2}.json` | **23/23 as expected**; #23 `MacroGeneratedClaim` flipped PASS → **REFUSED `I3_WITNESS_MISSING`** |
| #23 at CLI layer, `lean` mode | `logs/cli_r2_23_generate lean.log`, `cli_r2_23_verify lean.log`, `cli_r2_23_audit_check lean.log` | all **FAIL** `I3_WITNESS_MISSING` (generate, verify, audit-check) |
| #23 at CLI layer, `source` mode | `logs/cli_r2_23_generate source.log` | **FAIL** `I3_UNDECIDED` (fails closed) |
| Round-3 probe `R3_PrivateMacroVacuous` | `logs/r3_probes.log` | REFUSED `I3_WITNESS_MISSING` (expected) |
| Round-3 probe `R3_ElabAddDeclVacuous` | `logs/r3_probes.log` | REFUSED `I3_WITNESS_MISSING` (expected) |
| Round-3 probe `R3_SpoofEq1` (`fake.eq_1`) | `logs/r3_probes.log` | REFUSED `I3_WITNESS_MISSING` (expected) |
| Round-3 probe `R3_UnusedStepSorry` | `logs/r3_probes.log` | REFUSED `SORRY` + `I3_WITNESS_MISSING` (expected) |
| Round-3 probe `R3_HonestWitnessedMacro` | `logs/r3_probes.log` | **PASS**, pinned in `compiled_claims` with statement hash (expected) |
| `planted-faults` `source` | `logs/planted_faults_source.json` | status PASS, **21/21** caught, controls accepted |
| `planted-faults` `lean` | `logs/planted_faults_lean.json` | status PASS, **22/22** caught, controls accepted |

Round-3 summary line: `SUMMARY: 5 cases, 5 OK, mismatches: []`.

## 3. Part 2 — SOP-25 × SOP-27 recursive Why-Peel & T1–T4 sieve

Full report: **`SOP27_WHY_PEEL_I3_MACRO_CLOSED.md`** (same directory). Summary:

- **MacroGeneratedClaim root cause (peeled):** I3 took claims from source-text tokenization; macro output lives only in the compiled `.olean`. The patch makes `lean` mode walk every constant of the audited modules (`env.header.moduleData`), so macro/`elab`/`addDecl`/`private`/name-spoofed propositions are judged as claims with witnesses, axiom bounds, and lock pinning (`compiled_claims`, `I3_UNSCANNED_CLAIM`); probe truncation fails closed (`I3_PROBE_FAILED`). **Certified: class closed within audited modules** (T3, closed) — verified this round at Python API and CLI (`generate`/`verify`/`audit-check`), both modes.
- **Planted `a._proof_1` step limit (§5):** reproduced this round (`logs/limit_repro_*.log` — planted vacuous step referenced by `theorem a` passes; the honest `omega` dead-branch `theorem b` in the same file compiles to the same shape). Sieve result: **T4 true kernel-representation bedrock, bounded** — in the compiled environment planted and legitimate dead-branch steps are indistinguishable, and "is this step a result" is Rice-undecidable intent. Producer-flagging (`elab`/`addDecl`) and source-span provenance were examined and honestly rejected as closures (a macro emits identical shapes; positions say where, not intent). Bounds: unused steps refused (`R3_UnusedStepSorry`), `SORRY`/`NONSTANDARD_AXIOM` on every constant, `leanchecker --fresh` replay, and the standing rule never to cite `._proof_N` as a result. Kernel soundness is not affected (the vacuous step is ex-falso true).
- **Unsigned-lock CI-flag limit:** **T2+T3 policy gap**, not bedrock — CI must pass `--satisfiable-hypotheses lean` from an author-uneditable workflow.

## 4. Part 3 — EntropicMadelung independent certification (all gates re-executed by this auditor)

Copy in `reaudit_hy4_r3/pr101_indep_audit/` verified byte-identical to `lean4_pr101/` sources (Lean 4.36.0, `warningAsError = true`). `sha256sum -c SHA256SUMS` in `lean4_pr101/`: **25/25 OK, RC=0**, before and after all runs (`logs/pr101_sha256sums_AFTER.txt`) — the original tree is unmodified.

| Gate (all wrapped in host guard, fresh clean build) | Receipt | Result |
|---|---|---|
| `lake build --wfail` from deleted `.lake` | `logs/pr101_lake_build_r3.log/.rc` | **RC=0**, 28 jobs, **0 warnings, 0 `sorry`** |
| `lake env leanchecker --fresh EntropicMadelung` | `logs/pr101_leanchecker_r3.log/.rc` | **RC=0** (silent success) |
| Independent axiom scan, all 315 theorems (`#print axioms` via guarded `lake env lean`) | `logs/pr101_axiom_scan_r3.txt` | **315/315 measured, 0 `sorryAx`, 0 custom axioms**, identical to `receipts/axioms.tsv`; main 153 = **87 `[]` / 2 `[propext]` / 64 three-standard**; witnesses 162 = **1 `[]` / 7 `[propext]` / 154 three-standard** — exact match with `OPUS56_LEAN4_PR101_REPORT.md` |
| `claims-lock generate --axioms --satisfiable-hypotheses lean` (fresh lock) | `logs/pr101_generate_r3.log/.rc` | **RC=0, PASS**; regenerated lock SHA-256 `000efea56ce17dab07b54ff883870a29d931ebba3dbef9019d7ce48d28bbc172` — **byte-identical to `CLAIMS_LOCK.json`** |
| `claims-lock verify --axioms --satisfiable-hypotheses lean` | `logs/pr101_verify_r3.log/.rc`, `pr101_verify_r3.json` | **RC=0, PASS**; 382/382 claims, 370/370 axioms, `root_sha256 62f0ac82…5216d`; I3: **153 claims, 152 witnessed + 1 without premises, 13 inner premise lists witnessed, 0 failures**; policy `lean` enforced; **469 auxiliary compiler-made constants recognised, 0 reported as claims (0 false positives)** |
| `audit-check --claims-lock CLAIMS_LOCK.json --satisfiable-hypotheses lean` | `logs/pr101_audit_check_r3.log/.rc` | **RC=0, PASS**, every finding counter 0 |
| Spot-check of key theorem statements in `.lean` source | direct reading (this audit) | `repaired_entry_zero` (OnShell hypothesis, entry-wise conclusion), `pole_product_neg` (`0≤x`, `0≤y`, `0<y+4u`, `β≠0` → product < 0), `nonneg_dichotomy` (genuine disjunction), `degenerate_inner_ge_three` (HorizonProfile + nonvanishing + vanishing slope → `3≤m`), `mori_zwanzig` (`P+Q=1` identity), `pythagoras` (weighted block-average identity) — all **faithful, non-vacuous, no hidden trivializing hypotheses** |

## 5. Cleanup and disk

All 33 temporary `.lake` build directories inside `reaudit_hy4_r3/` (including `pr101_indep_audit/.lake`, `r3_probes/*/.lake`, `round2_probes_copy/work/*/.lake`, `limit_repro/.lake`, `planted_fixture/.lake`) were **deleted after all receipts, axiom tallies, and lock hashes were recorded**; scripts, logs, JSON receipts, and reports were kept. `find reaudit_hy4_r3 -name .lake | wc -l` = **0**. `df -h /home`: `952G total, 918G used, 26G available (98%)`.

## Final statement

Every gate in Parts 1, 2, and 3 passes on executed receipts: the I3 macro-closed patch is byte-proven read-only, refuses all 23 Round-2 vectors (including the flipped `MacroGeneratedClaim` at every layer) and all 5 fresh Round-3 adversarial probes while passing the honest witnessed macro, kills 21/21 + 22/22 planted faults, and passes R4 3/3 (368 tests each mode); the SOP-27 why-peel certifies the generated-claim class closed within audited modules and honestly tiers the two residual limits (planted proof steps: T4 bounded; unsigned lock: T2/T3 policy); and `EntropicMadelung` is independently certified from a clean build — `lake build --wfail` RC=0 with 0 warnings, `leanchecker --fresh` RC=0, 315/315 theorems with 0 `sorryAx` and 0 custom axioms in the exact reported distribution, macro-closed I3 verify/audit-check RC=0 PASS with a byte-identical regenerated lock (`000efea5…`), 0 false positives across 469 compiler-made constants, and faithful non-vacuous key theorem statements.
