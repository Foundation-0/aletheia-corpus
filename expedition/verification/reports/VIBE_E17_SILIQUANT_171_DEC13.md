# Blinded Adversarial Audit Report — `Moissanite-Labs/siliquant#171` (`VIBE-E17`)

- **Target PR:** `Moissanite-Labs/siliquant#171` (`feat/goedel-prover-v2-8b-rem-pcwsc`, `studies/goedel-prover-v2-8b-rem-pcwsc/`)
- **Audited Commit:** `82347b3061cd3faeddd8ae75a9dc2cef6d29e0d8` (`state=OPEN`, `23` added files)
- **Audit Date (UTC):** `2026-12-13`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, 0 bash, 100% blinded prompt with 0 model/vendor/tier/CLI/internal-ID hints; `5` steps, `rc=0`, elapsed `1m59s`, `264,398` tokens)
- **Snapshot Lifecycle:** Extracted exact `82347b3061cd3faeddd8ae75a9dc2cef6d29e0d8` tree + `PR_DIFF.patch` into `$HOME/.cache/aletheia-snaps/sq171_audit/` (`chmod -R a-w`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`); completely deleted (`chmod -R u+w`, `rm -rf`, `rmdir`) post-verdict.
- **Live GitHub CI (`gh pr checks 171 --repo Moissanite-Labs/siliquant`):** **12/12 PASS** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — including `Verify Goedel-Prover-V2-8B REM + PC-WSC+DRQ Study` (`14s`), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `CI/cpu-parity-and-hygiene` (`3` jobs), `site hub check/hub-check` (`6s`), and sibling verifiers.

---

## 1. Verdict & Blockers

- **VERDICT:** **`PASS_WITH_NITS`** (`0` blockers; all quantitative claims, `2,400` Lean `4.36.0` + `leanchecker --fresh` gradings, `0` accepted axiom violations, subset monotonicity, KLD/loop cliffs, budget accounting, and `13/13` mutant kills verified against sealed receipts; `1` minor `0.01 pp` Wilson CI rounding drift at `STUDY.md:35` + `4` informational observations).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU, `CUDA_VISIBLE_DEVICES=""`)

Executed on a clean writable checkout of commit `82347b3061cd3faeddd8ae75a9dc2cef6d29e0d8` (`check.sh`, gates 1–5):
- **`[1/5]` AST zero bare `assert`s:** `5/5` Python files (`grade_lean_candidates.py`, `run_d0_preflight.py`, `run_d1_d2_goedel_rem_pcwsc.py`, `test_mutants.py`, `verify_goedel_rem_pcwsc_receipts.py`) parsed cleanly with `0` bare `assert` statements (`AST_ZERO_BARE_ASSERTS_OK`).
- **`[2/5]` `SHA256SUMS` integrity:** `20/20` entries `OK` (`STUDY.md`, `check.sh`, `preregistration.json`, `5` Python files, `12` receipt JSONs; `.gitignore` and `SHA256SUMS` excluded by design).
- **`[3/5]` 3-mode isolated grader & verifier byte-parity:** `grade_lean_candidates.py --selftest` and `verify_goedel_rem_pcwsc_receipts.py` produced byte-identical outputs across `-I -B`, `-I -O -B`, and `-I -B -W error` (`VERIFIER_3MODE_BYTE_PARITY_OK`). Optional Torch `--cpu-selftest` (`[3b/5]`) was skipped in system Python without Torch (`CUDA_VISIBLE_DEVICES=""`).
- **`[4/5]` 3-mode adversarial mutation suite (`test_mutants.py`):** **`13/13` mutants killed (`100.0%`, `status=PASS`)** — `10/10` receipt-tamper mutants (`M01`–`M10`, resealed where applicable and catching `P1c`, seal mismatch, arm summary drift, axiom violation, partition drift, REM orthogonality leak, FWHT parity, budget cap, pack self-check, and D0 chain break) + `3/3` AST grader mutants (`M11`–`M13`) — byte-identical across `-I -B`, `-I -O -B`, and `-I -B -W error` (`MUTANT_SUITE_3MODE_100PCT_KILLED_OK`).
- **`[5/5]` Artifact & hygiene scan:** `0` `__pycache__`/`.pyc`, `0` model weights (`WEIGHTS=0`, enforced by `.gitignore` and gate 5), `0` internal tracking IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), `0` `[REDACTED_SECRET:unix_home_path]` or `[REDACTED_SECRET:macos_users_path]` host paths, `0` AI/vendor/CLI attribution leaks, `0` `WC_PRIV`/secret leaks (`ALL_5_GATES_PASS`).

---

## 3. Nits & Observations (Blinded Reviewer + Independent Cross-Check)

| Severity | Source | Location | Finding & Exact Evidence |
| :---: | :---: | :--- | :--- |
| **minor** | Blinded + Mech | `STUDY.md:35` | **Wilson 95% CI lower-bound rounding drift:** `STUDY.md:35` reports `Arm5` `Pass@4` (`11/80`) Wilson 95% CI as **`[7.86%, 22.97%]`**, whereas exact calculation (`verify_goedel_rem_pcwsc_receipts.py:73-80`, `z = 1.959963984540054`) yields **`(0.078547, 0.229671)`** (`[7.8547%, 22.9671%]`), which rounds to **`[7.85%, 22.97%]`** (`+0.01 pp` double-rounding drift on the lower bound). |
| **info** | Blinded + Mech | `STUDY.md:35,45-47,53` | **Theorem names not stored in sealed receipts:** `STUDY.md` names 9 gained/lost theorems (`int_nonneg_exists_nat`, `nat_ac_wz`, `z_eq_subPair`, `subNatNat_zero_succ`, `rep_negSucc`, `rep_add_common`, `nat_sub_succ_eq_of_lt_af`, `d_of_ge`, `nat_succ_ne_zero`), whereas `d1d2_lean_grade_report.json` stores `record_id` hashes and `by_module` counts. The `by_module` deltas corroborate the counts (`Arm5` vs `Arm0` Pass@1: `+1` `VehicleOperators.lean`, `+1` `IncentreCWCBridge.lean`, `+1` `WSCompilerCert.lean`), while the `record_id -> name` map lives outside the committed receipts. |
| **info** | Blinded + Mech | `STUDY.md:17` | **D0 failure split (`63 / 54`):** `d0_lean_grade_report.json` seals `exported_failures_count: 117` (`92 + 25`) and `arm_*.json` seals `fail_eval_sequences: 54`; the `63` calibration count is consistent (`117 - 54 = 63`) though not recorded as a standalone JSON field. |
| **info** | Blinded | `STUDY.md:3` | **`8.19B` parameter count:** Public model-card figure (`preregistration.json:108` records `bf16_size_gib: 15.26`); consistent external metadata. |
| **info** | Blinded | `.github/workflows/goedel-prover-v2-8b-rem-pcwsc-ci.yml:43-44` | Workflow invokes `site/build_hub.py --check` and `site/test_build_hub.py` at repo root outside the PR diff; verified passing (`site hub check/hub-check`, `6s`) in live GitHub CI. |

*(Note: Running `test_mutants.py` directly on a `chmod -R a-w` snapshot raises `PermissionError` in `M01_flip_p1c` because `shutil.copytree` preserves read-only mode on the temp copy; on a standard writable checkout, `check.sh` passes `5/5` gates.)*

---

## 4. Digit-by-Digit Parity (`STUDY.md` vs Sealed Receipts)

| `STUDY.md` Line | Reported Value / Claim | Sealed Receipt Source & Exact Value | Status |
| :---: | :--- | :--- | :---: |
| `3` | `2,400` proofs graded; `0` accepted axiom violations | `d0_lean_grade_report.json` (`160`) + `d1d2_lean_grade_report.json` (`2240`) = `2400`; `total_axiom_violations: 0` in both | **MATCH** |
| `3` | rev `dfd02e6271a58375dfbf3ece0175277cf6b6a89a` | `preregistration.json:114` & `d0_preflight_meta.json` `model_revision` | **MATCH** |
| `3, 35` | `Arm5` KLD `0.014879` vs RTN `0.047309`, `3.18x` | `arm_Arm5...json` (`0.014879`) vs `arm_Arm4...json` (`0.047309`); `0.047309/0.014879 = 3.17958` | **MATCH** |
| `3, 35` | `Arm5` `Pass@1` `9/80` vs `6/80` (`3` gained, `0` lost); McNemar `b_only=3, a_only=0, p=0.25`; Wilson `[6.03%, 20.02%]` | `d1d2_lean_grade_report.json`: `Arm5` `9/80` (`0.1125`), `Arm0` `6/80` (`0.075`), `Arm0 ⊂ Arm5` (`+3/-0` IDs); Wilson `(0.060327, 0.200182)` | **MATCH** |
| `3, 45-47` | `Arm3 ⊂ Arm2 ⊂ Arm1 ⊂ Arm0` (`10/80 -> 8/80 -> 6/80 -> 5/80`, `-2.50/-5.00/-6.25 pp`, `-50.0%` rel) | `d1d2_lean_grade_report.json` `solved_record_ids`: `5 ⊂ 6 ⊂ 8 ⊂ 10` (`-2`, `-2`, `-1` strict subsets) | **MATCH** |
| `7` | `preregistration.json` SHA `019be2b9...02b15e6b` | `SHA256SUMS:3`, `d0_preflight_meta.json`, `stage_d1d2_gpu_diagnostics.json` | **MATCH** |
| `9` | `128` cal proofs, `g=128`, `<=3` DRQ rounds, `117` rejections (`7a68708b617f154c`), `rank k=64` | `preregistration.json:48,90,95,103`; `d0_lean_grade_report.json` `exported_failures_count: 117`, `exported_failures_sha256` | **MATCH** |
| `13-17` | `a10g-large`, `1187 s`, `$0.4946`, `2.7x` (`15%` floor); `mode_direct` `10/32` (`31.25%`), `13/32` (`40.625%`), `36/128`; `mode_think` `7/32` (`21.875%`), `7/32`; `92 + 25 = 117` | `d0_preflight_meta.json`, `d0_lean_grade_report.json` (`0.40625/0.15 = 2.7083`, `compiler_rejected_count: 92, 25`) | **MATCH** |
| `21` | `2,240` test proofs; `1` disallowed-axiom in `Arm5`, `1` in `Arm5b` rejected | `7 × 320 = 2240`; `d1d2` `error_code_counts`: `Arm5` & `Arm5b` each `ERR_DISALLOWED_AXIOM: 1`, `total_axiom_violations: 0` | **MATCH** |
| `25-31` | 7-arm table (`PPL`, `KLD`, `FailAmp`, `AdvAmp`, `Pass@1`, `Pass@4`, `Verified`, `Loops`, `Mathlib`) | All 7 × 9 data cells match `arm_*.json` (`test_proof_ppl`, `test_proof_kld_vs_bf16`, `fail_amp_gain`, `adv_amp_prenorm`) and `d1d2_lean_grade_report.json` | **MATCH** |
| `35` | `Arm5` `Pass@4` `11/80` (`13.75%`), Wilson `[7.86%, 22.97%]`, `110%` retention, `+3/-2`, loops `-26.7%` (`15->11`), `-35.3%` (`17->11`), `+1.25 pp` vs RTN | `wilson_ci_95(11,80) = (0.078547, 0.229671)` = **`[7.85%, 22.97%]`**; all other numbers match (`0.1375/0.125 = 110%`, `4/15 = 26.67%`, `6/17 = 35.29%`) | **DRIFT (CI lower bound)** |
| `39` | 3-GPU `min_k_eff=64`, leaks `4.26e-8`/`4.21e-8`/`3.73e-8`, `mean_perp_frac=0.1749`, `mean_rem_tr64=0.4819..0.4820`, prefix `2c61ac330d12487d` | `stage_d1d2_gpu_diagnostics.json` `rem_subspace_summary` & `weights_sha256_before_prefix` | **MATCH** |
| `41` | `Arm1` `FailAmp` `1456.77` vs nulls `1495.94..1496.55` & `1491.74..1492.34`; PPL `4.0655->4.0620`; `AdvAmp` `301.36->262.47` (`-12.9%`); loops `15->13`, `9` | `arm_Arm1...json`, `stage_d1d2_gpu_diagnostics.json` `bf16_null_diagnostics_by_gpu` (exact ranges) | **MATCH** |
| `47` | `Arm3` KLD `73.9x` over `eps*`, loops `14.3x` (`15` to `214`) | `0.046184 / 0.000625 = 73.8944`; `214 / 15 = 14.2667` | **MATCH** |
| `53` | `Arm5b` KLD `0.007094`, `2.10x` below `Arm5`, `6.67x` below RTN, PPL `+0.36%` (`4.0803` vs `4.0655`), loops `15->7`, `Pass@4 == Pass@1 = 7/80`, strict subset of `Arm5`, `a_only=3, b_only=0, p=0.25` | `0.014879/0.007094 = 2.0974`; `0.047309/0.007094 = 6.6689`; `4.080291/4.065472-1 = +0.3645%`; `Arm5b` `pass_at_1_count == pass_at_k_count == 7`, `Arm5b ⊂ Arm5`, `Arm0 - Arm5b = 3`, `Arm5b - Arm0 = 0` | **MATCH** |
| `59-63` | `KG_D0`..`KG_D4` verdicts & metrics | Matches `verify_goedel_rem_pcwsc_receipts.py` `kill_gates` verbatim | **MATCH** |
| `67` | Total spend `$5.2448` vs `$5.30` cap (`$0.0552` margin); `h200` `1893 s` `$2.6292`, `a100-large` `2440 s` `$1.6944`, `l4x1` `192 MiB` OOM & `15 m` wall cap; `Arm6..8` & teardown budget-stopped | `hf_job_execution_metadata.json` (`8` jobs sum to `$5.2448`, `budget_stopped_arms`) & `stage_d1d2_gpu_diagnostics.json` (`teardown_telemetry.status = NOT_COLLECTED_BUDGET_STOP`) | **MATCH** |
