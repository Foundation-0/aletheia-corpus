# Blinded External Audit Report — `Foundation-0/wc-opti` Round 05 (`experiments/round_05_sigma_quarter_selector/`, R3)

- **Target:** `Foundation-0/wc-opti@7d388dc28e32639b7cc6850ea420f6f829b9086b` (`experiments/round_05_sigma_quarter_selector/`, `README.md`, `experiments/INDEX.md`; `isPrivate=true` verified via `gh repo view`; R1 ancestor `711ccc1eb5df`, R2 ancestor `f1cd2ba34d5a`, plan ancestor `2c7a0dccd9e6`; `DIFF_IMMUTABLE=0` across `experiments/round_01..04/`, `PREREGISTRATION.md`, and `round5_modal_raw.json` for `711ccc1eb5df..7d388dc28e32639b7cc6850ea420f6f829b9086b`; `0` diff lines on `PREREGISTRATION.md` across `2c7a0dccd9e6..7d388dc28e32639b7cc6850ea420f6f829b9086b`).
- **Audit Round:** `R3` (3rd-Architecture Cross-Family Blinded External Verification, `SOP-11` / `SOP-11b` / strict `H4` non-Claude ML/quantization/kernel domain, CPU-only / `0` local GPU launches).
- **Timestamp (UTC):** `2026-12-03T21:08Z`
- **External Auditor Lane Selection & Provenance:**
  - **Architecture Convergence:** 3rd distinct model family across rounds — R1 `commandcode` / `deepseek-v4-pro` -> R2 `qwen` / `qwen4-max` -> **R3 `hermes` / `tencent/hy4`** (`0` Claude anywhere per `H4`).
  - **Clearance & Cost:** Per PI explicit competition-repo clearance (`2026-12-03 14:44 CST`), routed via **`hermes` (`v0.23.4`, Nous Portal flat-rate `Hermes Plus` subscription, `$0.00` cloud credits) running `tencent/hy4`** (`HERMES_IGNORE_RULES=1`) over an isolated `chmod -R a-w` snapshot containing strictly `README.md`, `experiments/INDEX.md`, and `experiments/round_05_sigma_quarter_selector/`.
  - **Invocation & Telemetry:** `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 HERMES_IGNORE_RULES=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --read-only --scope systems --cwd $HOME/.cache/aletheia-snaps/wc_opti_r05_audit/r3 --prompt $HOME/.cache/aletheia-snaps/wc_opti_r05_audit/PROMPT_R3.md --log $HOME/.cache/aletheia-snaps/wc_opti_r05_audit/EXT_R3.log --timeout 900` (`rc=0`, `elapsed=560.6s`, `session_id=local-f74c72ddd9e0d1f634e31cfefb2e7ca760778a88ec5519c7292a7078526ee2d0`, `homing=ORBITING p_fail=0.16 score=+0.67 (0.5ms)`; `prompt_lines=44`, `prompt_bytes=6136`, `prompt_sha256=30ffff3225dd22c919a677ff2b90aea05b5b94565375244e02f1963d156c679a` [`BLINDNESS_CLEAN=1`, `0` model/vendor/tier/CLI names, `0` host paths, `0` internal IDs, `audit-check --safety-scan --include-host-hygiene` `0` findings]; `raw_log_lines=36`, `raw_log_bytes=7150`, `raw_log_sha256=bcf04a7725a10e9e40049cc1182740cfb3544221b2c373a877e501b501aad450`; archived critique `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_OPTI_R05_R3.md` [`audit-check --safety-scan --include-host-hygiene` `PASS` `0` findings]; `POST_RUN_PARITY_RC=0`, snapshot cleaned + `rmdir` -> **`SNAP_GONE=1`**, repo `PYCACHE=0`).
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 5`**; `3`-architecture convergence achieved; eligible for `[BLINDED PASS]` sign-off comment on `Foundation-0/wc-opti#2`).
  - Blinded external CLI (`hermes` / `tencent/hy4`) independently returned **`VERDICT: PASS`** (`COUNTS: P0=0 | P1=0 | P2=5`), confirming full closure of `R2 P1-1` (`README.md:41` & `experiments/INDEX.md:5` `-7.8%..-44.2% all-27; D^*+U_64 -12.4%..-44.2%` plus fail-closed `verify.py` & `test_round5.py` enforcement) and `P2-1/2/3/4/6/8/10` with zero regressions across Arm A, Arm B, Arm C, frozen JSON, or documentation.
  - Independent verification re-executed all deterministic gates (`3x -I -B` bit-identical parity across `verify.py`, `verify.py --test --require-top-docs` `50/50`, `verify.py --test` `50/50`, and `test_round5.py`; `235/235` `aletheia mutate` `100.0%`; `31` `pytest` passed; `audit-check` `0` findings; `--cpu-selftest` `PASS`; `round_01..04` regression `5/5 PASS`; raw telemetry cross-checks) and directly verified all `5` external non-blocking `P2` observations on disk.

---

## 1. Audited Target SHA-256 Manifest (`Foundation-0/wc-opti@7d388dc28e32`)

| File (`Foundation-0/wc-opti@7d388dc28e32`) | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `README.md` | 90 | 11,677 | `f9817284b83a837b5ae8613e7b7bc247326d9a056f3f080fe22e0cbd430a8adb` |
| `experiments/INDEX.md` | 14 | 7,767 | `93554987abb525353757aff13b7b0573b1070853eefe137c34b36a1e7a0b5ff5` |
| `experiments/round_05_sigma_quarter_selector/PREREGISTRATION.md` | 108 | 15,536 | `11ca81691611acaa30969982c27b6897b28960924d1f631cbf149492c83289ad` |
| `experiments/round_05_sigma_quarter_selector/REPORT.md` | 164 | 22,909 | `9040aab7b86792425a06f14a0b7c14a45a724c59bbc5cee93016915413fbd9e4` |
| `experiments/round_05_sigma_quarter_selector/modal_round5_h200.py` | 2,216 | 119,452 | `3e5fbce922a12ae748e42f0eb386ec2b49f5d301709d3f07ce9c95b7ca0cd6f7` |
| `experiments/round_05_sigma_quarter_selector/round5_modal_raw.json` | 18,257 | 699,987 | `e7ecaba5daa11f507b2b15442508f7fb4d8a48907141f4aa29d38b2c31f93727` |
| `experiments/round_05_sigma_quarter_selector/results.json` | 1,257 | 43,899 | `bb53f3119583f570afe1ec468867931577dc472ed728117951c1045c15266fba` |
| `experiments/round_05_sigma_quarter_selector/verify.py` | 1,653 | 86,619 | `8d6e61726d8590b61de8d8ddc812a2fbb8543cdcf925dc8ddd638f6047681d24` |
| `experiments/round_05_sigma_quarter_selector/test_round5.py` | 718 | 43,551 | `889d38c69524709439cc239fced68bfd97fdcba55a5141180bc4e86859d0269a` |
| **Snapshot & History Hygiene:** `POST_RUN_PARITY_RC=0`, `SNAP_GONE=1`, `DIFF_IMMUTABLE=0` | 24,477 | 1,051,397 | `PREREGISTRATION.md` (`2c7a0dc..7d388dc`) = `0` diff lines |

---

## 2. Independent Deterministic Verification Receipts (CPU-Only)

All local checks ran under `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` with single-thread BLAS (`OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`) and `0` local GPU launches:

- **`3x -I -B` Stdout Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, via `$HOME/.venvs/aletheia-gpu/bin/python3`; `wall_s`/`max_rss_kb` telemetry emitted on `stderr`):**
  - `verify.py`: **PASS (`3/3` BIT-IDENTICAL)** (`stdout=847 B`, `sha256=5ac14821c07b936f34db89d011c6f72b9a007e23e39c60a0814dce3d022ffe39`, `wall=0.110/0.235/0.110 s`, `RC=0/0/0`).
  - `verify.py --test --require-top-docs` (`50/50` R5 controls): **PASS (`3/3` BIT-IDENTICAL)** (`stdout=2054 B`, `sha256=e06b6245eb5c585639697894d8bd839e23b6a4573f459c80629ad8078d95febd`, `wall=1.022/1.186/1.019 s`, `RC=0/0/0`).
  - `verify.py --test` (`50/50` R5 controls): **PASS (`3/3` BIT-IDENTICAL)** (`stdout=2054 B`, `sha256=e06b6245eb5c585639697894d8bd839e23b6a4573f459c80629ad8078d95febd`, `wall=1.074/1.153/1.031 s`, `RC=0/0/0`).
  - `test_round5.py` (`9` unittest cases): **PASS (`3/3` BIT-IDENTICAL)** (`stdout=63 B`, `sha256=34d05fc010c85127ce7a511f72926716eb30b4b04d0696c25b8291f41f5aabe2`, `wall=6.310/5.867/6.117 s`, `RC=0/0/0`).
  - Pure stdlib `/usr/bin/python3 -I -B experiments/round_05_sigma_quarter_selector/verify.py --test --require-top-docs`: **PASS (`RC=0`, `r5_controls_passed=50`, `4/7 PROMOTE`)**.
- **`aletheia mutate` (`verify.py`, `--work-root $HOME/Projects/wc-opti --test-cmd "$HOME/.venvs/aletheia-gpu/bin/python3 -I -B experiments/round_05_sigma_quarter_selector/test_round5.py" --workers 8 --timeout 30 --max-mutants 0 --json`):**
  - **PASS (`235/235` killed, `100.0%`, `0` survived, `null_mutant=passed`, `truncated=false`)**.
- **`pytest -p no:cacheprovider -q experiments/round_05_sigma_quarter_selector/test_round5.py tests`:** **PASS (`31 passed in 10.76s`)**.
- **`aletheia audit-check` (`--safety-scan --include-host-hygiene`):**
  - `experiments/round_05_sigma_quarter_selector` (`--strict-ancestors --prereg-check --plan-commit 2c7a0dccd9e6 --data-commit 7d388dc28e32 --scripts verify.py test_round5.py`): **PASS (`status=PASS`, `0` findings)**: `files_scanned=7`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `prereg_check.passed=true`, `ancestor_permissions.passed=true`, `safety_scan.clean=true`, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`.
  - `README.md` & `experiments/INDEX.md`: **PASS (`status=PASS`, `0` findings each)**.
- **Supporting Checks (`0` GPU):**
  - `modal_round5_h200.py --cpu-selftest`: **PASS (`status="PASS"`, `local_gpu_used=false`, `bf16_ortho_errors={h16:0.0, had163:0.0, u64:0.0, gsr64:0.01944521}`, `kronecker_max_abs_err=1.192e-06`, `linear_moment_diff=0`, `quadratic_moment_diff=0`, `mock_nvml_sample_count=41`, `mock_nvml_complete=true`, `wall_s=2.121`)**.
  - `scripts/check_submission_readiness.py --repo .`: **PASS (`status=PASS`, `files=132`, `total_bytes=3860124`, `manifests=2`, `errors=0`)**.
  - Regression: `round_01..04/verify.py` + `round_04/test_round4.py` (**`5/5 PASS`**); `PYCACHE=0`.
- **Independent Raw JSON Cross-Check (`round5_modal_raw.json`):**
  - Arm A: `D^* > S14` **`27/27`**; all-27 `d_star_*` vs `id` **`-7.79%..-44.16%`** (weakest `qwen3_14b/int4_g64/id`: `0.074841` vs `0.081167`); `d_star_u64` vs `id` **`-12.45%..-44.16%`** (weakest `qwen3_14b/nvfp4_g16`: `0.056079` vs `0.064050`); `s12_u64 > s14_u64` overshoot **`9/9`**; `R5` wrong-inv `0.685121..0.763662` L2 / `2.518836..3.396915` dB; `d_star_u64 < d_star_id < d_star_had163` on `NVFP4_g16` across `3/3` models (`G2` honest `FALSIFIED`).
  - Arm B: `189/189` wins vs `Id`, `171/189` wins vs `S14+U_64`, `174/189 (92.1%)` oracle agreement, `8/8` non-degenerate shuffled-null degrade (`min_shuf_margin=0.000047`), `L2_gate_proj NVFP4_g16` `43.623605 dB` (`+5.769984 dB` vs `S14+U_64`, `+5.909020 dB` vs `Id`).
  - Arm C: `32/32` NVML records complete (`poll_ok+poll_fail==sample_count`, `thr_ok+thr_fail==sample_count`, `poll_fail==0`, `thr_fail==0`, `10/32` FP32 `SW_POWER_CAP=0x4`, `0/16` BF16 throttled).

---

## 3. R2 Remediation Closure Verification (`AUDIT_WC_OPTI_R05_R2.md`)

| R2 Item | R3 Status | Verified Evidence (`7d388dc28e32`) |
|---|---|---|
| **`R2 P1-1`** (`README.md:41` & `experiments/INDEX.md:5` unqualified `27/27 -12.4%..-44.2%`) | **CLOSED** | Both `README.md:41` and `experiments/INDEX.md:5` now state `27/27 (-7.8%..-44.2% all-27; D^*+U_64 -12.4%..-44.2%)`; `verify.py:1289-1298,1366-1375` requires both exact qualified strings (`INDEX_UNQUALIFIED_RANGE`, `README_UNQUALIFIED_RANGE`), verified by `test_round5.py:661-667,685-691` and `R5-45..50`. |
| **`R2 P2-1`** (Provenance / HF-ID / shape / REPORT HW) | **CLOSED** | `verify.py:36-49,258,262-263,308,311-313,322-336,1207-1214` enforces `run_id`, `container_image`, `EXPECTED_HARDWARE`, `EXPECTED_HF_IDS`, per-model counts/wall, projection `shape`, and `REPORT.md:3` hardware prose (`BAD_HF_ID`, `BAD_PROJ_SHAPE`, `PROSE_HW_*`). |
| **`R2 P2-2`** (NVML `poll_ok`/`thr_ok` sample-sum) | **CLOSED** | `verify.py:209,212` enforces `poll_ok == sample_count` (`NVML_POLL_SUM`) and `thr_ok == sample_count` (`NVML_THR_SUM`), covered by `R5-40..44`. |
| **`R2 P2-3`** (Raw Arm B diagnostics & primary perm) | **CLOSED** | `verify.py:238-247,434-435,445-490` verifies `ties_vs_*`, `losses_vs_*`, `wins_vs_d_star_u64`, `selected_op_counts`, `primary_perm_map`, and `primary_perm_mean_eval_rel_out_l2` (`ARM_B_OP_COUNTS`, `ARM_B_PRIM_PERM_L2`). |
| **`R2 P2-4/6/8`** (Seed, timing regimes, cross-round prose) | **CLOSED** | `REPORT.md:18,84` explicitly discloses the `model_idx*100 + q_idx*10` seed + 1-step rotation (`min margin 0.000047`), single-call CUDA-event vs 128-call pipelined NVML amortization, and like-for-like BF16-IO (`0.018466`) vs `ieee` (`1.91e-6`). |
| **`R2 P2-10`** (`modal_round5_h200.py` runner tests & `R5` controls) | **CLOSED** | `test_round5.py:636-648` exercises `build_rotation_ops_np()` & `SteadyNvmlMonitor`, `README.md:73` & `REPORT.md:163` include `--cpu-selftest`, and `verify.py` expands standalone R5 controls to `44` (`50` in-repo). |

---

## 4. R3 Audit Findings (`P0: 0 | P1: 0 | P2: 5`)

### `[P0]` Critical — None

Zero fabricated metrics, zero eval leakage, zero math/kernel correctness defects, zero silent preregistration or kill-gate waivers, zero diff on `PREREGISTRATION.md` / `round_01..04/` / `round5_modal_raw.json`, and zero secret/path/weight leaks.

### `[P1]` Significant — None

Zero misleading claims, zero unqualified range misattributions, zero material cross-doc/raw discrepancies, and zero missing material verification guards.

### `[P2]` Minor / Non-Blocking Hardening (`5` Observations Verified on Disk)

1. **`P2-1` (Frozen Preregistration R5 Erratum — `PREREGISTRATION.md:62` vs `modal_round5_h200.py:621`; `REPORT.md:38`):** Locked `PREREGISTRATION.md:62` says `"applies U_64 instead of U_64^T as inverse"`, whereas `modal_round5_h200.py:621` correctly sets `inv_m = u64_t if wrong_inv else u64_f32` (since valid `d_star_u64` reconstructs with `U_64`). Cosmetic only; explicitly disclosed at `REPORT.md:38`.
2. **`P2-2` (Shuffled-Null Seed / Primary-Perm Shorthand — `PREREGISTRATION.md:70` vs `modal_round5_h200.py:811,816-823` & `verify.py:440`):** Preregistration shorthand `"seed = 20260501 + cell_idx"` + `"primary deterministic permutation"` corresponds to `20260501 + model_idx*100 + q_idx*10` where `p_i == 0` is the primary draw. Deterministic, disclosed at `REPORT.md:84`, and `8/8` non-degenerate cells degrade (`min margin = 0.000047`).
3. **`P2-3` (Summary-Only NVML & Nominal `141 GiB` vs Measured `139.81 GiB` — `verify.py:198-204`; `PREREGISTRATION.md:15` vs `round5_modal_raw.json:9`):** Disclosed summary-only NVML trapezoidal telemetry (`REPORT.md:118`, `verify.py:198-204`) and nominal H200 spec (`141 GiB`) vs CUDA-reported `139.81 GiB` (`REPORT.md:3`).
4. **`P2-4` (Post-Run Runner Hygiene Diff vs Frozen Raw JSON — `REPORT.md:119`; `modal_round5_h200.py:1487,1501,1530`; `test_round5.py:645-648`):** Pre-allocated unfused `out=` buffers and unrounded `exact_sp` geomeans were added for future runs while preserving frozen `round5_modal_raw.json` (`< 1e-4` diff, disclosed at `REPORT.md:119`; `test_round5.py:645-648` checks source presence via `assertIn`).
5. **`P2-5` (Non-Blocking Verifier Type/Label Hardening — `verify.py:480-492,765,1225-1230,1325-1326`; `round5_modal_raw.json:16940`):** `verify.py:1225-1230` and `1325-1326` check numeric substring presence in `REPORT.md:15` and `INDEX.md:14` (unlike exact parenthetical checks on `INDEX.md:5` and `README.md:41`), `verify.py:480-492,765` uses `==` rather than `_is_int` on `ties_vs_*`/`losses_vs_*`/`n_distinct_selected_ops`/`promoted_count`, and `arm_c.parity.check_shape` (`[512, 1024]`) has no explicit shape guard. All current values and documents are exact and protected end-to-end by `raw_sha256` + `results.json` canonical SHA-256 + `REPORT.md` parity.

---

## 5. Final Sign-Off Decision

- **Verdict:** **`PASS`** (`P0 = 0 | P1 = 0 | P2 = 5`), achieving **3-architecture external convergence** across R1 (`commandcode` / `deepseek-v4-pro`), R2 (`qwen` / `qwen4-max`), and R3 (`hermes` / `tencent/hy4`).
- **Authorized Action:** Post `[BLINDED PASS]` sign-off comment on `Foundation-0/wc-opti#2` referencing commit `7d388dc28e32`, 3-architecture R1/R2/R3 convergence, `235/235` `aletheia mutate`, `50/50` R5 negative controls, `DIFF_IMMUTABLE=0`, and this report's SHA-256.
