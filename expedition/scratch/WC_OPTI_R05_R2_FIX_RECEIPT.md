# `Foundation-0/wc-opti` Round 05 R2 Fix Receipt (`7d388dc28e32639b7cc6850ea420f6f829b9086b`)

- **Target Repository:** `Foundation-0/wc-opti` (`origin/main` pushed `f1cd2ba34d5a -> 7d388dc28e32639b7cc6850ea420f6f829b9086b`)
- **Audit Target Closed:** `R2 P1-1` (`AUDIT_WC_OPTI_R05_R2.md`) + low-risk `P2-1`, `P2-2`, `P2-3`, `P2-4`, `P2-6`, `P2-8`, `P2-10` hardening
- **Local GPU Policy:** `0` local GPU launches (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`)
- **Immutable Guard (`DIFF_IMMUTABLE=0`):**
  - `git diff 711ccc1eb5df -- experiments/round_01_day1_baseline experiments/round_02_modal_h200_day2_waterfall experiments/round_03_nvfp4_multitrack experiments/round_04_h4had16_bw16_nvfp4 experiments/round_05_sigma_quarter_selector/PREREGISTRATION.md experiments/round_05_sigma_quarter_selector/round5_modal_raw.json`: **`0` diff lines**
  - `git diff 2c7a0dccd9e6 -- experiments/round_05_sigma_quarter_selector/PREREGISTRATION.md`: **`0` diff lines**
  - `wc-opti#2`: Untouched (left for R3 audit `[BLINDED PASS]`)

---

## 1. Closures Applied (`5` Modified Files, `252+ / 25-`)

| Item | Closure Summary |
|---|---|
| **`R2 P1-1`** (Blocking) | Updated `README.md:41` and `experiments/INDEX.md:5` so `27/27` explicitly states `(-7.8%..-44.2% all-27; D^*+U_64 -12.4%..-44.2%)`. Hardened `verify_index_parity` and `verify_readme_parity` in `experiments/round_05_sigma_quarter_selector/verify.py` (`INDEX_UNQUALIFIED_RANGE`, `README_UNQUALIFIED_RANGE`, `"D^*+U_64"` in `summary_needles`) plus fixtures and negative controls in `test_round5.py` and `run_r5_negative_controls`. |
| **`P2-1`** (Provenance) | Enforced `EXPECTED_CONTAINER_IMAGE`, `EXPECTED_HARDWARE`, non-empty `run_id`, per-model `EXPECTED_HF_IDS`, `n_cal_prompts == 16`, `n_eval_prompts == 8`, `wall_s > 0.0`, per-projection `shape` (`[>0, >0 and % 64 == 0]`), and `REPORT.md` header hardware parity (`PROSE_HW_*`). |
| **`P2-2`** (NVML Sums) | Enforced `poll_ok == sample_count` (`NVML_POLL_SUM`) and `thr_ok == sample_count` (`NVML_THR_SUM`) alongside `poll_fail == 0` / `thr_fail == 0` across all `32/32` NVML records. |
| **`P2-3`** (Arm B Raw) | Re-derived and checked raw `ties_vs_id`, `losses_vs_id`, `ties_vs_s14_u64`, `losses_vs_s14_u64`, `wins_vs_d_star_u64` via shared `_count_wtl` helper, `selected_op_counts` (`ARM_B_OP_COUNTS`), `primary_perm_map` (`ARM_B_PRIM_PERM_MAP`), and `primary_perm_mean_eval_rel_out_l2` (`ARM_B_PRIM_PERM_L2`). |
| **`P2-4` / `P2-6` / `P2-8`** | Clarified `REPORT.md:18` (like-for-like BF16-IO `0.015526` R4 vs `0.018466` R5 and `ieee` FP32 kernel; single-call synced CUDA-event vs 128-call pipelined NVML regime on `2048x5120`) and `REPORT.md:84` (shuffled-null seed stride & identity-draw rotation disclosure). |
| **`P2-10`** (Tests & Docs) | Expanded `run_r5_negative_controls` to **`50/50` in-repo / `44/44` standalone** controls, updated `test_08` to execute `build_rotation_ops_np()` and `SteadyNvmlMonitor` mock checks, updated `README.md:71-73` with `--require-top-docs` & `modal_round5_h200.py --cpu-selftest`, and updated `REPORT.md:163`. |

---

## 2. Committed File SHA-256 Manifest (`7d388dc28e32639b7cc6850ea420f6f829b9086b`)

| File | SHA-256 |
|---|---|
| `README.md` | `f9817284b83a837b5ae8613e7b7bc247326d9a056f3f080fe22e0cbd430a8adb` |
| `experiments/INDEX.md` | `93554987abb525353757aff13b7b0573b1070853eefe137c34b36a1e7a0b5ff5` |
| `experiments/round_05_sigma_quarter_selector/REPORT.md` | `9040aab7b86792425a06f14a0b7c14a45a724c59bbc5cee93016915413fbd9e4` |
| `experiments/round_05_sigma_quarter_selector/verify.py` | `8d6e61726d8590b61de8d8ddc812a2fbb8543cdcf925dc8ddd638f6047681d24` |
| `experiments/round_05_sigma_quarter_selector/test_round5.py` | `889d38c69524709439cc239fced68bfd97fdcba55a5141180bc4e86859d0269a` |

---

## 3. Deterministic Verification Results (All Executed Post-Final-Edit, `0` GPU)

- **`3x -I -B` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify.py`: **PASS (`3/3` BIT-IDENTICAL)** (`sha256=5ac14821c07b936f34db89d011c6f72b9a007e23e39c60a0814dce3d022ffe39`)
  - `verify.py --test --require-top-docs` (`50/50` R5 controls): **PASS (`3/3` BIT-IDENTICAL)** (`sha256=e06b6245eb5c585639697894d8bd839e23b6a4573f459c80629ad8078d95febd`)
  - `verify.py --test` (`50/50` in-repo R5 controls): **PASS (`3/3` BIT-IDENTICAL)** (`sha256=e06b6245eb5c585639697894d8bd839e23b6a4573f459c80629ad8078d95febd`)
  - `test_round5.py` (`9` unittest cases): **PASS (`3/3` BIT-IDENTICAL)** (`sha256=34d05fc010c85127ce7a511f72926716eb30b4b04d0696c25b8291f41f5aabe2`)
  - Pure stdlib `/usr/bin/python3 -I -B experiments/round_05_sigma_quarter_selector/verify.py --test --require-top-docs`: **PASS (`RC=0`, bit-identical)**
- **`aletheia mutate` (`verify.py` w/ `--workers 4 --timeout 30 --max-mutants 0`):** **PASS (`235/235` killed, `100.0%`, `0` survivors, `null_mutant=passed`, `truncated=false`)**
- **`pytest -p no:cacheprovider -q experiments/round_05_sigma_quarter_selector/test_round5.py tests`:** **PASS (`31 passed in 8.66s`)**
- **`aletheia audit-check --safety-scan --include-host-hygiene`:**
  - `experiments/round_05_sigma_quarter_selector` (`--strict-ancestors --prereg-check --plan-commit 2c7a0dccd9e6 --data-commit f1cd2ba34d5a --scripts verify.py test_round5.py`): **PASS (`0` findings, `files=7`, `r4_scripts=2/2`, `crlf=0`, `pycache=0`, `leak=0`)**
  - `README.md` & `experiments/INDEX.md`: **PASS (`0` findings each)**
- **Supporting Checks:**
  - `modal_round5_h200.py --cpu-selftest`: **PASS (`status="PASS"`, `local_gpu_used=false`, `wall_s=2.11`)**
  - `scripts/check_submission_readiness.py --repo .`: **PASS (`files=132`, `total_bytes=3860124`, `manifests=2`, `errors=0`)**
  - `round_01..04/verify.py` (**`4/4` PASS**) & `round_04/test_round4.py` (**`10/10` PASS**); `PYCACHE=0`, `>10MB=0`, `git status --ignored -s` clean.
