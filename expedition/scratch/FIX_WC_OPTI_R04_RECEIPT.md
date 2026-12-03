# Closure Receipt: `fix-wc-opti-r4-r1` (`Foundation-0/wc-opti` Round 04 Audit R1 Remediation)

- **Repository:** `Foundation-0/wc-opti` (`isPrivate = true`, verified via `gh repo view`)
- **Commit:** `ec0ba764ecfa1a9c3e8c76c5e26b0d9b563c95de` (pushed cleanly `f2e79f5..ec0ba76 main -> main`)
- **Plan Ancestor Lock:** `8d0bf72f3fe740e8dca297af866443afe7fc292f` (`0` diff lines on `PREREGISTRATION.md`, `results.json` byte-identical to `$HOME/Projects/expedition/scratch/round4_modal_raw.json`, `0` diff lines on `experiments/round_01..03/`)
- **Audit Target Closed:** `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R04_R1.md` (**`3/3` P1 + `6/6` P2** closed; `0` local GPU launches)

---

## 1. Finding Closure Map (`3/3 P1` + `6/6 P2`)

| ID | Status | Remediation Summary & File Evidence |
|---|---|---|
| **P1-1** | **CLOSED** | Restored exact preregistered `triton_vs_dense_f32_max_abs <= 1e-5` (alongside `<= 2e-2` BF16 and `all_finite`) in `verify.py` (`rederive_kill_gates`), `infra/modal_round4_h200.py` (`evaluate_kill_gates`), and `test_round4.py` (`test_09`). Disclosed BOTH `G3` falsification causes (`0.8699x < 1.25x` speedup AND `triton_vs_dense_f32_max_abs = 0.015526 > 1e-5` BF16-output Triton vs FP32 dense cuBLAS) in `REPORT.md` (Table 1 `G3` ledger + Section 2.2) and `experiments/INDEX.md`, enforced by `verify_report_parity`. Added R5 negative control in `test_round4.py` proving `0.015526` independently falsifies `G3` even when speedup/ratio/GB/s pass. Frozen `results.json` preserved byte-identical (`G3` already `FALSIFIED`). |
| **P1-2** | **CLOSED** | Hardened `verify_arm_b` in `verify.py` across every derivable identity on frozen `results.json` (`c_rate == 4.0`, `0 <= max_q16_rms_diff <= 1e-12`, `sig_pow_orig == sig_pow_q16 > 0`, exact lattice key set, 5-field int `membership` incl. `n_points`, Markov/tail inequalities `frac * 1e-6 <= mean <= frac * max + (1 - frac) * 1e-6` + `max <= 1e-6 <-> frac == 0` + `1/32768` grid check, `z16_scalar` bounds, `clipped_4bit_comparison` parity & ordering, `paired_z` sign consistency). Added full sufficient-statistic emission (`paired_delta_stats` `{n, sum, sum_sq, mean, std_unbiased}`, `broken_block_count_1e6`, `rel_err_diff_sum`, `err_pow_orig/q16`) in `infra/modal_round4_h200.py` (`eval_arm_b_model` + `--cpu-selftest`) and fail-closed re-derivation (`ARM_B_SUFF_STATS`, `ARM_B_PAIRED_Z_STATS`) in `verify.py` + R5 tests in `test_round4.py`. Emitted explicit honest `arm_b_verification_scope` in `verify.py` JSON stdout and added `Offline Verification Scope Note` in `REPORT.md`. |
| **P1-3** | **CLOSED** | Extended `verify_report_parity` in `verify.py` to check **Table 0** (7 rows: provenance, hardware, cache hygiene, wall/spend/pct/caps, overall status/counts, both `32.0 MiB` & `700.6 MiB` teardown figures), **ALL columns of Tables `1..6`** (closing all 11 previously skipped columns: Table 2 cols `5,7,9` `cov_spectral_drift`, Table 3 col `6` `GB/J`, Table 4 cols `4,5,6` `|ΔSQNR|`/`Max |Δrel_err|`/`Mean |Δrel_err|`, Table 5 cols `3,5` `Out SQNR`, Table 6 cols `2,4,6` `Speedup`/`Energy J`/`output GB/s or tok/J`), unique-key set checks across Tables `1..6` (rejecting duplicate rows), and **39 data-derived headline prose assertions** (`REPORT_PROSE_PARITY`). Fixed precision drift in `REPORT.md` (`-0.042..-0.108 dB`, `+3.86 dB`, `+0.33%`, `11.49x`, unambiguous clipped 4-bit `+1.61 / +1.56 dB` rotated gains). |
| **P2-1** | **CLOSED** | Corrected `REPORT.md` (Table 1 `G1` row + Section 2 prose) and `experiments/INDEX.md` `NVFP4_g16` dilution ranges to `-0.042..-0.108 dB` across all rotations (`Block-H4..GSR-64`) and `-0.048..-0.093 dB` for `U_64` alone; locked dynamically in `verify_report_parity` + tampered in `test_round4.py`. |
| **P2-2** | **CLOSED** | Documented both `meta.final_gpu_alloc_bytes = 33554944` (`32.0 MiB` post-return persistent cuBLAS handle/workspace) and `arm_d.post_teardown_alloc_bytes = 734659072` (`700.6 MiB` measured inside `run_arm_d_mxfp8_and_steady_nvml` before frame-local closures cleared) in `REPORT.md` Table 0; bounded both in `verify_meta` (`<= 64 MiB`), `verify_arm_a` (`>= 0`), and `verify_arm_d` (`< 2 GiB`); explicitly cleared nested closures before teardown measurement in `infra/modal_round4_h200.py`. |
| **P2-3** | **CLOSED** | Enforced `n_cal_prompts == 16`, `n_test_prompts == 8`, `n_cal_tokens == 2048`, `n_test_tokens == 1024` (model + all 24 projection records), pinned expected disjoint prompt-set SHA-256s + optional per-item SHA-256 disjointness in `verify_arm_c` (cross-checked directly against `infra/modal_round4_h200.py`'s `_CAL_TOPICS`/`_TEST_TOPICS` in `test_round4.py` and emitted by updated runner). Verified `bf16_mid_q_proj_roundtrip` (`identity == 0.0`, dyadic `< gsr64`, `gsr64/u64 >= 1.5`) in `verify_arm_a` and prose parity in `verify_report_parity`. |
| **P2-4** | **CLOSED** | Clarified Arm A Table 3 header as `R+W GB/s (4 B/elem)` (`rw_bytes = 2 B read + 2 B write`) and Arm D Table 6 header & rows as `output GB/s [2 B/elem]` (`out_bytes = E * O * I * 2`, write-only BF16 excluding packed FP8 + scale reads) in `REPORT.md` and `infra/modal_round4_h200.py`. Added fail-closed Arm D output `GB/s` re-derivation (`ARM_D_GBS`) and Table 3/6 unit/header assertions in `verify.py`. |
| **P2-5** | **CLOSED** | Rejected negative zero (`-0.0`, `NEG_ZERO_FLOAT`) via `math.copysign(1.0, val) == -1.0` in `_parse_float_finite`. Hardened standalone `rederive_kill_gates` to enforce every preregistered clause directly (`G2` `matrix_count == 21`, `len(matrices) == 21`, `u64_shuffled_null` finiteness; `G3` `all_finite`, `bf16 <= 2e-2`, `f32 <= 1e-5`; `G4` `n_blocks == 32768`, `100%` membership; `G7` `8/8` row-0 audits, `6/6` R5 faults, `K=1152` bit-exact/warnings/speedup, all `27/27` steady NVML records, spend/wall caps). |
| **P2-6** | **CLOSED** | Added explicit `first 8 experts ([:8] vs exact CPU reference)` qualifier alongside `full 128-expert GPU torch.equal(w_stock, w_k128) = True` in `REPORT.md` Section 5 and `experiments/INDEX.md`; enforced by `verify_report_parity` and R5 tested in `test_round4.py`. |

---

## 2. Verification Gate Receipts (CPU-Only, `0` Local GPU Launches)

- **Frozen Artifact Diffs:**
  - `git diff --stat 8d0bf72f3fe7..ec0ba764ecfa -- PREREGISTRATION.md round_01..03/`: **`0` diff lines**
  - `cmp -s $HOME/Projects/expedition/scratch/round4_modal_raw.json experiments/round_04_h4had16_bw16_nvfp4/results.json`: **EXACT (`611,689 B`, `c921150a79d2551d62ff55c153d00be0e3ed78a4ad78e7ad3270872b64d24119`)**
- **`3x -I` Bit-Identical Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify.py`: **PASS (`3/3` BIT-IDENTICAL)**, `stdout_sha256=974ccdd59a2599a5c551532d796df0e1626f844e928e7a11e8f48b951e11044b` (`1,000 B`, `wall_s=0.0428..0.0452s`, `peak_rss_mib=26.01..26.23 MiB`, `RC=0/0/0`)
  - `test_round4.py`: **PASS (`6/6` runs across `/usr/bin/python3` & `.venvs/aletheia-gpu/bin/python3`, `Ran 10 tests ... OK`, `0.966..1.329s`)**
- **Mutation Testing (`aletheia mutate --max-mutants 0` on `verify.py`):**
  - **PASS (`100/100` killed, `100.0%` kill rate, `0` survived, `null_mutant: passed`, `truncated: false`)**
- **Aletheia Audit-Check:**
  - Round 04 (`--scripts verify.py test_round4.py --safety-scan --include-host-hygiene --strict-ancestors --prereg-check --plan-commit 8d0bf72f3fe7 --data-commit ec0ba764ecfa1a9c3e8c76c5e26b0d9b563c95de`): **`status=PASS` (`0` findings, `r4_scripts_passed=2/2`, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `safety=0`)**
  - Full `wc-opti` repo (`--safety-scan --include-host-hygiene --lean-audit --allow-project-import OptiEquiv`): **`status=PASS` (`0` findings, `78` files, `38` py, `8` json, `2` lean)**
- **Supporting Suites:**
  - `infra/modal_round4_h200.py --cpu-selftest`: **PASS (`selftest_passed: true`, `wall_s=2.19s`)**
  - `scripts/check_submission_readiness.py --repo $HOME/Projects/wc-opti`: **PASS (`77` files, `0` errors)**
  - `pytest -q -p no:cacheprovider tests`: **`22 passed in 2.60s`**
  - `round_01..03` `verify.py`: **`3/3 PASS`** | Weight scan: **`WEIGHTS=0`** | Bytecode scan: **`PYCACHE=0`**

---

## 3. Target File SHA-256 Manifest (`ec0ba764ecfa1a9c3e8c76c5e26b0d9b563c95de`)

| File (`$HOME/Projects/wc-opti/`) | SHA-256 |
|---|---|
| `experiments/round_04_h4had16_bw16_nvfp4/PREREGISTRATION.md` (unchanged) | `22a2b6277b53763ffd06b03de176ed980fe64005bc0f940cea8c520f932ea26a` |
| `experiments/round_04_h4had16_bw16_nvfp4/results.json` (unchanged, `== modal_raw.json`) | `c921150a79d2551d62ff55c153d00be0e3ed78a4ad78e7ad3270872b64d24119` |
| `experiments/round_04_h4had16_bw16_nvfp4/REPORT.md` | `039eb02b2ccfb70888b9c9471344f6f0f4b492320837453166f95e435ccd7402` |
| `experiments/round_04_h4had16_bw16_nvfp4/verify.py` | `ac9fe6045cd19742101d90eaf7c10730f235b22546924a573e4a5790e74782e6` |
| `experiments/round_04_h4had16_bw16_nvfp4/test_round4.py` | `cf3026c66c284403527c4d1fa8797cf5600a7b2bfff5655c81d47f1e83ea7516` |
| `infra/modal_round4_h200.py` | `bb48a8cf1d6b982f2553e93d5f5edffdadb49a7e4ade1e7753d807b16649c5f4` |
| `experiments/INDEX.md` | `6cf367e9b0e7f5e4869f0e402235c83bebe939d203d3d3fc9f697cf9de84e8ea` |
