# Fix Receipt — `EXP-P387-H4-HAD16-LIFT` R1 Remediation

- **Target Directory:** `$HOME/Projects/expedition/studies/p387_h4_had16_lift/` (`Law 4: N0`, `CPU_ONLY`, `0` PyTorch imports, `0` GPU runs)
- **Source Audit:** `$HOME/Projects/expedition/verification/reports/AUDIT_P387_H4_HAD16_LIFT_R1.md` (`P0: 0 | P1: 1 | P2: 6`)
- **Timestamp (UTC):** `2026-12-03T12:34Z`

---

## 1. Remediations Closed (`1/1` P1 + `6/6` P2)

1. **`P1-1` (25-seed diagnostic computed & persisted + programmatic `REPORT.md` parity check):**
   - Added `DIAGNOSTIC_25_SEEDS = tuple(range(100, 125))`, shared `_run_regime_suite(...)`, and `run_diagnostic_25seed(...)` in `verify_h4_had16_lift.py` (computed by default in full mode and exposed via `--include-25seed` / `--no-25seed`).
   - Persisted `results.json["diagnostic_25seed"]` covering `heavy_tail_1pct`, `heavy_tail_5pct`, and `walsh_resonant_1pct` for `seeds=[100..124]`, `n_rows=512`:
     - `heavy_tail_1pct`: `-2.484%` drift vs `GSR-64` (`0.01292` vs `0.01325`, `13/25` wins, `100.061%` SQNR closure)
     - `heavy_tail_5pct`: `-2.984%` drift vs `GSR-64` (`0.01754` vs `0.01808`, `15/25` wins, `98.492%` SQNR closure)
     - `walsh_resonant_1pct`: `-66.303%` drift vs `GSR-64` (`0.00810` vs `0.02404`, `25/25` wins, `+3.656 dB` SQNR edge)
   - Added `verify_report_parity(...)` + `--check-report` CLI gate verifying `278` table/kill-gate/25-seed cells (`BF16`, `§3.1–§3.5`, `§4`), all `6` 25-seed prose/summary tokens, and `canonical_sha256` (`sha_hits=2`) against `REPORT.md` (`§3.5` added and `§4` Caveat 1 updated to cite exact persisted 3-decimal figures).
2. **`P2-1` (FP8 E4M3 qualification):** Qualified `NVFP4 uses E2M1 with g=16 approximate FP8 E4M3 micro-block scales` in `REPORT.md` and `quant_nvfp4_g16` docstring in `verify_h4_had16_lift.py`.
3. **`P2-2` (Lean private helper naming):** Renamed `H16_rm14_div4_in_2D16` -> `H16_rm14_div8_in_2D16` in `H4Had16Lift.lean` (lines `1238`, `1247`); all `102/102` public theorems and `VerifyAxioms.lean` unchanged.
4. **`P2-3` (§6 wording precision):** Reworded `REPORT.md` §1.2 item `5` (`"Consequently..."` -> `"Independently verified by decide on block-0 Walsh mode k=9 (Had163_walshMode9_16_capped...)"`) to reflect exact proof dependencies.
5. **`P2-4` (`gaussian_4bit` JSON key semantics):** Updated `compute_metrics` and `_run_regime_suite` so `gaussian_4bit` records `"has_outlier_mask": false`, `"mse_metric_scope": "full_tensor"`, and stores `"mse_mean"` / `"worst_sq_err_mean"` directly (matching `REPORT.md` §3.3 headers `"MSE"` / `"Worst SqErr"`), while outlier regimes keep `"has_outlier_mask": true`, `"mse_metric_scope": "outlier_subset"`, and `"outlier_mse_mean"` / `"worst_outlier_sq_err_mean"`.
6. **`P2-5` (Pooled drift precision):** Updated `evaluate_kill_gate` to pool `8`-dp arm means from `arms[...]` before rounding (`pooled_cov_drift_gsr64 = 0.015344`, `pooled_cov_drift_h4_kron_had16_3 = 0.013882`, `pooled_cov_drift_rel_delta_pct = -9.525%`, `PROMOTE`).
7. **`P2-6` (Verification provenance & host-dependent RSS):** Updated `REPORT.md` (`§1.1`, `§2`, `§5`, and header) to document exact external CLI commands, host/allocator-dependent RSS range (`~50–57 MiB <= 100.0 MiB` cap), updated `canonical_sha256` values, and receipt pointer (`../../scratch/FIX_P387_LIFT_R1_RECEIPT.md`).

---

## 2. Updated Target File Manifest (`8` Files, `4,965` Lines, `233,334` Bytes)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `H4Had16Lift.lean` | 1,974 | 91,230 | `9dc57d0782056b82f64b3405ef10f58ba3f261bb6ceeff7895aef3c2ff916b4b` |
| `VerifyAxioms.lean` | 104 | 4,815 | `63d34255a8a97c0a097cfb412a2722994a10288cba674b208496a90310550168` |
| `lakefile.toml` | 8 | 148 | `cd75ab64535db5e2ce572d3b7f9df947f2cd0c4c9e9c0490cf5e4b4b5c7f6531` |
| `lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `REPORT.md` | 194 | 22,915 | `66760935ffb0f0c68eb60be7d1e82b635274688cd1859a0b884dea7e74709525` |
| `results.json` | 1,081 | 43,265 | `dec3e6ccbc944610a59e94e8f9f580bd305b2abffeefed93792af3f7aa2920b7` |
| `verify_h4_had16_lift.py` | 1,599 | 70,843 | `b48c5c73120d9592575c95ce0172a7b040492f375ce9bd1aff32fde6801fb1b8` |

---

## 3. Post-Fix Verification Receipts (All Executed Live After Final Edits)

- **Lean `4.36.0` (`cd $HOME/Projects/expedition/studies/p387_h4_had16_lift`):**
  - `lake build`: **PASS** (`Build completed successfully (7 jobs).`, `0` warnings).
  - `lake env lean VerifyAxioms.lean`: **PASS** (`102/102` theorem lines: `3 []`, `12 [propext]`, `87 [propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`, `0` `trustCompiler`).
  - `lake env leanchecker --fresh H4Had16Lift`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
  - Post-check cleanup: `rm -rf .lake` (`0` build artifacts / `0` `__pycache__` in study directory).
- **Zero-Env `3x -I` Python Parity (`env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3`):**
  - Full mode (`-I -B`, `-I -O -B`, `-I -B -W error`, default / `--include-25seed` & `--check-report REPORT.md`): **PASS (`3/3` BIT-IDENTICAL)**, `canonical_sha256=4fd7f6a3cddeeb381acc837ad1df7e93ec67179b9e61182b62cb56560a01231f`, `stdout_bytes=212`, `stdout_sha256=47f2f9823a5e9a31c1c2bba8c1b5fe96ddb1dc4a87bf51b3a0092fb5d5602888`, `rss=52.50–56.98 MiB <= 100.0 MiB` (`54.395 MiB` / `5.3626s` in `results.json`), `wall=5.17–5.42s`, `REPORT_PARITY_OK cells=278 sha_hits=2`.
  - Selftest (`--selftest` across `-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`3/3` BIT-IDENTICAL)**, `canonical_sha256=15c131ff2a39d4d0f0b9b5f4b2f042f6d29d35de32fe27012305a9fffae49b67`, `rss=52.28–52.65 MiB <= 100.0 MiB`, `wall=0.66–0.68s` (expected `verdict=FALSIFIED` on truncated 2-seed slice).
  - Disk `results.json` canonical SHA-256 and `REPORT.md` parity verified bit-exact (`DISK_SHA_AND_REPORT_PARITY_OK`).
- **`aletheia audit-check` (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check $HOME/Projects/expedition/studies/p387_h4_had16_lift --scripts $HOME/Projects/expedition/studies/p387_h4_had16_lift/verify_h4_had16_lift.py --lean-audit --allow-project-import H4Had16Lift --safety-scan --include-host-hygiene --strict-ancestors --json`):**
  - **PASS (`status=PASS`, `0` findings):** `files_scanned=8`, `r4_scripts_checked=1`, `r4_scripts_passed=1` (`stdout_bit_identical=true`, `all_exit_zero=true`, `stdout_bytes=212`), `lean_files_checked=2`, `lean_findings_count=0` (`1` benign `LEAN4_EXISTS_IMPLICATION_NOTICE` at `H4Had16Lift.lean:1073`), `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `syntax_error_count=0`, `bare_assert_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`.
