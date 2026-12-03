# Remediation Receipt — `EXP-P387-BW16-HAD16` R2 Audit Closure

- **Target Study:** `$HOME/Projects/expedition/studies/p387_bw16_had16/` (`9` files, `8,239` lines, `345,520` B; `0` `.lake/`, `0` `__pycache__/`)
- **Audit Baseline:** `$HOME/Projects/expedition/verification/reports/AUDIT_P387_BW16_HAD16_R2.md` (`0 P0 | 2 P1 | 2 P2`)
- **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `0` GPU launches)
- **Status:** **`ALL 4/4 R2 FINDINGS CLOSED`** (`2/2` P1 + `2/2` P2)

---

## 1. Closure Matrix (`2 P1 + 2 P2`)

| Finding | File:Lines | Fix Implemented | Verified Evidence |
|---|---|---|---|
| **P1-1** | `verify_bw16_had16.py:1364-1473,1549-1704,1749-1852`; `results.json:186-215`; `REPORT.md:118` | Parameterized `_quantize_dequantize_block(..., clip_mult: float = 7.5)` and extracted shared helper `_eval_quantizer_cell`; computed and persisted `quantizer_benchmark.clip_7p0_vol_ablation` (`bw16_true` + `fwht64_gsr64` on `heavy_tail_outlier` at `clip_mult=7.0`) in `results.json`; added fail-closed `_verify_report_parity` (`:1749-1852`) executed automatically in full mode and via `--check-report`. | `sqnr_db_mean = 22.308593` dB (`22.31 dB`, `delta_vs_7p5_sqnr_db = +0.04007 dB`, `gain_over_int4_at_7p0_db = +0.906755 dB`, `clipped_coord_frac_mean = 0.016895`, `clipped_block_frac_mean = 0.250781`); `REPORT.md:118` & `results.json:186-215` verified via `--check-report` (`RC=0`). |
| **P1-2** | `verify_bw16_had16.py:1901-1934`; `REPORT.md:156-160` | Removed `rss`/`wall` telemetry from `stdout` and emitted `runtime_diag: mode=... \| rss=... MiB \| wall=...s` to `sys.stderr` (`:1931-1934`); updated `REPORT.md:156-160` `audit-check` command to include `--scripts`. | Zero-env `env -u` `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) all exited `0` with bit-identical `stdout` (`sha256: 2c25c94ba958cd716de5c9b416f1a8df265ee849e779807d38f2c50caa4b8222`, `508` B) and `audit-check --scripts` R4 passed `1/1` (`stdout_bit_identical=true`). |
| **P2-1** | `REPORT.md:26,80,81`; `verify_bw16_had16.py:1789-1799` | Fixed double-rounded `+4.5155 dB` -> `+4.5154 dB` at `REPORT.md:26,80,81` (`10 * log10(2^24) / 16 = 4.515449934960...`, diff vs `1.8814` = `-2.6340 dB`); added fail-closed guard against `"4.5155"` and exact 4-decimal coding-gain check in `_verify_report_parity`. | `REPORT.md:26,80,81` exact match; `"4.5155"` absent (`0` occurrences). |
| **P2-2** | `verify_bw16_had16.py:22-33`; `REPORT.md:4` | Clarified `verify_bw16_had16.py:22-24` comment to state `"Default unset/empty BLAS/OpenMP thread pools to 1 BEFORE importing numpy... (while honoring explicit non-empty external settings if set)"` and synced `REPORT.md:4` wording. | Matches `if not os.environ.get(_blas_env):` at `:32`; `VmHWM` stays `57.35–67.80 MiB <= 100 MiB` under `env -u`. |

---

## 2. Final Artifact SHA-256 Manifest

- **Canonical Payload SHA-256:** `81bd2fe18017589285d37df04294fe3be8f823bf1f883045fac866e4cf3bf43b` (`results.json` & `REPORT.md:66,139`)
- **Modified Study Files (`3`):**
  - `$HOME/Projects/expedition/studies/p387_bw16_had16/verify_bw16_had16.py`: `1,939` lines, `85,829` B, `sha256: f97905c988ff1ad40cfccf4fdd22b939bba1e030c619822fcd9c30c6f28e61b2`
  - `$HOME/Projects/expedition/studies/p387_bw16_had16/results.json`: `2,700` lines, `107,487` B, `sha256: f36c655011c0ed655099a6c9c817ae4cf6956934e0d30485f2c249607276f364`
  - `$HOME/Projects/expedition/studies/p387_bw16_had16/REPORT.md`: `161` lines, `26,039` B, `sha256: 6a425887853ff98d038f6d3d304b662444e55e8c9bcebf3be22f975f177eaf92`
- **Unmodified Study Files (`6`):**
  - `BW16Hadamard.lean`: `cb93aa9fc60ec4d008a495aef68b91183a90e67feacd2eb3c45e20cb7bd2e2c3`
  - `VerifyAxioms.lean`: `48f7f8b3ff188835350dadf5ab941ba0fc53db1f3aaeff49c7eba30b958aa33c`
  - `lakefile.toml`: `2895b926af62b742af2cf339fa27ddb901b3f015735487faafe2d8c51a80f6ae`
  - `lake-manifest.json`: `ab9757afde19c824695cbace505fe437d3541ab8a337a000cb5c9e39942b801d`
  - `lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
  - `vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json`: `6cebd32db93132150aa995fbf2da3da4cc5bb47df5e8238a8166a7d9118e146a`

---

## 3. Post-Final-Edit Verification Gates (`ALL PASS`)

1. **Isolated Lean `4.36.0` Replay (clean scratch copy):**
   - `lake build`: **PASS** (`7` jobs, `0` errors)
   - `lake env lean VerifyAxioms.lean`: **PASS** (`58/58` public theorems: `[]` / `[propext]` / `[propext, Quot.sound]`; `0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`)
   - `lake env leanchecker --fresh BW16Hadamard`: **PASS (`RC=0`)**
   - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**
2. **Programmatic Report Parity & Zero-Env `3x -I` Parity (`env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS -u VECLIB_MAXIMUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):**
   - `--check-report` (`-I -B`): **PASS (`RC=0`)** (`rss=57.40 MiB`, `wall=10.511s`)
   - `-I -B`: **PASS (`RC=0`)**, `stdout_sha256=2c25c94ba958cd716de5c9b416f1a8df265ee849e779807d38f2c50caa4b8222` (`rss=59.54 MiB`, `wall=10.931s`)
   - `-I -O -B`: **PASS (`RC=0`)**, `stdout_sha256=2c25c94ba958cd716de5c9b416f1a8df265ee849e779807d38f2c50caa4b8222` (`rss=67.80 MiB`, `wall=12.422s`)
   - `-I -B -W error`: **PASS (`RC=0`)**, `stdout_sha256=2c25c94ba958cd716de5c9b416f1a8df265ee849e779807d38f2c50caa4b8222` (`rss=57.35 MiB`, `wall=12.681s`)
3. **Full `aletheia audit-check` Gate (`env -u ...`):**
   - Command: `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" "$HOME/.venvs/aletheia-gpu/bin/python3" -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p387_bw16_had16" --scripts "$HOME/Projects/expedition/studies/p387_bw16_had16/verify_bw16_had16.py" --lean-audit --allow-project-import BW16Hadamard --safety-scan --include-host-hygiene --strict-ancestors --json`
   - Result: **PASS (`RC=0`, `status: "PASS"`)** — `files_scanned=9`, `r4_scripts_checked=1`, `r4_scripts_passed=1` (`stdout_bit_identical=true`, `all_exit_zero=true`, `skip_parity=true`, `508` B across `B`/`O_B`/`B_Werror`), `lean_files_checked=2`, `lean_findings_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`, `bare_assert_count=0`.
