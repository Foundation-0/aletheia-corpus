# Blinded External Confirmation Audit Report — `EXP-P387-H4-HAD16-LIFT` (Round 2)

- **Target:** `$HOME/Projects/expedition/studies/p387_h4_had16_lift/` (`8` files, `4,965` lines, `233,334` B: `102/102` Pure-`Init` Lean `4.36.0` theorems in `H4Had16Lift.lean` + `VerifyAxioms.lean`, exact-$\mathbb{Q}$ oracle + IEEE-754 BF16 orthogonality probe + 5-seed primary & 25-seed diagnostic CPU quantizer benchmark + `--check-report` programmatic parity gate in `verify_h4_had16_lift.py`, `results.json`, `REPORT.md`; `Law 4: N0`)
- **Audit Round:** `R2` (Independent Blinded External Confirmation & Regression Audit, `SOP-11` / `H4` strictly non-Claude domain, CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T12:44Z`
- **Auditor Harness / Model:** `commandcode` / `deepseek-v4-pro` (invoked via `env PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli commandcode --model deepseek-v4-pro --read-only --scope pure-lean --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/p387_h4_had16_lift_audit/r2 --prompt $HOME/.cache/aletheia-snaps/p387_h4_had16_lift_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/p387_h4_had16_lift_audit/commandcode_r2.log`, `rc=0`, `elapsed=390.0s`, `durationMs=389,126`, `4` turns, `23` read-only tool calls [`15` `read_file`, `8` `grep`; `0` shell/write/edit calls], `stopReason=end_turn`, `usage={inputTokens: 344,260, outputTokens: 32,719, cacheReadTokens: 227,968, cacheWriteTokens: 0}`; `prompt_bytes=7,462` `prompt_sha256=4f77298e5972154d7e875d1d06037ff97d3a67aa4a7ec6f75bc32e1693f0f33b`, `raw_log_bytes=91,342,193` `raw_log_sha256=7c4eace9654ffe1efd2d6f18a346988bdaa83aac71ee10d4131f4cdfac27d9ff`, extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P387_H4_HAD16_LIFT_R2_COMMANDCODE.md` [`65` lines, `8,084` B, `sha256:422f33bfe93ddb1ffecf50ead9931876c599fa508df4349a2035b1271f3880d3`]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 2`** — ALL `7/7` R1 findings [`P1-1`, `P2-1..P2-6`] are **VERIFIED CLOSED**, `102/102` Pure-`Init` Lean `4.36.0` theorems pass live kernel/axiom/checker replay with zero regressions, `env -u` `3x -I` stdout & canonical payload are bit-identical with `--check-report` passing `278` cells & `sha_hits=2`, and `aletheia audit-check --scripts` passes with `0` findings and **`r4_scripts_passed=1/1`**; external blinded R2 independently returned `PASS` [`P0: 0 | P1: 0 | P2: 2`], both `P2` items independently verified by router as non-blocking hygiene/hardening items)

---

## 1. Audited Target SHA-256 Manifest (`8` Target Files, `4,965` Lines)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `p387_h4_had16_lift/H4Had16Lift.lean` | 1,974 | 91,230 | `9dc57d0782056b82f64b3405ef10f58ba3f261bb6ceeff7895aef3c2ff916b4b` |
| `p387_h4_had16_lift/VerifyAxioms.lean` | 104 | 4,815 | `63d34255a8a97c0a097cfb412a2722994a10288cba674b208496a90310550168` |
| `p387_h4_had16_lift/lakefile.toml` | 8 | 148 | `cd75ab64535db5e2ce572d3b7f9df947f2cd0c4c9e9c0490cf5e4b4b5c7f6531` |
| `p387_h4_had16_lift/lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `p387_h4_had16_lift/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `p387_h4_had16_lift/REPORT.md` | 194 | 22,915 | `66760935ffb0f0c68eb60be7d1e82b635274688cd1859a0b884dea7e74709525` |
| `p387_h4_had16_lift/results.json` | 1,081 | 43,265 | `dec3e6ccbc944610a59e94e8f9f580bd305b2abffeefed93792af3f7aa2920b7` |
| `p387_h4_had16_lift/verify_h4_had16_lift.py` | 1,599 | 70,843 | `b48c5c73120d9592575c95ce0172a7b040492f375ce9bd1aff32fde6801fb1b8` |
| **Snapshot Parity:** Pre- and post-audit `diff -rq` vs target | 4,965 | 233,334 | `PRE_RO_SNAP_PARITY_RC=0`, `POST_RO_SNAP_PARITY_OK` (`0` `.lake`, `0` `__pycache__`) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Standalone Lean `4.36.0` Kernel & Axiom Replay (isolated copy `lean_verify/`):**
  - `lake build`: **PASS** (`7` jobs, `0` warnings).
  - `lake env lean VerifyAxioms.lean`: **PASS** (`102/102` public theorems covered in exact 1-to-1 declaration order with `H4Had16Lift.lean` [`pub_thms=102`, `priv_thms=49`, `ax_thms=102`, `exact_1to1=True`]: `3` `[]`, `12` `[propext]`, `87` `[propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**).
  - `lake env leanchecker --fresh H4Had16Lift`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
  - Keyword hygiene grep (`sorry|admit|axiom|opaque|native_decide|implemented_by|unsafe|ofReduceBool|trustCompiler|Classical\.choice`): `0` code uses (`1` docstring line at `H4Had16Lift.lean:10`); `lake-manifest.json` `"packages": []`, `lean-toolchain` `leanprover/lean4:v4.36.0`.
- **Zero-Env `3x -I` Python Parity (`$HOME/.venvs/aletheia-gpu/bin/python3`, `env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, isolated copy `py_verify/`):**
  - Full 5-seed + 25-seed diagnostic + `--check-report REPORT.md` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`3/3` BIT-IDENTICAL)** (`canonical_sha256=4fd7f6a3cddeeb381acc837ad1df7e93ec67179b9e61182b62cb56560a01231f`, `REPORT_PARITY_OK cells=278 sha_hits=2`, `rss=52.688 / 55.586 / 52.520 MiB <= 100.0 MiB`, `wall=5.7585 / 5.5042 / 5.5908 s`).
  - `--include-25seed --check-report REPORT.md` (`-I -B`): **PASS** (`stdout_bytes=212`, `stdout_sha256=47f2f9823a5e9a31c1c2bba8c1b5fe96ddb1dc4a87bf51b3a0092fb5d5602888`, identical `canonical_sha256=4fd7f6a3cddeeb381acc837ad1df7e93ec67179b9e61182b62cb56560a01231f`).
  - `--write-json` canonical parity vs disk `results.json`: **`LIVE_VS_DISK_EXACT_MATCH: True`**, **`SHA_MATCH: True`** (`4fd7f6a3cddeeb381acc837ad1df7e93ec67179b9e61182b62cb56560a01231f`).
  - `--selftest` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`3/3` BIT-IDENTICAL)** (`canonical_sha256=15c131ff2a39d4d0f0b9b5f4b2f042f6d29d35de32fe27012305a9fffae49b67`, `rss=50.777 / 54.207 / 50.867 MiB <= 100.0 MiB`, `wall=0.7476 / 0.7487 / 0.7520 s`; expected `verdict=FALSIFIED` on truncated 2-seed slice).
  - `--no-25seed` (`-I -B`): **PASS** (`verdict=PROMOTE`, `canonical_sha256=ee8d00730b12902dff0fd5a540f15de1fd18398f86665a9848d5f7327547d33e`, `rss=52.273 MiB`, `wall=2.8298 s`).
  - Independent arithmetic/schema parity & bare-assert check: `ZERO_BARE_ASSERTS`, `DERIVED_BULLET_PARITY_OK`, `ALL_PYTHON_PARITY_ASSERTIONS_OK` (`pooled_h=0.01388216 -> 0.013882`, `pooled_g=0.01534366 -> 0.015344`, `rel=-9.525107% -> -9.525%`; 25-seed `-2.484%` `13/25`, `-2.984%` `15/25`, `-66.303%` `25/25`).
- **Full `audit-check` + R4 `--scripts` + Lean + Host-Hygiene Gate (`env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check $HOME/Projects/expedition/studies/p387_h4_had16_lift --scripts .../verify_h4_had16_lift.py --lean-audit --allow-project-import H4Had16Lift --safety-scan --include-host-hygiene --strict-ancestors --json`):**
  - **PASS (`rc=0`, `status="PASS"`, `0` findings):** `files_scanned=8`, `py_files_scanned=1`, `json_files_scanned=2`, **`r4_scripts_checked=1`, `r4_scripts_passed=1`** (`isolated=true`, `all_exit_zero=true`, `stdout_bit_identical=true`, `skip_parity=true`, `stdout_bytes=212`, `stdout_sha256=47f2f9823a5e9a31c1c2bba8c1b5fe96ddb1dc4a87bf51b3a0092fb5d5602888` across `B`/`O_B`/`B_Werror`), `lean_files_checked=2`, `lean_findings_count=0`, `lean_notices_count=1` (benign `LEAN4_EXISTS_IMPLICATION_NOTICE` on existential `def inBW16` at `H4Had16Lift.lean:1073`), `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `syntax_error_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `json_error_count=0`, `safety_findings_count=0`, `symlink_count=0`, `ancestor_permission_findings_count=0`.
  - Blinded external critique `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P387_H4_HAD16_LIFT_R2_COMMANDCODE.md` (`--safety-scan --include-host-hygiene`): verified clean (`0` findings).

---

## 3. R1 Remediation Closure Matrix (`7/7` Findings CLOSED)

| R1 ID | Status | Verified `file:line` Closure Evidence |
|---|---|---|
| **P1-1** | **CLOSED** | `verify_h4_had16_lift.py:52,985-1107,1187-1225,1510-1538` adds `DIAGNOSTIC_25_SEEDS = tuple(range(100, 125))`, shared `_run_regime_suite(...)`, `run_diagnostic_25seed(...)`, and `--include-25seed` / `--no-25seed` (persisted by default in full mode under `results.json["diagnostic_25seed"]` `:779-1012` and covered by `canonical_sha256` `:1554`). `REPORT.md` adds `§3.5` (`:157-163`) and updates `§4` Caveat 1 (`:181`) with exact persisted figures (`22.683`/`22.681`/`-2.484%`/`13/25`; `21.552`/`21.564`/`-2.984%`/`15/25`; `21.195`/`17.539`/`-66.303%`/`25/25`). `verify_report_parity` (`:1348-1496`, invoked via `--check-report`) verifies `278` cells, `6` 25-seed summary tokens, and `sha_hits=2`. |
| **P2-1** | **CLOSED** | `REPORT.md:88` qualifies `"NVFP4 uses E2M1 with g=16 approximate FP8 E4M3 micro-block scales (4.50 bpw)"`, matching `quant_fp8_e4m3_scale` (`verify_h4_had16_lift.py:637-638`) and `quant_nvfp4_g16` (`:655-656`). |
| **P2-2** | **CLOSED** | `H4Had16Lift.lean:1238-1255` renames private helper `H16_rm14_div4_in_2D16` → `H16_rm14_div8_in_2D16` (accurately proving `/ 8` and even sum `% 2 = 0`), called cleanly by `H16_rm14_div4_BW16` (`:1244-1247`); all `102/102` public theorems and `VerifyAxioms.lean` pass unchanged. |
| **P2-3** | **CLOSED** | `REPORT.md:51-52` replaces `"Consequently..."` with `"Independently verified by decide on block-0 Walsh mode k=9 (Had163_walshMode9_16_capped...)"`, accurately separating row-9..15 cross-coherence (`Had163_walsh_cross_coherence_half`) from column-9 mode cap (`H4_kron_Had163_walshMode9_capped`). |
| **P2-4** | **CLOSED** | `verify_h4_had16_lift.py:696-706,1050-1087` + `results.json:199-200` (and arm objects) record `"has_outlier_mask": false`, `"mse_metric_scope": "full_tensor"`, and `"mse_mean"` / `"worst_sq_err_mean"` for `gaussian_4bit`, matching `REPORT.md:130,144` (`"MSE"` / `"Worst SqErr"`), while outlier regimes keep `"has_outlier_mask": true` / `"outlier_mse_mean"` / `"worst_outlier_sq_err_mean"`. |
| **P2-5** | **CLOSED** | `verify_h4_had16_lift.py:1255-1300` pools full-precision 8-dp arm means from `arms[...]["cov_spectral_drift_mean"]` before rounding (`0.5*(0.01311442+0.0175729)=0.01534366 -> 0.015344`, `0.5*(0.01091731+0.01684701)=0.01388216 -> 0.013882`, rel delta `-9.525107% -> -9.525%`), matching `results.json:1058-1060` and `REPORT.md:176`. |
| **P2-6** | **CLOSED** | `REPORT.md:5,23-31,188-194` qualifies RSS as host/allocator-dependent (`~50–57 MiB <= 100.0 MiB` cap alongside `results.json` `54.395 MiB` / `5.3626s`), documents `--check-report` / `--scripts` / `--lean-audit` commands, and points external command logs / `#print axioms` captures to `../../scratch/FIX_P387_LIFT_R1_RECEIPT.md`. |

---

## 4. R2 Findings & Regression Summary (`P0: 0 | P1: 0 | P2: 2`)

### `[P0]` Critical / `[P1]` Significant — None

Zero Lean soundness loopholes, zero forbidden axioms, zero arithmetic or schema regressions, and zero discrepancies between `results.json` and `REPORT.md`.

### `[P2]` Minor / Hygiene / Hardening (`2` Non-Blocking Items)

| ID | File:Lines | Evidence & Impact | Recommended Future Polish |
|---|---|---|---|
| **P2-1** | `verify_h4_had16_lift.py:903-952,1110-1184` | **Dead shadowed `run_benchmark` definition (refactor artifact):** Top-level AST scan (`44` top-level `def`s) confirms `def run_benchmark` appears twice: lines `903-952` contain the pre-refactor top half (parity/CVP/automorphism/R5 checks with no `_run_regime_suite` call and no `return`), shadowed by the complete live definition at `1110-1184`. Zero runtime impact (`main()` at `:1535` calls `:1110`). | Delete dead lines `903-952` during any future edit. |
| **P2-2** | `verify_h4_had16_lift.py:1356-1369,1427-1480,1482-1495` | **`verify_report_parity` row-uniqueness & prose-bullet coverage:** Unlike `§3.1–§3.4` (`len(set(seen_arms)) == len(expected_arms)` at `:1422`), BF16 (`:1356-1369`), `§3.5` (`:1427-1447`), and `§4` (`:1452-1480`) check row counts and membership without deduplicating `seen` row keys, and §3.1/§3.2/§3.4 prose bullets are not included in token checks. Router verified all rows and prose bullets against `results.json` independently (`0` mismatches). | Add `len(set(seen)) == len(expected)` per table and optional derived-bullet checks. |

- **Final Verdict:** **`PASS`** — `EXP-P387-H4-HAD16-LIFT` (`$HOME/Projects/expedition/studies/p387_h4_had16_lift/`) clears R2 with **`P0: 0 | P1: 0 | P2: 2`** and zero open blockers.
