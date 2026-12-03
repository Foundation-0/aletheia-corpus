# Blinded External Confirmation Audit Report — `EXP-P387-BW16-HAD16` (Round 3)

- **Target:** `$HOME/Projects/expedition/studies/p387_bw16_had16/` (`9` files, `8,239` lines, `345,520` B: `58/58` Pure-`Init` Lean `4.36.0` theorems in `BW16Hadamard.lean` + `VerifyAxioms.lean`, exact-$\mathbb{Q}$ LLL/Fincke–Pohst oracle + 180-proof CVP ground truth + 5-seed CPU quantizer benchmark + `clip_7p0_vol_ablation` + fail-closed `_verify_report_parity` in `verify_bw16_had16.py`, vendored Selenite receipt, `results.json`, `REPORT.md`; `Law 4: N0`)
- **Audit Round:** `R3` (Independent Blinded External Confirmation & Regression Audit, `SOP-11` / `H4` non-Claude quantization/systems domain, strictly CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T12:31:40Z`
- **Auditor Harness / Model:** `qwen` / `qwen4-max` (invoked via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope pure-lean --timeout 900 --cwd $HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/r3 --prompt $HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/PROMPT_R3.md --log $HOME/.cache/aletheia-snaps/p387_bw16_had16_audit/qwen_r3.log`, `rc=0`, `elapsed=370.4s`, `9` turns / `369,632 ms`, `32` read-only tool calls [`24` `read_file` in `<=450L` slices, `8` `grep_search`], `is_error=False`, `homing=ORBITING p_fail=0.21 score=+0.57 (0.3ms)`; `prompt_bytes=7,529` `prompt_sha256=987858d495d92ce5063e1311c740ffafe1577c35041c184dabe19b272343ff9c`, `raw_log_bytes=138,902` `raw_log_sha256=8db108e7bb01637a0e9b77c58782ad5c0d3b4e90b1cb0d4c97cc4feef5029963`, extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P387_BW16_HAD16_R3_QWEN.md` [`113` lines, `12,641 B`, `sha256:8dcb4af0e8211c68a56516a39cdbce9451cce727d735c941877c6abc76655712`]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 0`** — ALL `4/4` R2 findings [`P1-1`, `P1-2`, `P2-1`, `P2-2`] are **VERIFIED CLOSED** alongside all `20/20` R1 findings, `58/58` Pure-`Init` Lean `4.36.0` theorems pass live kernel/axiom/checker replay with zero regressions, `env -u` `3x -I` stdout & canonical payload are bit-identical, and `aletheia audit-check --scripts` passes with `0` findings and **`r4_scripts_passed=1/1`**; external blinded R3 independently returned `PASS` [`P0: 0 | P1: 0 | P2: 0`])

---

## 1. Audited Target SHA-256 Manifest (`9` Target Files)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `p387_bw16_had16/BW16Hadamard.lean` | 1,748 | 81,414 | `cb93aa9fc60ec4d008a495aef68b91183a90e67feacd2eb3c45e20cb7bd2e2c3` |
| `p387_bw16_had16/VerifyAxioms.lean` | 65 | 2,786 | `48f7f8b3ff188835350dadf5ab941ba0fc53db1f3aaeff49c7eba30b958aa33c` |
| `p387_bw16_had16/lakefile.toml` | 9 | 165 | `2895b926af62b742af2cf339fa27ddb901b3f015735487faafe2d8c51a80f6ae` |
| `p387_bw16_had16/lake-manifest.json` | 6 | 151 | `ab9757afde19c824695cbace505fe437d3541ab8a337a000cb5c9e39942b801d` |
| `p387_bw16_had16/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `p387_bw16_had16/REPORT.md` | 161 | 26,039 | `6a425887853ff98d038f6d3d304b662444e55e8c9bcebf3be22f975f177eaf92` |
| `p387_bw16_had16/results.json` | 2,700 | 107,487 | `f36c655011c0ed655099a6c9c817ae4cf6956934e0d30485f2c249607276f364` |
| `p387_bw16_had16/verify_bw16_had16.py` | 1,939 | 85,829 | `f97905c988ff1ad40cfccf4fdd22b939bba1e030c619822fcd9c30c6f28e61b2` |
| `p387_bw16_had16/vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json` | 1,610 | 41,624 | `6cebd32db93132150aa995fbf2da3da4cc5bb47df5e8238a8166a7d9118e146a` |
| **Snapshot Parity:** Pre- and post-audit `diff -rq` vs target | 8,239 | 345,520 | `PRE_RO_PARITY_RC=0`, `POST_RUN_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`) |

*(All `8` non-`REPORT.md` SHA-256 digests appear verbatim in `REPORT.md:132-139` and match disk bytes 1-for-1; Lean source and vendored Selenite receipt hashes are byte-for-byte unchanged from R2.)*

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Standalone Lean `4.36.0` Kernel & Axiom Replay (isolated copy `lean_verify/`):**
  - `lake build`: **PASS** (`7` jobs, `0` warnings/errors).
  - `lake env lean VerifyAxioms.lean`: **PASS** (`58/58` public theorems verified, exact ordered 1-to-1 match with all `58` public `theorem` declarations in `BW16Hadamard.lean`: `9` `[]`, `19` `[propext]`, `30` `[propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**).
  - `lake env leanchecker --fresh BW16Hadamard`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
  - Comment-stripped keyword hygiene scan (`sorry|admit|axiom|opaque|native_decide|implemented_by|unsafe|ofReduceBool|trustCompiler|Classical.choice`): `0` occurrences in code (`BW16Hadamard.lean` & `VerifyAxioms.lean`).
- **Zero-Env `3x -I` Python Parity (`$HOME/.venvs/aletheia-gpu/bin/python3`, `env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS -u VECLIB_MAXIMUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, isolated copy `py_verify/`):**
  - Full 5-seed `-I -B`: **PASS (`RC=0`)** (`canonical_sha256=81bd2fe18017589285d37df04294fe3be8f823bf1f883045fac866e4cf3bf43b`, `stdout_sha256=2c25c94ba958cd716de5c9b416f1a8df265ee849e779807d38f2c50caa4b8222` [`508` B], `rss=59.25 MiB`, `wall=14.714s` on `stderr`).
  - Full 5-seed `-I -O -B`: **PASS (`RC=0`)** (`stdout_sha256=2c25c94ba958cd716de5c9b416f1a8df265ee849e779807d38f2c50caa4b8222` [`508` B], `rss=65.25 MiB`, `wall=15.781s`).
  - Full 5-seed `-I -B -W error`: **PASS (`RC=0`)** (`stdout_sha256=2c25c94ba958cd716de5c9b416f1a8df265ee849e779807d38f2c50caa4b8222` [`508` B], `rss=59.10 MiB`, `wall=14.342s`).
  - `--check-report` (`-I -B`): **PASS (`RC=0`)** (`stdout_sha256=2c25c94ba958cd716de5c9b416f1a8df265ee849e779807d38f2c50caa4b8222`, `rss=59.23 MiB`, `wall=17.692s`).
  - `--selftest` (`-I -B` / `-I -O -B` / `-I -B -W error`): **PASS (`3/3`, `RC=0`)** (`stdout_sha256=50629a41a1e0eecd98cc931e465bed8f9e02eb0978a7aad9afd482221ff0c0eb`, `rss=57.61 / 64.73 / 59.50 MiB`, `wall=8.006 / 8.815 / 8.636s`).
  - `--write-json` canonical parity (`py_verify/results.json` vs `studies/p387_bw16_had16/results.json` excluding `runtime_diag`): **EXACT MATCH (`canonical_all_keys_identical: True`)**; independent `canonical_sha256` recomputation from `results.json` (`sort_keys=True`, `indent=2`, `allow_nan=False`) exact match (`81bd2fe18017589285d37df04294fe3be8f823bf1f883045fac866e4cf3bf43b`).
- **Full `audit-check` + R4 `--scripts` + Lean + Host-Hygiene Gate (`env -u ... PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check ...`):**
  - Target directory (`studies/p387_bw16_had16 --scripts .../verify_bw16_had16.py --lean-audit --allow-project-import BW16Hadamard --safety-scan --include-host-hygiene --strict-ancestors --json`): **PASS (`rc=0`, `status="PASS"`, `0` findings)** — `files_scanned=9`, `py_files_scanned=1`, `json_files_scanned=3`, **`r4_scripts_checked=1`, `r4_scripts_passed=1` (`isolated=true`, `all_exit_zero=true`, `stdout_bit_identical=true`, `skip_parity=true`, `2c25c94ba958cd716de5c9b416f1a8df265ee849e779807d38f2c50caa4b8222` [`508` B] across `B`/`O_B`/`B_Werror`, `rss=59.16/66.93/59.21 MiB`)**, `lean_files_checked=2`, `lean_findings_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`, `bare_assert_count=0`.
  - Blinded external critique `scratch/BLIND_AUDIT_P387_BW16_HAD16_R3_QWEN.md` (`--safety-scan --include-host-hygiene`): **PASS (`rc=0`, `0` findings)**.

---

## 3. R2 Remediation Closure Matrix (`4/4` Findings CLOSED)

| R2 ID | Status | Verified `file:line` Closure Evidence |
|---|---|---|
| **P1-1** | **CLOSED** | `verify_bw16_had16.py:1370,1391,1465` parameterizes `_quantize_dequantize_block(..., clip_mult: float = 7.5)` with `math.isfinite(clip_mult) and clip_mult > 0.0` guard and `bound = clip_mult * vol_root`. Shared cell evaluator `_eval_quantizer_cell` (`:1549-1582`) runs `clip_mult=7.0` on `heavy_tail_outlier` + `fwht64_gsr64` + `bw16_true` (`:1661-1695`), enforces fail-closed monotonicity (`sqnr_db_mean` and `clipped_coord_frac_mean >= baseline`), persists `quantizer_benchmark.clip_7p0_vol_ablation` to `results.json:186-215` (`sqnr_db_mean=22.308593`, `delta_vs_7p5_sqnr_db=0.04007`, `gain_over_int4_at_7p5_db=0.866685`, `gain_over_int4_at_7p0_db=0.906755`, `clipped_coord_frac_mean=0.016895`, `clipped_block_frac_mean=0.250781`), and enforces fail-closed parity against `REPORT.md:118` inside `_verify_report_parity` (`:1749-1852`, executed in `--check-report` and default full mode `:1898-1899`). *(Soundness note: at `clip_mult=7.0`, `bound * step = 7.0 * vol_root * (amax / (7.0 * vol_root)) = amax`, projecting CVP outputs back onto the true sample range `[-amax, amax]`.)* |
| **P1-2** | **CLOSED** | `verify_bw16_had16.py:1888-1935` excludes `runtime_diag` from `canonical_payload` before computing `canonical_sha256`, emits only `4` strictly deterministic lines (`508` B) to `stdout` (`:1906-1930`), routes `runtime_diag: mode=... \| rss=... MiB \| wall=...s` strictly to `sys.stderr` (`:1931-1934`), and uses zero `assert` statements (all invariants via `_require`, safe under `-O`). `REPORT.md:157-160` includes `--scripts` in the `audit-check` command. Live `audit-check --scripts` now passes **`r4_scripts_passed=1/1`** with bit-identical `stdout` (`2c25c94b...`, `508` B) across `-I -B`, `-I -O -B`, and `-I -B -W error`. |
| **P2-1** | **CLOSED** | `REPORT.md:26,80,81` updates `+4.5155 dB` → `+4.5154 dB` (exact `10 * log10(2^24) / 16 = 4.515449934960...`, consistent with `+4.5154 - (+1.8814) = +2.6340 dB` / `-2.6340 dB` and 6dp JSON `4.51545` at `results.json:58,82`). `REPORT.md` has `0` occurrences of `4.5155` and `3` occurrences of `4.5154`; `_verify_report_parity` (`:1789-1799`) rejects `"4.5155"` and verifies all `7` exact 4-decimal coding gains from `gamma16_exact`. |
| **P2-2** | **CLOSED** | `verify_bw16_had16.py:22-33` clarifies the pre-`numpy` comment (`"Default unset/empty BLAS/OpenMP thread pools to 1 BEFORE importing numpy ... (while honoring explicit non-empty external settings if set)"`) matching `if not os.environ.get(_blas_env):` (`:32`), synced with `REPORT.md:4` (`"in-script default single-thread BLAS pin"`), backed by fail-closed `rss_mib <= 100.0` (`:1873`, observed `57.61–66.93 MiB` under `env -u`). |

---

## 4. R3 Regression & Soundness Summary (`0 P0 | 0 P1 | 0 P2`)

- **Lean `4.36.0` (`BW16Hadamard.lean` `1,748L` + `VerifyAxioms.lean` `65L`):** All **`58/58`** public theorems independently audited by `qwen4-max` and replayed live (`lake build` + `VerifyAxioms.lean` + `leanchecker --fresh`), with `0` regressions, `0` forbidden axioms/tactics, `lake-manifest.json` `"packages": []`, and `lean-toolchain` `leanprover/lean4:v4.36.0`.
- **Python Oracle & Security (`verify_bw16_had16.py` `1,939L`):** All newly added helpers (`_eval_quantizer_cell`, `_sha256_regular_file`, `_verify_report_parity`, `clip_7p0_vol_ablation`) plus `_read_regular_file_nofollow` (`O_DIRECTORY | O_NOFOLLOW` + pre/post `fstat`), `_write_bytes_atomic_nofollow` (`O_CREAT | O_EXCL | O_NOFOLLOW`), strict JSON guards (`object_pairs_hook=_reject_dup_keys`, `parse_constant=_reject_nonfinite_const`, `allow_nan=False`), exact-$\mathbb{Q}$ LLL/Fincke–Pohst/CVP proofs (`180` optimality proofs + `3` R5 controls), and vendored Selenite receipt attribution passed both external inspection and live execution with zero defects (`P0: 0 | P1: 0 | P2: 0`).
- **Final Verdict:** **`PASS`** — `EXP-P387-BW16-HAD16` (`$HOME/Projects/expedition/studies/p387_bw16_had16/`) clears R3 with **`P0: 0 | P1: 0 | P2: 0`** and zero open blockers.
