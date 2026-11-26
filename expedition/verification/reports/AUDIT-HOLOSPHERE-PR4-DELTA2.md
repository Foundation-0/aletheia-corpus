# External 2-Family Delta2 Audit (`AUDIT-HOLOSPHERE-PR4-DELTA2`: `F1-bis` Closure)

- **Date (UTC):** `2026-11-26T07:53Z`
- **Repository & Commit Audited (Isolated Read-Only Snapshot):** `Moissanite-Labs/holosphere` `PR #4` branch `feat/holosphere-v3-e2e-cuda-engine` at `HEAD = dede69cb397bd0b173074987a47752bf0e67cc87` (delta `acdf7cc0330a..dede69cb397b` after `#3485` / `#3489`)
- **Prior Audit:** `verification/reports/AUDIT-HOLOSPHERE-PR4-DELTA.md` (`9/9` `F1`–`F9` closed at `acdf7cc0330a`, holding PR solely for `F1-bis`)
- **External CLIs & Provenance (`SOP-11` Zero-Model-Pollution Prompts, CPU-Only):**
  - Reviewer 1 (Anthropic): `claude 2.1.332` (`--effort medium` + resumed `b37571e3-2693-4d14-b520-cce80e2df4f3`, `RC=0`, `5,271 B`) -> **`PASS`** (`F1-bis: PASS`, `PR #4: PASS`, `0` Blockers)
  - Reviewer 2 (xAI): `grok 1.0.92 -m grok-4.7-build-fast` (`--reasoning-effort low`, resumed `01a216cd-0b5b-7b90-8ff2-40322fc99998`, `RC=0`, `5,218 B`) -> **`PASS`** (`F1-bis: PASS`, `PR #4: PASS`, `0` Blockers)
- **Overall Verdict:** **`PASS` (`10/10` Findings Closed; `0` Blockers; Ready for PR Push / Ready-for-Review)**

---

## 1. Verified `F1-bis` Closure (`acdf7cc0330a..dede69cb397b`)

1. **C ABI Bounds Guard (`holosphere/kernels/csrc/holosphere_v3_infer_sm86.cu:994-1000`, `dd79c5d220e533e1d84cf789710fc2adb975f9357cc484255b9abc10d35b057d`):**
   - `launch_v3_infer_tied_fwht256_lm_head(const float* x_in, float* logits_out, float logit_scale, int d_model, int vocab_size, cudaStream_t stream)` enforces `if (d_model != 512 || vocab_size < 256) return -1;` fail-closed BEFORE launching `v3_infer_tied_fwht256_lm_head_sm86<<<1, 512, 0, stream>>>`.
   - Rejects all `d_model != 512` (including `0`/negative) and all `vocab_size < 256` (including `0`/negative); kernel body (`:873-918`) unchanged: reads `x_in[0..511]` and writes `logits_out[0..255]` (`warp_id < 8`).
2. **Matching Python ctypes ABI & Bounds Guard (`holosphere/e2e_inference.py:118-121,147-156,534-547`, `9cd762010a8d90347f0dc4dea0070e4e95be172d0bb071318cbd356d34b146fb`):**
   - `argtypes` updated to `[c_void_p, c_void_p, c_float, c_int, c_int, c_void_p]`, `restype = c_int`.
   - `check_tied_fwht256_dims(d_model, vocab_size)` enforces `v3_eng._is_strict_int` (rejecting `bool`), `d_model == 512`, and `vocab_size >= 256` (`code="FWHT_HEAD_DIMS"`), and `enqueue_token_step` checks dims before passing `int(D), int(V)` (`eff_v = 256`, within `x_buf=(D,)`, `logits_buf=(V,)`, `d_rng_u32=(max(V,256),)`, and sampler `1..288` bounds).
   - Repo-wide grep verified ONLY `1` 6-arg callsite (`:537`); zero remaining 4-arg callers.
3. **Regression Tests & Receipt Sync:**
   - `tests/test_e2e_engine_r5.py:52,344-350` (`3bbff40264e70e8f0b85539a34479ae6c389065f085a76ef3bc2b5f9b0509944`): verifies `.cu` contains `"d_model != 512 || vocab_size < 256"` and tests positive `(512, 256)`, `(512, 260)` plus negative `(256, 256)`, `(768, 260)`, `(512, 255)`, `(512, 0)`, `(True, 256)`, `(512, True)` rejections (`FWHT_HEAD_DIMS`).
   - `holosphere/kernels/csrc/ptxas_e2e_engine_zero_spill_receipt.json` (`830766162c455cdcdf88ac3dbcc21078e19353861739f4e9e5779fd57955ea74`): `units.inference_runtime.cu_sha256` updated cleanly to `dd79c5d2...`.

---

## 2. Re-Verification Gate Summary (`100% PASS`, CPU-Only)

- **Offline `nvcc sm_86 -Wall -Wextra -Werror --ptxas-options=-v` + `cuobjdump -sass`:** `0` warnings, **`12/12` `0 B` spills** (`0 B stack frame / 0 B spill stores / 0 B spill loads`; `v3_infer_tied_fwht256_lm_head_sm86`: `15` regs, `1` barrier, `4096 B` smem), `LDL=0, STL=0`, matching receipt (`4248` insns, `SHFL=167, RED_SYS=6, MEMBAR_SYS=9`); `make -s cuda-verify-e2e PYTHON=aletheia-py` **`PASS`** (`16/16` zero-spill).
- **`3`-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `tests/run_all.py` **`33/33 PASS, skipped=0` ×3** (`summary_sha256 = 8c0cf8e62123db8adaf1cd0c1535e88e80f2f82d39e5dacda5bea041d4c6c58a`).
- **`aletheia mutate`:** `holosphere/e2e_inference.py` **`11 / 11 = 100.0%` PASS** (`survived=0`, `truncated=false`, `--work-root . --guards require_ok`; `holosphere/e2e_engine.py` remains `109 / 109 = 100.0%`).
- **`aletheia audit-check --lean-audit --strict-ancestors --safety-scan --strict-unseeded`:** **`PASS`** (`79` files, `47` `.py`, `7` `.json`, `5` Lean files, `0` leaks, `0` findings).

---

## 3. Non-Blocking Advisories (`0` Blockers)

1. `tests/test_e2e_engine_r5.py:347` tests boundary `(512, 255)` and `(512, 0)` without also listing `(512, -1)` (already rejected by both `vocab_size < 256` in C and `vocab_size >= 256` in Python).
2. Null-pointer checks (`x_in`, `logits_out`) and `c_int` upper-range assertions follow existing `holosphere_v3_infer_sm86.cu` launcher convention (Python engine passes live tensor shapes/buffers).
3. Receipt `provenance_note` mentions legacy `"d_model<=512, n_heads<=16"` caps and could optionally mention the new `(D==512, V>=256)` tied-head guard.
