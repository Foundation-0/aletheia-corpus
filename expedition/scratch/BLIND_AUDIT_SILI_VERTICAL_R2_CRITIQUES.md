# Verbatim Blinded 2-Arch Non-Claude Critiques: `Moissanite-Labs/sili-vertical` (`R2` Delta)

- **Date (UTC):** `2026-12-05`
- **Target:** `Moissanite-Labs/sili-vertical @ 4dd53f6ac413b2880140d39513e580219767e35a` (R2 delta vs R1 `534f36e5a0596d94d32423fccb624e38a87c0d3f`; locked read-only snapshot, deleted post-audit `SNAP_GONE=1`)
- **Policy:** `SOP-11` / `SOP-11b` / `H4` strict zero-Claude, blinded prompts (`0` model/vendor/tier/CLI/host-path/internal-ID leaks)

---

## 1. Reviewer A — `qwen` CLI (`qwen4-max`)

- **Command:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`)
- **Metrics:** `rc=0`, `elapsed=656.8s`, `27` turns, `98` tool calls (`76` `read_file`, `22` `grep_search`)

## 1. Verdict

**NEEDS-FIX** — `P0: 0 | P1: 3 | P2: 8`

R2 closes the great majority of R1. D1, D3, D4, D5 and 11 of 14 hardening items are genuinely closed in source. Three release-blocking defects remain: a CUDA-wide NaN-scale fail-closed gap (H6), a NaN-input parity break in the very code path D2 was meant to fix, and an inert archive-integrity pin in the e2e harness (H12).

*Method note: this was a static, read-only source audit (no build, no test execution, no GPU). All claims below were read directly from `./r2/`; nothing is inferred from the patch alone.*

## 2. R1 Closure Matrix

| Item | Status | Evidence |
|---|---|---|
| **D1** MXFP8 CUDA `0xFF` | **CLOSED** | `csrc/quant_kernels.cu:30,32,1317-1341,1995-2019`; flag re-zeroed per call at `:1997`; recovery test `tests/test_sili_vertical.py:707-716` |
| **D2** NVFP4 tie parity | **PARTIAL** | Exact division `quant_kernels.c:598`, `.cu:1699`, `codecs_ref.py:451`; clamp≤254 `c:563,585`/`cu:1684,1691`/`py:435,442`. **NaN diverges → P1-02** |
| **D3** warp-uniform exit | **CLOSED** | `quant_kernels.cu:1666-1674` (uniform `warp_blk0`, `active` predication), `:1679,1713` (width=16), `:1715-1720` (gated writes) |
| **D4** manifest/MoE bounds | **CLOSED** | `codecs_ref.py:84`; `slqw4_native_runtime.py:96,131,442,453,493,498`; `quant_kernels.c:1147,1185,1306-1318,1339-1340,1382-1389` |
| **D5** live NVML in decode | **CLOSED** | `center2_runtime.py:183-186`; `slqw4_native_runtime.py:1878-1881,1517-1546,1550-1568,1909-1919` |
| **H1** fail-closed sass-audit | **CLOSED** | `Makefile:45-60` (cuobjdump presence, exit-code, LDL/STL grep) — residual P2-03 |
| **H2** pre-`torch` validation | **CLOSED** | `slqw4_native_runtime.py:379-389` precede `import torch` at `:391`; `README.md:47` |
| **H3** `n_hot_slots` + ABI | **CLOSED** | `quant_kernels.cu:2207,2214-2219,2233-2243`; `sili_vertical.h:309-315` ↔ `native_bridge.py:426-430` (16 params ↔ 16 argtypes, verified) |
| **H4** overflow-safe bpe | **CLOSED** | `quant_kernels.c:1306-1318,1339-1340,1382-1389`; C test `csrc/test_sili_vertical.c:425-431` |
| **H5** unified E5M3 LUT | **CLOSED** | `quant_kernels.c:84-94`; `.cu:91-104`; `codecs_ref.py:202-215` (`[:255]`, `[255]=nan`) |
| **H6** FP8 NaN rejection | **PARTIAL** | CPU `c:318,389,1115` + Py `336,347` ✓; **CUDA absent → P1-01** |
| **H7** Lean clamp + guards | **CLOSED** | `CausalEndocrineGate.lean:455-457,593-608` (`minNat_le_left` at `:150`, `nat_add_sub_of_le` at `:113`); `quant_kernels.c:903`; `native_bridge.py:679-689` |
| **H8** buffer-length checks | **CLOSED** | `native_bridge.py:455-459,478-482,521-526,561-563,596-611,895-899` |
| **H9** `O_NOFOLLOW` reader | **CLOSED** | `slqw4_native_runtime.py:55-90`; per-segment `O_DIRECTORY\|O_NOFOLLOW`, leaf `O_NOFOLLOW\|O_NONBLOCK\|O_CLOEXEC`, `fstat`, size cap, both fds closed in `finally`; missing-LoRA test `tests:828-834` |
| **H10** decode `.clone()` | **CLOSED** | `slqw4_native_runtime.py:881` |
| **H11** honest parity/guards | **CLOSED** | `center2_runtime.py:702,710,268,291,235-239`; `README.md:38`; residual P2-01/02 |
| **H12** bench hardening | **PARTIAL** | IC-driven TTFT `bench_cold_warm_laptop.py:479-540`; pad `:551-556`; `SOAK_NO_NVML` `:815`; burst check `:826`; `ARCHIVE_SHA_MISSING` `bench_e2e:208-212` ✓ — **prefix pin inert → P1-03** |
| **H13** per-device LUTs | **CLOSED** | `quant_kernels.cu:34-49,165-176`; `sv_fits_i32`/`sv_mul_fits_i32` at `:1871,1894,1922,1957,1987,2040,2083,2123,2148-2150,2177,2210,2288,2320`; `sili_vertical.h:225-227` — residual P2-04/07 |
| **H14** finite/sku/tests/docs | **CLOSED** | `codecs_ref.py:89-101,572`; `tests:766-775` (`use_cache=False`), `:836-983` (K=1 LoRA), `:684-716` (CUDA `0xFF`); `README.md:47` |

Lean: 17 theorems, all 17 listed in `lean/VerifyAxioms.lean:3-19`; `#print axioms` correctly used as a command. No `sorry`/`axiom`/`native_decide`. `hormone_step_bibo` retains its (now unused) `alpha ≤ 1024` hypothesis — the conclusion is unchanged and the proof derives the bound from `minNat_le_left`, so this is **not** a weakening.

## 3. Findings

### P0 — none

No memory corruption, soundness break, or silent security bypass found. Specifically cleared: `sv_moe_hot_batch_t.slots[16]`/`weights[16]` (`.cu:1534-1538`) is guarded by `n_hot > 16U` (`.cu:2207`); every `__ballot_sync`/`__shfl_*_sync(0xFFFFFFFF,…)` is preceded only by warp-uniform exits (`row`, `warp_blk0`, `ei` are all warp-invariant); `half_mask` uses `threadIdx.x & 16`, which equals `lane & 16` because bit 4 survives `& 31` — correct for all four warps of the 128-thread block.

### P1

**R2-P1-01 — CUDA backends silently accept the NaN scale bytes that CPU/Python now reject (H6 open on CUDA).**
`csrc/quant_kernels.cu:260, 362, 1159, 1209, 1567, 1622` read `float sc = s_fp8[gp[0]];` with no `(gp[0] & 0x7F) == 0x7F` test; `:503, 534, 1792, 1820` read `s_ue5m3[ksc_t[…]]`/`s_ue5m3[vsc_t[…]]` with no `== 255` test, and `c_u_e5m3_lut[255] = NAN` (`.cu:104`). CPU counterparts reject at `quant_kernels.c:318, 389, 842-846, 1115`; Python at `codecs_ref.py:336, 347, 474`.
*Repro:* a `.slqw v4` archive whose `lm_head.weight` (E8_H64) group scale byte is `0xFF`. Shape/nbytes are valid, so `_validate_manifest_tensor_entry` passes; `_load_weights` (`slqw4_native_runtime.py:604-609`) validates **MXFP8 only**, so the D4/E8 tensor is uploaded unchecked via `copy_to_cuda_devptr` (`:622-625`). CPU → `LMHEAD_CPU_ERR_-17`; CUDA → `k_gemv_e8_xvec_batched` produces NaN logits and a garbage argmax. Same for hot MoE experts (`k_moe_hot_gate_up_d4`) vs `sv_moe_cold_experts_d4_cpu`.
*Impact:* breaks the fail-closed contract and the README's CPU==CUDA token-parity claim; a malformed archive is rejected on one backend and silently mis-decoded on the other.
*Minimal fix:* replicate the MXFP8 pattern (`.cu:1317-1341`) — per-kernel `if ((gp[0] & 0x7FU) == 0x7FU)` / `if (sc == 255U)` → `atomicExch(&g_dev_nan_flag, 1)`, then reset/readback/`SV_ERR_NAN_SCALE` in the six wrappers. Cheaper interim fix: scan every 17th/33rd byte of D4/E8 tensors in `_load_weights` and fail closed before upload on both backends.

**R2-P1-02 — D2 parity breaks on NaN input: C11 vs Python/CUDA emit different scale bytes.**
`quant_kernels.c:571-577` seeds `amax = 0.0f` and uses `if (a > amax)`, so NaN never wins → `amax` = max of the finite lanes. `codecs_ref.py:439` uses `max(abs(val) for val in blk)`, which **returns NaN when NaN is the first element**. `quant_kernels.cu:1676-1681` reduces with `if (other > amax)`, so the NaN lane keeps NaN while its 15 peers keep the finite max — the block's lanes compute *different* `sc_code`, and `sub == 0` (`:1719`) writes the NaN lane's.
*Repro:* `x = [float('nan')] + [1.0]*15`, `n_vecs=1`, `hd=16`. C11: `amax=1.0` → `target=0.16667` → `sc_code=99`. Python: `amax=nan` → `_nearest_lut_idx` (`:286`) binary-searches all-False → `sc_code=0`. CUDA: lane 0 → `0`, written. Result `sc_u8 = b'\x63'` (C11) vs `b'\x00'` (Python/CUDA). Reachable because `_to_f32_array` (`native_bridge.py:119-122`) does **not** reject non-finite values, and NaN activations can arrive via R2-P1-01.
*Impact:* the byte-exact pack parity D2 was opened to guarantee does not hold for NaN; CUDA is additionally intra-block inconsistent.
*Minimal fix:* reject non-finite inputs identically in all three packers (`require(all(math.isfinite(v)…), "NVFP4_NONFINITE", …)` in `nvfp4_pack_py`; `isfinite` loop in `sv_nvfp4_pack_cpu`; a ballot-flagged `!isfinite(val)` in `k_nvfp4_pack_dev`), or make C11 seed `amax` from `xb[0]` and use the same NaN-propagating reduction as CUDA.

**R2-P1-03 — `--expected-sha256-prefix` verifies the `SHA256SUMS` text record, never the archive.**
`bench/bench_e2e_slqw4_3pass.py:199-217` reads the sidecar, picks `parts[0]` for the matching filename, and asserts `recorded_sha.startswith(expected_sha256_prefix)`. The archive bytes are never hashed. `payload_sha` (`:198`, from the header) is recorded at `:337` but never compared to a computed digest, and `verify_payload_crc` defaults to `False` (`:153`).
*Repro:* flip any payload byte in `siliqwen4_b2.slqw`, leave `SHA256SUMS` untouched, run with `--expected-sha256-prefix 94ee72a8`. The pin passes and the report advertises the pinned SHA. Even with `--verify-payload-crc`, an edit that also updates the header CRC32 passes.
*Impact:* the harness's only strong content-integrity control is inert; the README's headline SHA-256 is not enforced by the run that cites it.
*Minimal fix:* stream `hashlib.sha256` over `archive_path` and assert the digest against `expected_sha256_prefix`; keep the `SHA256SUMS` lookup as a secondary cross-check (and read it through `_read_regular_nofollow_bytes`).

### P2

- **R2-P2-01** `center2_runtime.py:232-251` — the `NVML_ALREADY_STARTED` guard runs under `_lock`, but `self._thread = threading.Thread(...)` / `.start()` happen *after* the lock is released (`:250-251`). Two concurrent `start_sampling()` calls both pass the guard and leak a sampler thread. Fix: create and start the thread inside the same `with self._lock:` block.
- **R2-P2-02** `center2_runtime.py:240-243` clears `_samples`/`_thr_ok_cnt`/`_thr_fail_cnt` but not `_last_sample` (`:128`, set at `:229`). `latest_sample()` (`:183-186`) can return the previous session's sample until the worker produces a new one — relevant to the shared monitor across the three bench passes. Fix: `self._last_sample = None` in the reset block.
- **R2-P2-03** `Makefile:45-60` — when `NVCC` is empty the whole `ifneq` body is skipped and `sass-audit` exits 0 silently, so CI gets a green "audit" with no CUDA object examined. Also the ERE `^[[:space:]]*/\*.*\*/[[:space:]]+(LDL|STL)` cannot match a predicated spill (`@!P0 LDL …`). Fix: emit an explicit `SKIPPED`/failure when `NVCC` is empty, and allow an optional `@!?P[0-9] ` prefix before the opcode.
- **R2-P2-04** `quant_kernels.cu:1987-1993` — `sv_fits_i32(B)` permits `B` up to `INT_MAX`, but `dim3 grid(…, (unsigned)B)` exceeds the architectural `gridDim.y` limit of 65535; and `:1305` computes `blockIdx.x * blockDim.x + threadIdx.x` in `int`, which overflows for `M ≳ 2^26`. Both fail closed via `cudaGetLastError`/are unreachable at laptop VRAM sizes, but contrast with the explicit `total_blks > INT_MAX/16` guard at `:2290`. Fix: bound `B <= 65535` and `M <= INT_MAX/32`.
- **R2-P2-05** `quant_kernels.c:945-953` accumulates in `uint64_t` and returns `(int64_t)acc` (mod 2⁶⁴), while `center2_runtime.py:402` sums exact Python ints and the Lean spec is over `Z`. `native_bridge.py:679-689` range-checks each *element* but not the *sum*. Repro: `detreduce_sum_i64([2**62]*3)` → `-2**62` (C11) vs `3*2**62` (Python). Permutation invariance still holds, so the theorem is intact; only the value diverges on overflow. Fix: document the modular contract or add an overflow check.
- **R2-P2-06** `tests/test_sili_vertical.py:1086-1087` — `except ImportError` also catches a missing `safetensors` (imported at `:837`) and reports `{"skipped": "torch_not_installed"}`, silently skipping the whole e2e suite under a wrong reason. Fix: import `torch` in its own `try`, and let the `safetensors` import fail loudly or report its own skip reason.
- **R2-P2-07** `quant_kernels.cu:165-176` — `sv_cuda_reset()` takes only `g_cuda_init_mu`, not `g_mxfp8_err_mu`, so `cudaDeviceReset()` can destroy the context under an in-flight MXFP8 launch (`:1995-2014`). The constraint is documented (`sili_vertical.h:225-227`) but not enforced. Fix: acquire `g_mxfp8_err_mu` around the reset.
- **R2-P2-08** `slqw4_native_runtime.py:1544-1546` — `hard_thermal_abort` (≥85 °C, `center2_runtime.py:650`) only aborts *prefetch*; decode continues, and pacing is opt-in (`thermal_pace_max_sleep_s` defaults to `0.0`, `:1849`, used at `:1909-1912`). A GPU at the abort threshold keeps decoding at full rate. Fix: default the pace to a non-zero cap, or halt generation on hard abort. Note the abort does **not** perturb logits — `optional_loop_scale` feeds only prefetch/pacing, never model math — so the 3-pass bit-exact determinism claim is unaffected.

## 4. Suggested order of work

1. R2-P1-01 (CUDA NaN-scale rejection, or load-time D4/E8 scale scan) — restores the fail-closed contract on the live GPU path.
2. R2-P1-02 (finite-input guard in all three NVFP4 packers) + a NaN/Inf byte-parity regression alongside the existing tie/extreme cases at `tests:186-201`.
3. R2-P1-03 (hash the archive, not the sidecar).
4. P2 batch; add a concurrent-`start_sampling` test and a `B > 65535` negative control.

Re-verify with `make test-cpu`, `make sass-audit`, `python3 -I -B tests/test_sili_vertical.py` (bare and with `torch`), and `--cuda-parity` on `sm_86`.

---

## 2. Reviewer B — `vibe` CLI (`mistral-large-4-0`)

- **Command:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`)
- **Metrics:** `rc=0`, `elapsed=101.6s`, `8` turns, `43` `file_system.read_file` calls (`0` bash/write)

All ranges verified. Compiling the audit report.

---

# Adversarial Audit Report — Round 2 Delta (`sili-vertical`, commit `4dd53f6`)

## 1. Verdict

**NEEDS-FIX** — `P0: 0 | P1: 1 | P2: 1`

All 5 Round-1 critical closures (D1–D5) and all 14 hardening closures (H1–H14) are verifiably present in source. One genuine CPU-vs-CUDA parity gap remains on the CUDA D4/E8 paths (P1), plus one documentation/semantics nit (P2).

## 2. R1 Closure Matrix

| ID | Status | Evidence |
|---|---|---|
| D1 | CLOSED | `r2/csrc/quant_kernels.cu:1315-1345` (`sc_b == 255U` → `__ballot_sync` → `atomicExch(&g_dev_mxfp8_nan_flag,1)` → NAN out); host `sv_cuda_linear_mxfp8_g32_devptr` `cu:1990-2028` (`g_mxfp8_err_mu` lock, `cudaMemcpyToSymbolAsync` zero, launch, `cudaMemcpyFromSymbolAsync`, `cudaStreamSynchronize`, `SV_ERR_NAN_SCALE`) |
| D2 | CLOSED | exact `val / sc_val` division in C11 `quant_kernels.c:597-600`, CUDA `cu:1716`, Python `codecs_ref.py:451`; tie-boundary regression sc=125/q=0x37 in `test_sili_vertical.c:376-383` and `tests/test_sili_vertical.py:173-180` |
| D3 | CLOSED | `cu:1668-1673` warp-uniform `warp_blk0 >= total_blks` exit, `active = (blk < total_blks)` predication, `half_mask` + `width=16` `__shfl_xor_sync`/`__shfl_down_sync`; odd-blk cases (1,3,17,33,...) in `tests/test_sili_vertical.py:880-905` |
| D4 | CLOSED | `_validate_manifest_tensor_entry` `slqw4_native_runtime.py:120-143` (`require_exact_int`, exact nbytes, bounds); `lm_head`/`embed_tokens` shape == `(vocab,hidden)` at `runtime.py:450-470`; strict `zipf_hot_orders` permutation at `runtime.py:487-520`; C11 `bpe`/`UINT64_MAX` guards `quant_kernels.c:1305-1320`, gather guards `c:1145-1150,1186-1191` |
| D5 | CLOSED | `center2_runtime.py:189-192` lock-protected `latest_sample()`; wired `generate_greedy` (`runtime.py:1830-1834`) → `_run_moe_layer` (`runtime.py:1620,1700`) → `_center2_prefetch_next_layers` (`runtime.py:1513-1520`); smooth scale-down + hard abort asserted in `tests/test_sili_vertical.py:838-880` |
| H1 | CLOSED | `Makefile:43-56` fail-closed `sass-audit` (cuobjdump presence check, LDL/STL grep, exit 1) |
| H2 | CLOSED | pre-`torch` validation `runtime.py:378-386` before `import torch` at `runtime.py:388`; README prereqs `README.md:60-62` |
| H3 | CLOSED | `n_hot > 16` dim check + `hot_slots[i] >= n_hot_slots` → `SV_ERR_BAD_BOUNDS` at `cu:2141-2161`; ABI argtypes `native_bridge.py:429-433` |
| H4 | CLOSED | `quant_kernels.c:1145-1150,1186-1191,1305-1320,1380-1390` overflow/bpe guards |
| H5 | CLOSED | E5M3 `0xFF`=NaN sentinel: C11 `c:86-105,633-636`, CUDA `cu:96-102`, Py `codecs_ref.py:204-214,475-477` |
| H6 | **PARTIAL** | CPU `(gp[0] & 0x7F) == 0x7F` checks `c:318,388,1111`; Py `codecs_ref.py:334,346`; **CUDA D4/E8 kernels missing the check — see P1** |
| H7 | CLOSED | Lean `leakyUpdate` `minNat Q_scale alpha` `CausalEndocrineGate.lean:452-455` + BIBO theorems `:592-625`; uint32 bounds `center2_runtime.py:322-325` |
| H8 | CLOSED | `native_bridge.py` `W_LEN`/`X_LEN`/`NVFP4_Q_LEN`/`Q5_*_LEN` checks (`bridge.py:465-640`) |
| H9 | CLOSED | single-open `O_NOFOLLOW` walk `runtime.py:56-91`; fail-closed missing `lora_path` test `tests/test_sili_vertical.py:951-957` |
| H10 | CLOSED | `runtime.py:880` `return self._ws_lm_logits.view(1, 1, V).clone()` |
| H11 | CLOSED | `c11_parity_exact` None-vs-True honesty `center2_runtime.py:707-716`, test `tests:255-262`; README disclaimers `README.md:17-19` |
| H12 | CLOSED | IC-driven TTFT `bench_cold_warm_laptop.py:472-545`; fail-closed soak `bench_cold_warm_laptop.py:810-830`, `bench_e2e_slqw4_3pass.py:251-270` |
| H13 | CLOSED | `g_cuda_luts_uploaded[64]` + device-bounds check `cu:38-52`; `sv_fits_i32`/`sv_mul_fits_i32` `cu:13-18`; `sv_cuda_reset` doc `sili_vertical.h:226-229` |
| H14 | CLOSED | `OverflowError` catch `codecs_ref.py:96-98`; `sku_id` 1..3 `codecs_ref.py:574`; new R5/CUDA tests; README accuracy reviewed |

## 3. Findings

### P1 — CUDA D4/E8 kernels silently propagate FP8 NaN scales instead of fail-closed rejection
- **ID:** P1-CUDA-D4E8-NAN
- **Location:** `r2/csrc/quant_kernels.cu:1158` (`k_gemv_d4_shift256_xrot_batched`: `float sc = s_fp8[gp[0]];`) and `r2/csrc/quant_kernels.cu:1209` (`k_gemv_e8_xvec_batched`: `float sc = s_fp8[gp[0]];`)
- **Failure mode:** `c_fp8_lut[0x7F]` and `c_fp8_lut[0xFF]` are NAN (`cu:66-68`), and both kernels load the scale unconditionally — no `(gp[0] & 0x7F) == 0x7F` test, no ballot/flag. CPU (`quant_kernels.c:318,388,1111`) and Python (`codecs_ref.py:334,346`) return `SV_ERR_NAN_SCALE`/`FP8_NAN_SCALE` for the same bytes. These CUDA kernels back `sv_cuda_linear_e8_h64_devptr`, `sv_cuda_linear_d4_shift256_h64_devptr`, and `sv_cuda_tiled_lm_head_devptr`, so a corrupt `lm_head`/MoE weight on the GPU path yields silent NaN logits (argmax over NaNs is arbitrary) instead of an error — a direct CPU-vs-CUDA parity gap that contradicts the H6 claim and the README's "fail-closed 0xFF NaN scale rejection … on both CPU and CUDA" (`README.md:44`).
- **Exact fix:** mirror the MXFP8 pattern — in both kernels test `if ((gp[0] & 0x7FU) == 0x7FU) nan_found = 1;`, add `if (__ballot_sync(0xFFFFFFFFU, nan_found != 0) != 0U) { if (lane == 0) { atomicExch(&g_dev_mxfp8_nan_flag, 1); y[...] = NAN; } return; }`, and extend the host wrappers' existing `g_mxfp8_err_mu` zero/launch/read/sync block (currently only in `sv_cuda_linear_mxfp8_g32_devptr`, `cu:1996-2024`) to the E8/D4 wrappers, returning `SV_ERR_NAN_SCALE`.

### P2 — "hard thermal abort" does not halt generation, only the prefetch/optional loop
- **ID:** P2-ABORT-SEMANTICS
- **Location:** `r2/src/sili_vertical/slqw4_native_runtime.py:1541-1545` (abort returns `ctrl` with `headroom_q=0`; `_run_moe_layer` ignores it and decode continues), `README.md:15`
- **Impact:** on a ≥85 °C-class sample the run reports `center2_hard_thermal_aborts > 0` and scale 0.0 but keeps generating tokens; only prefetch and the optional loop are killed. Tests (`tests/test_sili_vertical.py:872-880`) encode this behavior, so it is consistent, but the README wording overstates it.
- **Exact fix:** either rename the reported flag to `hard_thermal_prefetch_abort` in README/telemetry, or make `generate_greedy` break the decode loop when `center2_hard_thermal_aborts` increments.

No P0 issues found: no ABI mismatches, no missing `cudaGetDevice` bounds (checked at `cu:44-47`), no mutex deadlock (single lock ordering init → err), no OOB in `k_nvfp4_pack_dev` half-warp shuffles, no TOCTOU in the LoRA/archive reader.
