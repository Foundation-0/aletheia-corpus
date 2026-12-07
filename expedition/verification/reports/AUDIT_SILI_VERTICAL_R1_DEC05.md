# Blinded 2-Arch Non-Claude Audit (`SOP-11` / `SOP-11b`): `Moissanite-Labs/sili-vertical` (`R1`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-sili-vertical-r1` (`#6493`) per `SOP-11` / `SOP-11b` / `SOP-14` / `SOP-20` (**`H4` STRICT ZERO CLAUDE**, `0` Gemini external auditors, `$0.00` CPU-only local verification, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/sili_vertical_r1_audit/` deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Audited Target:**
  - Private GitHub repository **`Moissanite-Labs/sili-vertical`** (`isPrivate: true`, kept **private**, issue `#1` untouched — **`[BLINDED PASS]` NOT posted** due to `5` blocking `P1`s).
  - Commit SHA (`main`): `534f36e5a0596d94d32423fccb624e38a87c0d3f` (`23` files, `13,093` lines, local checkout `$HOME/Projects/expedition/repos/sili-vertical/`, receipt `scratch/SILI_VERTICAL_E2E_LIVE_RECEIPT.md` `sha256:f3a87bdfe3ca304c9e2ace8008fe0cd7a383ef9f03e396865dab6d12af7a6d78`).
- **Final R1 Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 5 | P2: 14` consolidated; `0` critical memory-corruption/soundness exploits on the standard `Qwen4-35B-A3B` path, `5` concrete `P1` defects requiring instant hotfix before R2 delta re-audit and `[BLINDED PASS]` stamping).

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`, blind prompt `0` leaks) | `875.1s`, `rc=0`, `45` turns, `53` tool calls (`40` `read_file`, `13` `grep_search`) | **`NEEDS-FIX`** (`0\|4\|12`) | **All `4/4` `P1`s and `12/12` `P2`s verified directly in source** (including live CPU reproduction of `P1-2` NVFP4 float32 tie-boundary mismatch `abs_diff = 0.8125`). Missed half-warp early-exit shuffle UB in `k_nvfp4_pack_dev` (caught by Council cross-check as `P1-3`). |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`, blind prompt `0` leaks) | `101.4s`, `rc=0`, `8` turns, `29` `read_file` calls (`0` bash/write) | **`NEEDS-FIX`** (`0\|1\|3`) | **Independently converged on `P1-1`** (CUDA `MXFP8_G32` `0xFF` UE8M0 NaN scale propagation) and verified `P2-3` (`sv_cuda_moe_hot_dispatch_d4_devptr` missing `hot_slots` upper bound). **Rejected 1 false positive:** flagged `lean/VerifyAxioms.lean` `#print axioms` as "commented out" (`#` is Lean command syntax; live `lake env lean VerifyAxioms.lean` confirmed `17/17 []` axioms). Downgraded `README.md:33` OpenMP note (OpenMP is active per-row inside `gemv_d4_shift256_on_xrot_cpu` for deterministic expert accumulation). |
| Council Cross-Check | Host deterministic & targeted source inspection | Locked RO snapshot (`chmod -R a-w`) + isolated RW `work/` copy (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`), hygiene/leak scan, `aletheia audit-check`, C11 ASan+UBSan, `nvcc` PTXAS + `cuobjdump` SASS, Lean `4.36.0` `lake build` + `VerifyAxioms.lean`, `ctypes`/C11 `sizeof`/`offsetof` ABI check, `3x -I` bit-exact tests, live CPU `P1-2` repro, `k_nvfp4_pack_dev` warp-shuffle audit | Local CPU `$0.00` | **`NEEDS-FIX`** (`0\|5\|14`) | Confirmed all `4` `qwen4-max` `P1`s + `1` consensus `mistral-large-4-0` `P1`, discovered **`P1-3`** (`k_nvfp4_pack_dev` half-warp early exit before `0xFFFFFFFFU` warp shuffles), discovered `P2-2` (bare system `python3` without `torch` fails `test_r5_negative_controls` at `slqw4_native_runtime.py:311`), and verified `100%` of mechanical checks below. |

Full verbatim external reviewer critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILI_VERTICAL_R1_CRITIQUES.md` (`aletheia audit-check PASS`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Offline)

| Subsystem / Target | Check | Result / Digest |
| :--- | :--- | :--- |
| **Repo Hygiene (`r1/`, `23` files)** | `WEIGHTS`, `ELF`, `CRLF`, `PYCACHE`, secrets, host paths, internal IDs, quarantined `Bend2` code | **`PASS`** (`WEIGHTS=0`, `ELF=0`, `CRLF=0`, `PYCACHE=0`, `0` secrets, `0` host paths, `0` internal IDs, `0` `Bend2` code — only provenance disclaimer in `tensor_tile_ic.py:4`) |
| **Safety & Host Hygiene Scan** | `aletheia audit-check <file> --safety-scan --include-host-hygiene` across all `23` files | **`23/23 PASS`** (`0` leaks, `0` safety findings, `0` bare asserts) |
| **C11 ASan + UBSan** | `make test-cpu` (`-std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`, `halt_on_error=1`, `detect_leaks=1`) | **`PASS`** (`rc=0`, **`stderr == ""` (`0 B`)**) |
| **CUDA `sm_86` PTXAS & SASS** | `make lib` (`nvcc -O3 -arch=sm_86 -maxrregcount=48 -Xptxas -v`) + `cuobjdump --dump-sass` (`LDL`/`STL` regex) | **`18/18` kernels verified:** `11..48` registers (`<= 48`), `0 B` stack frame, `0 B` spill stores/loads, **`LDL=0` / `STL=0`** (note `P2-1` on `Makefile:48` `\|\| true`) |
| **C11 ↔ `ctypes` ABI Parity** | Compiled C11 `sizeof`/`offsetof` vs `native_bridge.py` `ctypes.Structure` | **`6/6` exact match:** `SvSlqwHeader=168` (`payload_sha256@136`), `SvSlqwMmap=192` (`hdr@24`), `SvEndocrineParams=32`, `SvEndocrineState=12`, `SvTelemetryInput=20`, `SvEndocrineStepOut=32` |
| **Lean `4.36.0` Kernel Replay** | `lake build` + `lake env lean VerifyAxioms.lean` + `aletheia audit-check VerifyAxioms.lean --lean --allow-project-import CausalEndocrineGate` | **`PASS` (`17/17 []` axioms)** (`CausalEndocrineGate` built in `785ms`, `VerifyAxioms` `124ms`, `0` Lean findings) |
| **Python `3x -I` Bit-Exact (PyTorch venv, CPU-only)** | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `tests/test_sili_vertical.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **`3/3 PASS` bit-exact** (`stdout sha256: 517736962c683b3532ee41afbb9faa328ec0bddc8db1363333ee2860316e497a`, payload `sha256: 34b6cd5e97e8a3753d868180c31cb038da0ab5d7095a0c966e4661dbd6e7a0f5`, `stderr == ""`, **`16/16` R5 controls**, `cpu_token_match_pct=100.0`, `cpu_max_abs_err=8.965e-05`, `lean_c11_discrepancies=0`) |
| **Python `3x -I` (bare `/usr/bin/python3`, no `torch`)** | `python3 {-I -B, -I -O -B, -I -B -W error} tests/test_sili_vertical.py` | **FAIL (`RC=1`, tracked as `P2-2`):** `ModuleNotFoundError: No module named 'torch'` at `slqw4_native_runtime.py:311` inside `test_r5_negative_controls:467` (before checking `kv_cache_mode`) |
| **CPU 3-Pass Microbench** | `python3 -I -B bench/bench_cold_warm_laptop.py --mode cpu` | **`PASS`** (`stderr == ""`, `d4_err=4.00e-06`, `e8_err=1.37e-05`, `ple_err=2.70e-05`, `q5_err=3.67e-08`, `lm_head_err=4.14e-06`) |
| **Strict JSON Edge Probes** | `load_json_strict_bytes` (`1e999`, `1e-999`, `\r`, dup keys, `5000`-digit int, `NaN`, `Infinity`) | **`7/7` rejected fail-closed** with typed `SiliVerticalError` codes |
| **Live 3-Pass Receipt Parity** | `scratch/sili_vertical_live_3pass.json` (`report_sha256: 32f99b8c...`, file `sha256: bc04a8a0...`) vs `README.md` | Telemetry table values (`10.806 / 11.278 / 11.952 tok/s`, `6.9890 GiB`, `0x404`, `161,236->0` `majflt`, `nvml_telemetry_complete=True` 3/3) match JSON; Center-2 prefetch drop `8,656 -> 2,164` was `majflt`-driven (see `P1-5`); `teardown.post_run_nvidia_smi_mib=207` (in-process CUDA context) vs `2 MiB` post-exit (see `P2-14`) |
| **Live `P1-2` CPU Repro** | `nvfp4_pack_py` vs `sv_nvfp4_pack_cpu` on `[9.75, 2.84375, 0, ...]` (`hd=16`) | **CONFIRMED `P1-2`:** `sc_py == sc_c == [125]` (`1.625`), `q_py=3700...` (nibble `3` -> `2.4375`) vs `q_c=4700...` (nibble `4` -> `3.25`), **`abs_diff = 0.8125`** |

---

## 3. Blocking Findings (`P0: 0 | P1: 5` — Exact `file:line` Hotfix Spec)

### `P0` — Critical
- None.

### `P1` — Material Bugs / Safety / Parity / Contract Defects (Blocking `[BLINDED PASS]`)

1. **`P1-1` (Panel Consensus: `qwen4-max` + `mistral-large-4-0` + Verified) — CUDA `MXFP8_G32` device-pointer kernel silently propagates NaN on `0xFF` UE8M0 scale instead of failing closed**
   - **Location:** `csrc/quant_kernels.cu:95, 1268-1314, 1923-1942`; `README.md:33`.
   - **Root Cause:** `c_ue8m0_lut[255]` is initialized to `NAN` (`:95`). `k_gemv_mxfp8_g32_batched` loads `float sc = s_ue8m0[gp[0]]` (`:1292`) without checking `gp[0] == 255U`, and `sv_cuda_linear_mxfp8_g32_devptr` (`:1923-1942`) returns `SV_OK`. By contrast, CPU `sv_gemv_mxfp8_g32_cpu` (`csrc/quant_kernels.c:950-999`) traps `0xFF` and returns `SV_ERR_NAN_SCALE (-17)`. `README.md:33` explicitly claims `MXFP8_G32` fail-closed `0xFF` rejection on the zero-copy device-pointer GEMV/GEMM family. (Real archive loads are mitigated via CPU-side `validate_mxfp8_scales_ptr` at `slqw4_native_runtime.py:475-480`, but the CUDA kernel API itself fails open.)
   - **Hotfix:** Add device-side `0xFF` detection (e.g., per-launch device flag or pre-validation kernel) so `sv_cuda_linear_mxfp8_g32_devptr` (or a dedicated `sv_cuda_validate_mxfp8_scales_devptr` invoked/documented fail-closed) rejects `0xFF` with `SV_ERR_NAN_SCALE (-17)`, and add a CUDA negative-control test mirroring `csrc/test_sili_vertical.c:332-338`.

2. **`P1-2` (`qwen4-max` + Live CPU Repro Confirmed) — C11 `sv_nvfp4_pack_cpu` reciprocal-multiply breaks asserted byte-exact parity with Python and CUDA division**
   - **Location:** `csrc/quant_kernels.c:583, 588` vs `csrc/quant_kernels.cu:1660` & `src/sili_vertical/codecs_ref.py:444` (contract asserted at `tests/test_sili_vertical.py:168`).
   - **Root Cause & Live Repro:** C11 computes `float inv_sc = 1.0f / sc_val; float au = fabsf(val * inv_sc);`, whereas Python and CUDA compute `fabsf(val / sc_val)`. On `[9.75, 2.84375, 0, ..., 0]` (`hd=16`), all three pick `sc_code=125` (`sc_val=1.625`); true quotient `2.84375 / 1.625 = 1.75` is an exact E2M1 tie between `1.5` (nibble `3`) and `2.0` (nibble `4`). Python/CUDA preserve `1.75` -> nibble `3` (`q_py=3700000000000000`, dequant `2.4375`), while C11's rounded `1.0f / 1.625f` gives `1.750000119...` -> nibble `4` (`q_c=4700000000000000`, dequant `3.25`), producing **`abs_diff = 0.8125`**.
   - **Hotfix:** Replace `fabsf(val * inv_sc)` with `fabsf(val / sc_val)` in `csrc/quant_kernels.c:588` (removing `inv_sc` at `:583`) and add `[9.75, 2.84375, 0, ...]` tie-boundary byte-parity test to `tests/test_sili_vertical.py`.

3. **`P1-3` (Council Cross-Check Discovery) — `k_nvfp4_pack_dev` half-warp early exit before `__shfl_*_sync(0xFFFFFFFFU, ...)` triggers CUDA PTX UB / warp deadlock on `sm_86` for odd `total_blks`**
   - **Location:** `csrc/quant_kernels.cu:1628-1682, 2163-2184`.
   - **Root Cause:** `k_nvfp4_pack_dev` maps one 16-lane half-warp per block (`int blk = tid >> 4;`) and returns early at `:1631` (`if (blk >= total_blks) return;`), then executes `__shfl_xor_sync(0xFFFFFFFFU, amax, mask)` (`:1638`) and `__shfl_down_sync(0xFFFFFFFFU, nib, 1)` (`:1674`) with full-warp mask `0xFFFFFFFFU`. `sv_cuda_nvfp4_pack_devptr` (`:2169`) only requires `(hd % 16) == 0`, so any call with odd `total_blks = n_vecs * (hd / 16)` (e.g., `n_vecs=1, hd=16` or `hd=48`) causes lanes `16..31` of the last warp to exit while lanes `0..15` execute `shfl.sync` with `0xFFFFFFFFU` — illegal under Volta+/Ampere (`sm_86`) Independent Thread Scheduling (UB / hang; avoided on `Qwen4-35B-A3B` only because `hd=256 -> hd/16=16` is even).
   - **Hotfix:** Replace `0xFFFFFFFFU` with `const unsigned int half_mask = (threadIdx.x & 16) ? 0xFFFF0000U : 0x0000FFFFU;` at `:1638` and `:1674` (or avoid returning before the shuffles by predicating loads/stores on `blk < total_blks`), and add a `n_vecs=1, hd=16` CUDA pack parity test.

4. **`P1-4` (`qwen4-max` + Verified) — Missing manifest tensor `nbytes`/shape, `lm_head` workspace, and `zipf_hot_orders` domain/uniqueness validation allows OOB reads/writes on CRC-valid malformed archives**
   - **Location:** `src/sili_vertical/slqw4_native_runtime.py:370-385, 419, 469-472, 513-530, 732-746`; `csrc/quant_kernels.c:1290-1315`.
   - **Root Cause:**
     1. Tensor entries use `int(entry[...])` (`:469-472, 513-516`) instead of `require_exact_int`, silently coercing JSON `bool`/float values.
     2. Packed tensor `nbytes` is never cross-checked against shape- and codec-implied byte length (nor MoE `bpe` against `2*interm*(hdim/64)*17` / `hdim*(interm/64)*17`, also unchecked in `csrc/quant_kernels.c:1296-1302`), permitting host mmap OOB read (SIGSEGV) or device OOB read.
     3. `_ws_lm_logits` is sized to `cfg.vocab_size` (`:419`), while `_lm_head_tiled` writes `V = lm_head.shape[0]` (`:732-746`) without asserting `V == cfg.vocab_size` -> **GPU buffer overflow write** if `V > cfg.vocab_size`.
     4. `zipf_hot_orders` (`:370-385`) never checks `0 <= eid < num_exp` or permutation uniqueness; negative `eid` wraps via Python negative indexing (`slots[eid] = slot_i`) and computes `abs_off + eid * bpe` (`:525`), potentially uploading header/manifest bytes into VRAM.
   - **Hotfix:** Validate all manifest integer fields with `require_exact_int`, enforce exact `nbytes == expected_packed_bytes(codec_id, shape)` for every tensor (and validate `gu_bpe`/`dn_bpe` + overflow inside `sv_moe_cold_experts_d4_cpu`), require `lm_head.shape == (cfg.vocab_size, cfg.hidden_size)`, and verify every `zipf_hot_orders[l]` is a strict permutation of `0..num_exp-1` with R5 negative controls.

5. **`P1-5` (`qwen4-max` + Verified) — Center-2 thermal/power homeostasis is unwired in the e2e runtime (`_center2_prefetch_next_layers` uses hardcoded defaults instead of live NVML)**
   - **Location:** `src/sili_vertical/slqw4_native_runtime.py:1369-1386, 1440`; `src/sili_vertical/center2_runtime.py:626-644`; `README.md:10, 24, 40`.
   - **Root Cause:** `_center2_prefetch_next_layers` defaults to `(sm_mhz=1545.0, temp_c=60, throttle_mask=0)` (`:1370`) and its sole caller (`:1440`) passes only `l_idx`. Thus, during live e2e inference, `thermal_or_power_active` and `hard_thermal_abort` in `SomaticCenter2Controller.step_somatic` never receive live GPU clocks/temp/`0x404` throttle telemetry from `NvmlTelemetryMonitor` (only `majflt` drives prefetch; live NVML feedback is wired only in the microbench `bench_cold_warm_laptop.py:570-577`, not the headline e2e path described in `README.md:40`).
   - **Hotfix:** Thread the active `NvmlTelemetryMonitor`'s latest sample (`sm_mhz`, `temp_c`, `throttle_mask`, non-blocking lock read of latest sample) into `Slqw4NativeRuntime.generate_greedy` -> `_run_moe_layer` -> `_center2_prefetch_next_layers` (with a unit test verifying live thermal/throttle scale-down fires during e2e decode), and ensure `README.md` accurately states which mechanisms ran live in the published 3-pass run.

---

## 4. Non-Blocking Hardening & Editorial Findings (`P2: 14`)

1. **`P2-1` (`Makefile:48`, `README.md:53`):** `make sass-audit` appends `|| true`, so it exits `0` even if `LDL`/`STL` spills appear or `cuobjdump` is missing. Replace with `! cuobjdump --dump-sass $(BUILD_DIR)/quant_kernels_cu.o | grep -qE "^\s*/\*.*\*/\s+(LDL|STL)\b"`.
2. **`P2-2` (`README.md:54-56`, `tests/test_sili_vertical.py:467`, `slqw4_native_runtime.py:311`):** `Build & Verify` omits the PyTorch prerequisite for `tests/test_sili_vertical.py`; on bare `/usr/bin/python3` without `torch`, `test_r5_negative_controls` aborts with `ModuleNotFoundError` before validating `kv_cache_mode`. Validate `kv_cache_mode`/`qsa_token_budget` before `import torch` and document the Python/PyTorch environment in `README.md`.
3. **`P2-3` (`csrc/quant_kernels.cu:2125-2129`, `vibe` + Verified):** `sv_cuda_moe_hot_dispatch_d4_devptr` checks `hot_slots[i] < 0` with no `n_hot_slots` upper bound. Pass `n_hot_slots` and reject `hot_slots[i] >= n_hot_slots` with `SV_ERR_BAD_BOUNDS`.
4. **`P2-4` (`csrc/quant_kernels.c:1296-1302`):** `sv_moe_cold_experts_d4_cpu` computes `gu_base_off + (uint64_t)eid * gu_bpe` without overflow guard or checking `gu_bpe`/`dn_bpe` against required D4 row bytes (defense-in-depth at the C API boundary).
5. **`P2-5` (`csrc/quant_kernels.cu:1618,1642` vs `csrc/quant_kernels.c:552`, `codecs_ref.py:428`):** CUDA `k_nvfp4_pack_dev` caps E5M3 scale code at `254`, while CPU/Python allow `255` and unpack kernels treat `255` as finite (`122880.0`). Unify all three (recommended: reserve `0xFF` as NaN sentinel uniformly across CPU/CUDA/Python pack+unpack, clamping pack to `254`).
6. **`P2-6` (`csrc/quant_kernels.c:316,382,1096`):** D4/E8 GEMV and dequant paths do not reject FP8 E4M3FN NaN scale bytes (`0x7F`/`0xFF`), unlike MXFP8 `0xFF`.
7. **`P2-7` (`lean/CausalEndocrineGate.lean:455,500`, `center2_runtime.py:310-348`, `native_bridge.py:596-645`):** Lean `leakyUpdate` assumes `decayAlpha <= 1024` via theorem hypothesis rather than clamping internally (diverges from C11/Python clamp for `decayAlpha > 1024`); `causal_endocrine_step_py` accepts negative ints; `native_bridge.py` does not range-check `0..UINT32_MAX` / `INT64` before `ctypes` packing (silent wrap).
8. **`P2-8` (`src/sili_vertical/native_bridge.py:448-595`):** Bridge helpers (`gemv_*`, `packed_q5_sparse_attn_*`, `gl128`) pass raw buffers to C/CUDA without validating byte lengths against `M`/`K`/`T`/`heads`/`hd`.
9. **`P2-9` (`src/sili_vertical/slqw4_native_runtime.py:409,571-572,2090s`):** LoRA loading uses check-then-open (`_open_regular_nofollow_check` + `safetensors.load_file`, residual symlink TOCTOU) and silently skips a missing explicit `lora_path` (`if lp.exists():`). Open once with `O_NOFOLLOW` + deserialize bytes (`safetensors.torch.load`), and fail closed when an explicit `lora_path` does not exist.
10. **`P2-10` (`src/sili_vertical/slqw4_native_runtime.py:746`):** `_lm_head_tiled` decode path returns a direct view of reusable `self._ws_lm_logits`; clone or document aliasing contract.
11. **`P2-11` (`src/sili_vertical/center2_runtime.py:208,224,435-545,683`; `README.md:41`):** `c11_parity_exact = True` even when `native_engine is None`; `start_sampling` lacks a double-start guard; `sample_once` increments `_thr_ok_cnt` even when clock/power/temp getters return non-zero (`:208-209`); `AsyncDeltaWCtxSlot` and `EmaSimplexMoERouter` are standalone modules not wired into `Slqw4NativeRuntime` yet listed alongside active runtime mechanisms in `README.md:41`.
12. **`P2-12` (`bench/bench_cold_warm_laptop.py:479-505,534`; `bench/bench_e2e_slqw4_3pass.py:196-212,248-266`):** Microbench compiles `ic_sched` without driving kernel launches from it and pads `0.22s` idle sleep for NVML sample count; soak loop runs without thermal cap if NVML fails to open and ignores `cuda_soak_burst` return value; e2e bench skips `expected_sha256_prefix` if `SHA256SUMS` is absent and defaults `verify_payload_crc=False`.
13. **`P2-13` (`csrc/quant_kernels.cu:21-28,1832-2184`):** `ensure_cuda_luts` uses one global `g_cuda_luts_uploaded` flag instead of per-device tracking; devptr wrappers cast `size_t` to `int` without `> INT_MAX` checks; `sv_cuda_reset` calls `cudaDeviceReset()` (hazardous if a PyTorch context is active).
14. **`P2-14` (`src/sili_vertical/codecs_ref.py:89-97,556-590`; `tests/test_sili_vertical.py`; `README.md:10,23`):** `require_finite_float` raises bare `OverflowError` on huge ints; `parse_slqw4_header_py` omits C11's `sku_id in 1..3` check; `README.md` should clarify `5,845 B/tok` steady-state vs `5,922.46 B/tok` at `past_len=65` and `207 MiB` in-process CUDA context vs `2 MiB` post-exit `nvidia-smi`; add tests for CUDA MXFP8 `0xFF`, `use_cache=False` non-mutation, and LoRA e2e parity.

---

## 5. Recommended Hotfix & R2 Delta Plan

1. Fix **`P1-1`..`P1-5`** (and low-effort `P2-1`, `P2-2`, `P2-3`, `P2-4`, `P2-5`, `P2-9`, `P2-11` simultaneously).
2. Re-run `make test-cpu` (ASan+UBSan `stderr == ""`), `make lib` + fixed `make sass-audit` (`LDL=0/STL=0`, `<=48` regs), `3x -I` bit-exact Python tests (including new tie-boundary NVFP4, odd-`total_blks` CUDA NVFP4, CUDA MXFP8 `0xFF`, malformed-manifest bounds, and live-NVML Center-2 tests), and Lean `4.36.0` build.
3. Run `council-sili-vertical-r2` delta blinded 2-arch non-Claude audit (`qwen4-max` + `mistral-large-4-0`); once `0 P0 | 0 P1`, stamp **`[BLINDED PASS]`** on private `Moissanite-Labs/sili-vertical#1` (keeping repo private until PI authorizes public flip).
