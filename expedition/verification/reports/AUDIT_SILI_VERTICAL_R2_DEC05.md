# Blinded 2-Arch Non-Claude Delta Audit (`SOP-11` / `SOP-11b`): `Moissanite-Labs/sili-vertical` (`R2`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-sili-vert-r2` (`#6507`) per `SOP-11` / `SOP-11b` / `SOP-14` / `SOP-20` (**`H4` STRICT ZERO CLAUDE**, `0` Gemini external auditors, `$0.00` CPU-only local verification, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/sili_vertical_r2_audit/` deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Audited Target (R2 Delta vs R1 `534f36e5`):**
  - Private GitHub repository **`Moissanite-Labs/sili-vertical`** (`isPrivate: true`, kept **private**, Issue `#1` held `[PRE-AUDIT / TEAM-OPEN]` — **`[BLINDED PASS]` NOT posted** due to `3` verified blocking `P1`s).
  - Commit SHA (`main` == `origin/main`): `4dd53f6ac413b2880140d39513e580219767e35a` (parent `534f36e5a0596d94d32423fccb624e38a87c0d3f`; `23` tracked files, `14,203` lines; R2 delta `15` files changed, `+1336/-244` lines; hotfix receipt `scratch/SILI_VERTICAL_HOTFIX_R2_RECEIPT.md` `sha256:0c519099c53f4e2fdb2796361d322741f3bd4ae01b6a80142c2cd6fc2da19bdf`).
- **Final R2 Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 3 | P2: 8` consolidated; **`0` P0 memory-corruption/soundness exploits**; R1 closures: **`4/5` P1 fully CLOSED + `1/5` PARTIAL on NaN input**, **`12/14` P2 fully CLOSED + `2/14` PARTIAL**; `3` concrete blocking `P1`s confirmed via source inspection & live CPU reproduction require a focused R3 hotfix prior to `[BLINDED PASS]`).

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`, blind prompt `0` leaks) | `656.8s`, `rc=0`, `27` turns, `98` tool calls (`76` `read_file`, `22` `grep_search`) | **`NEEDS-FIX`** (`0\|3\|8`) | **All `3/3` `P1`s and `8/8` `P2`s verified directly in source and/or live CPU repro** (`R2-P1-1` CUDA D4/E8/NVFP4 NaN-scale asymmetry; `R2-P1-2` NVFP4 pack NaN divergence & CUDA intra-block corruption; `R2-P1-3` `--expected-sha256-prefix` reads `SHA256SUMS` without hashing archive). |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`, blind prompt `0` leaks) | `101.6s`, `rc=0`, `8` turns, `43` `read_file` calls (`0` bash/write) | **`NEEDS-FIX`** (`0\|1\|1`) | **Independently converged on `R2-P1-1`** (CUDA D4/E8 FP8 NaN scale silent propagation vs CPU/Python rejection) and **`R2-P2-8`** (`hard_thermal_abort` aborts prefetch only while decode continues). Confirmed `0` P0 ABI/lock/shuffle/TOCTOU issues. |
| Council Cross-Check | Host deterministic & targeted source inspection | Locked RO snapshot (`chmod -R a-w audit_ws/`) + isolated RW `work/` copy (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`), hygiene/leak scan, `23/23` `audit-check`, C11 ASan+UBSan, `nvcc` PTXAS + broad `cuobjdump` SASS, Lean `4.36.0` `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh`, C11 ↔ `ctypes` struct & `57/57` arity ABI check, `3x -I` bit-exact (venv + bare Python), CPU microbench, live CPU repros of `R2-P1-2` & `R2-P2-5` | Local CPU `$0.00` | **`NEEDS-FIX`** (`0\|3\|8`) | Confirmed 100% of deterministic gates (`PASS`) and independently verified all `3/3` `P1`s and `8/8` `P2`s (independently discovered `Makefile:50` predicated `@P0 LDL` regex miss matching `qwen4-max` `R2-P2-3`, plus `quant_kernels.c:1112` intermediate multiply order). |

Full verbatim external reviewer critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILI_VERTICAL_R2_CRITIQUES.md` (`aletheia audit-check PASS`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Offline)

| Subsystem / Target | Check | Result / Digest |
| :--- | :--- | :--- |
| **Repo Hygiene (`r2/`, `23` files)** | `WEIGHTS`, `ELF`, `CRLF`, `PYCACHE`, secrets, host paths, internal IDs, `isPrivate` | **`PASS`** (`FILES=23`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `CRLF=0`, `isPrivate=true`, `HEAD == origin/main == 4dd53f6a...`) |
| **Safety & Host Hygiene Scan** | `aletheia audit-check <file> --safety-scan --include-host-hygiene` across all `23` files | **`23/23 PASS`** (`0` leaks, `0` safety findings, `0` bare asserts) |
| **C11 ASan + UBSan** | `make test-cpu` (`-std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`, `halt_on_error=1`, `detect_leaks=1`) | **`PASS`** (`rc=0`, **`stderr == ""` (`0 B`)**) |
| **CUDA `sm_86` PTXAS & SASS** | `make lib` (`nvcc -O3 -arch=sm_86 -maxrregcount=48 -Xptxas -v`) + `make sass-audit` + broad `cuobjdump --dump-sass \| grep -E '\b(LDL\|STL)\b'` | **`18/18` kernels PASS:** `11..48` registers (`<= 48`), `0 B` stack frame, `0 B` spill stores/loads, **`LDL=0 / STL=0`** (incl. predicated; see `R2-P2-3` for `Makefile:50` regex nit) |
| **C11 ↔ `ctypes` ABI Parity** | Compiled C11 `sizeof`/`offsetof` + automated `57/57` `argtypes` arity match vs `sili_vertical.h` | **`PASS`** (`6/6` structs exact: `SvSlqwHeader=168@136`, `SvSlqwMmap=192@24`, `SvEndocrineParams=32`, `SvEndocrineState=12`, `SvTelemetryInput=20`, `SvEndocrineStepOut=32`; `57/57` function arities match) |
| **Lean `4.36.0` Kernel & `leanchecker`** | `lake build` + `lake env lean VerifyAxioms.lean` + `lake env leanchecker --fresh` (`CausalEndocrineGate`, `VerifyAxioms`) + `aletheia audit-check --lean --allow-project-import CausalEndocrineGate` | **`PASS`** (`7` jobs, **`17/17 []` literal axioms**, `leanchecker --fresh PASS` on both modules, `0` findings) |
| **Python `3x -I` Bit-Exact (PyTorch venv, CPU)** | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `tests/test_sili_vertical.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **`3/3 PASS` bit-exact** (`stdout sha256: 3e4822160e468320f4158d45605386d41856e1d68e4dca462c47cb41588dd6cf`, `payload sha256: fdb277db57f8eeb787f2b401334e605c3fa7d28ed89317e70abca1c95f8e602f`, `stderr == ""`, **`30`** R5 controls [`24` core + `6` manifest], `cpu_max_abs_err=8.965e-05`, `lora_e2e_max_abs_err=7.582e-05`) — exact match to receipt |
| **Python `3x -I` Bit-Exact (bare `/usr/bin/python3`)** | `/usr/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `tests/test_sili_vertical.py` | **`3/3 PASS` bit-exact** (`stdout sha256: 0e2413ce282d5b5964991615aff2035322b71ac29833aecd9f642cd1a341a22f`, `stderr == ""`) — exact match to receipt |
| **CPU 3-Pass Microbench** | `/usr/bin/python3 -I -B bench/bench_cold_warm_laptop.py --mode cpu` | **`PASS`** (`rc=0`, `stderr == ""`, `d4=4.00e-06`, `e8=1.37e-05`, `ple=2.70e-05`, `q5=3.67e-08`, `lm_head=4.14e-06`) |
| **Targeted R1/R2 Live CPU Probes** | `P1-2` finite tie (`[9.75, 2.84375, -2.84375, 0...]`), `P2-5`/`P2-6`/`P2-7`, plus `R2-P1-2` (`[nan, 1, ...]`) & `R2-P2-5` (`[2**62]*3`) | Finite tie **`0 B` diff** (`sc=[125]`, `q0=0x37`); `uE5M3 0xFF` & `FP8 0x7F/0xFF` rejected on Py+C11; `alpha=5000` clamp exact (`777==777`). **Confirmed `R2-P1-2`:** `[nan]+[1.0]*15` yields `sc=[0]` (Py) vs `sc=[99]` (C11). **Confirmed `R2-P2-5`:** `detreduce_sum_i64([2**62]*3)` wraps to `-4611686018427387904` (C11) vs `13835058055282163712` (Py). |

*Scope note (Law-4):* Local verification was strictly `$0.00` CPU-only (`CUDA_VISIBLE_DEVICES=""`); live `sm_86` kernel execution from the R2 hotfix receipt (`sha256:660b80a5...`) was not re-run on GPU during this CPU-only audit, while all 18 `sm_86` kernels were re-compiled via `nvcc` and SASS-audited via `cuobjdump`.

---

## 3. Round-1 Remediation Closure Matrix (`5` `P1`s + `14` `P2`s)

| R1 ID | Status | Verification Evidence |
| :--- | :--- | :--- |
| **`P1-1`** (MXFP8 CUDA `0xFF -> -17`) | **CLOSED** | `csrc/quant_kernels.cu:30,33,1317-1343,1995-2020`: warp-uniform `row < M`, `sc_b == 255U`, `__ballot_sync`, `atomicExch(&g_dev_mxfp8_nan_flag, 1)`, mutex-serialized reset/launch/readback/sync returning `SV_ERR_NAN_SCALE (-17)`. |
| **`P1-2`** (`sv_nvfp4_pack_cpu` `val / sc_val`) | **PARTIAL** | Finite tie-boundary parity **CLOSED** (`csrc/quant_kernels.c:598`, `.cu:1702`, `codecs_ref.py:451`; `[9.75, 2.84375, -2.84375, 0...]` live-verified `0 B` diff). **Open on `NaN` inputs (`R2-P1-2`).** |
| **`P1-3`** (`k_nvfp4_pack_dev` odd `total_blks`) | **CLOSED** | `csrc/quant_kernels.cu:1666-1724`: warp-uniform `warp_blk0 >= total_blks`, `active = (blk < total_blks)` predication, `half_mask = (threadIdx.x & 16) ? 0xFFFF0000U : 0x0000FFFFU`, explicit `width=16` on `__shfl_xor_sync`/`__shfl_down_sync`. |
| **`P1-4`** (Manifest & MoE/gather bounds) | **CLOSED** | `slqw4_native_runtime.py:96-150,432-503,633-665` (`require_exact_int`, exact `nbytes`, `lm_head`/`embed_tokens` shape parity, strict permutation `zipf_hot_orders`, MoE shapes & `bpe`); `quant_kernels.c:1147,1185,1306-1345,1382-1399`; `6/6` manifest R5 controls pass. |
| **`P1-5`** (Live NVML wired in e2e decode) | **CLOSED** | `center2_runtime.py:183-186` lock-protected `latest_sample()` wired through `generate_greedy` (`slqw4_native_runtime.py:1878-1881`) -> `_run_moe_layer` -> `_center2_prefetch_next_layers` (`:1517-1570`); `0x404`/`0x448`/`87 C` verified in `test_sili_vertical.py` (`0` chatter). (See `R2-P2-8` on abort semantics.) |
| **`P2-1..5`, `P2-7..11`, `P2-13`, `P2-14`** | **CLOSED (`12/14`)** | All `12` verified in source and deterministic replay (`make sass-audit`, bare `/usr/bin/python3` `3x -I`, `n_hot_slots` + ABI, C11 gather/MoE overflow guards, unified `uE5M3` `0xFF`, Lean `minNat Q_scale alpha` clamp + `uint32`/`int64` checks, `native_bridge.py` length checks, single-open `O_NOFOLLOW` LoRA reader + missing-file fail-closed, `lm_head` `.clone()`, honest `c11_parity_exact` / `_thr_ok_cnt` / README disclosures, `g_cuda_luts_uploaded[64]` + `sv_fits_i32`, `OverflowError` / `sku_id` / tests). |
| **`P2-6`** (FP8 E4M3FN `0x7F`/`0xFF` NaN) | **PARTIAL** | Closed on CPU (`quant_kernels.c:318,389,1115`) & Python (`codecs_ref.py:336,347`); **absent on CUDA D4/E8 kernels and `_load_weights` (`R2-P1-1`).** |
| **`P2-12`** (Bench IC / soak / SHA pin) | **PARTIAL** | IC-driven TTFT, `nvml_sample_window_pad_s`, `SOAK_NO_NVML`, `cuda_soak_burst` return check, and `--verify-payload-crc` closed; **`--expected-sha256-prefix` still reads `SHA256SUMS` without hashing the archive (`R2-P1-3`).** |

---

## 4. Blocking Findings (`P0: 0 | P1: 3` — Exact `file:line` R3 Hotfix Spec)

### `P0` — Critical
- None.

### `P1` — Material Safety / Parity / Integrity Defects (Blocking `[BLINDED PASS]`)

1. **`R2-P1-1` (Panel Consensus: `qwen4-max` + `vibe/mistral-large-4-0` + Verified) — CUDA D4/E8/NVFP4 kernels and `_load_weights()` silently propagate NaN scale bytes (`0x7F`/`0xFF` FP8 E4M3FN, `0xFF` uE5M3) that CPU & Python now reject with `SV_ERR_NAN_SCALE`**
   - **Location:** `csrc/quant_kernels.cu:260, 362, 503, 534, 1159, 1209, 1567, 1622, 1792, 1820`; `src/sili_vertical/slqw4_native_runtime.py:604-626, 637-663`.
   - **Root Cause & Impact:** `c_fp8_lut[0x7F]` / `c_fp8_lut[0xFF]` (`cu:60-61`) and `c_u_e5m3_lut[0xFF]` (`cu:100`) are `NAN`. CPU (`quant_kernels.c:318, 389, 842-846, 1115`) and Python (`codecs_ref.py:336, 347, 474`) fail closed with `SV_ERR_NAN_SCALE` / `FP8_NAN_SCALE` / `NVFP4_NAN_SCALE`, and CUDA `MXFP8_G32` now traps `0xFF` (`cu:1318`). However, all six CUDA D4/E8 kernels (`k_gemv_d4_shift256_xrot`, `k_gemv_e8_xvec`, `k_gemv_d4_shift256_xrot_batched`, `k_gemv_e8_xvec_batched`, `k_moe_hot_gate_up_d4`, `k_moe_hot_down_accum_d4`) and both CUDA NVFP4 attention kernels (`k_nvfp4_sparse_gqa_attn`, `k_nvfp4_gqa_decode_dev`) read scale bytes unconditionally and return `SV_OK`, while `_load_weights` validates ONLY `CODEC_MXFP8_G32` (`:604-609`), uploading D4/E8 weights and hot MoE experts unchecked to VRAM. A corrupt `0x7F`/`0xFF` scale byte in `lm_head.weight` or a hot MoE expert fails closed on CPU (`LMHEAD_CPU_ERR_-17` / `D4_CPU_ERR_-17`) but silently produces `NaN` logits and garbage `argmax` on CUDA, violating CPU==CUDA parity and fail-closed integrity.
   - **Minimal Fix (preserving `sm_86` `<= 48` regs / `0` spill / decode throughput):**
     1. Add fast C11 `sv_validate_fp8_scales_cpu(const uint8_t *w_packed, size_t n_groups, size_t group_stride)` (rejecting `(gp[0] & 0x7FU) == 0x7FU` with `SV_ERR_NAN_SCALE`) and invoke it once per D4/E8 weight tensor and hot MoE expert in `_load_weights()` before CUDA upload (zero per-token decode sync overhead; fail-closed on both CPU & CUDA archives).
     2. Add device-side NaN-scale trapping (`(gp[0] & 0x7FU) == 0x7FU` / `sc == 255U` -> `atomicExch(&g_dev_nan_flag, 1)`) and host wrapper checking/returning `SV_ERR_NAN_SCALE` across the direct CUDA D4/E8/NVFP4 API wrappers (or provide a documented `sv_cuda_validate_fp8_scales_devptr` / non-syncing runtime-validated flag so direct C/CUDA API callers also fail closed by default while keeping `<= 48` regs and `LDL=0/STL=0`), plus CUDA negative-control tests in `tests/test_sili_vertical.py --cuda-parity`.

2. **`R2-P1-2` (`qwen4-max` + Live CPU Repro Confirmed) — NVFP4 packers diverge across Python, C11, and CUDA on `NaN` inputs, and CUDA `k_nvfp4_pack_dev` produces intra-block scale/nibble corruption**
   - **Location:** `csrc/quant_kernels.c:571-577`, `csrc/quant_kernels.cu:1675-1723`, `src/sili_vertical/codecs_ref.py:439-446`, `src/sili_vertical/native_bridge.py:119-122`.
   - **Root Cause & Live Repro:**
     - Live CPU repro on `x = [float("nan")] + [1.0]*15` (`hd=16`): `nvfp4_pack_py` returns `sc=[0], q=7077777777777777` (Python `max()` returns `NaN` when element 0 is `NaN`, mapping `sc_code=0`), whereas C11 `sv_nvfp4_pack_cpu` seeds `amax = 0.0f` and skips `NaN` via `if (a > amax)` -> `sc=[99], q=7077777777777777` (**mismatch `0x00` vs `0x63`**).
     - Worse, in CUDA `k_nvfp4_pack_dev` (`cu:1677-1682`), `if (other > amax) amax = other;` is `false` whenever either operand is `NaN`: the `NaN` lane retains `amax = NaN` (`sc_code = 0`) while the other 15 lanes retain `amax = 1.0f` (`sc_code = 99`), so lanes within the same 16-element block quantize nibbles with **different scales**, and lane `0` writes only its own `sc_code` to `sc_u8[blk]`.
   - **Minimal Fix:** Fail closed on any non-finite input (`!isfinite(val)`) identically across all three packers (`NVFP4_NONFINITE` in `codecs_ref.py`, `SV_ERR_INVALID_ARG` in `sv_nvfp4_pack_cpu`, and ballot-reduced `!isfinite(val)` -> device error flag -> `SV_ERR_INVALID_ARG` in `sv_cuda_nvfp4_pack_devptr`), and add `NaN`/`Inf` parity negative controls to `csrc/test_sili_vertical.c` and `tests/test_sili_vertical.py`.

3. **`R2-P1-3` (`qwen4-max` + Source Verification Confirmed) — `--expected-sha256-prefix` in `bench/bench_e2e_slqw4_3pass.py` reads the sibling `SHA256SUMS` text file without ever hashing `archive_path`**
   - **Location:** `bench/bench_e2e_slqw4_3pass.py:198-218, 337-338, 391`.
   - **Root Cause & Impact:** When `--expected-sha256-prefix` is passed, `run_e2e_3pass_benchmark` parses `archive_path.parent / "SHA256SUMS"` (also without `_read_regular_nofollow_bytes`) and checks `recorded_sha.startswith(expected_sha256_prefix)`. It never computes `hashlib.sha256` over `archive_path` (nor compares `header.payload_sha256` against actual payload bytes, and `verify_payload_crc` defaults to `False`). Modifying any payload byte in `archive_path` while leaving `SHA256SUMS` intact passes `--expected-sha256-prefix` silently and stamps the unverified `recorded_file_sha256` into the signed JSON report.
   - **Minimal Fix:** Stream `hashlib.sha256` over `archive_path` (via single-open `O_NOFOLLOW` regular fd) whenever `expected_sha256_prefix` is requested, verify `computed_sha.startswith(expected_sha256_prefix)` fail-closed, cross-check against `SHA256SUMS` (via `_read_regular_nofollow_bytes`) if present (`ARCHIVE_SHA_MISMATCH` on disagreement), record `computed_file_sha256` explicitly in the report, and add a tampered-archive negative control test.

---

## 5. Non-Blocking Hardening & Editorial Findings (`P2: 8`)

1. **`R2-P2-1` (`src/sili_vertical/center2_runtime.py:232-251`, `qwen4-max` + Verified):** `start_sampling()` releases `self._lock` before creating and starting `self._thread` (`:250-251`), permitting a concurrent double-start race that leaks a sampler thread. Move `self._thread = threading.Thread(...)` and `.start()` inside `with self._lock:`.
2. **`R2-P2-2` (`src/sili_vertical/center2_runtime.py:240-243`, `qwen4-max` + Verified):** `start_sampling()` resets `_samples`, `_thr_ok_cnt`, `_thr_fail_cnt`, but leaves `self._last_sample` populated from a prior pass; `latest_sample()` can return a stale reading across multi-pass runs until the sampler ticks. Reset `self._last_sample = None` on start (and take a fresh `sample_once()` right after or preserve the pre-start sample cleanly).
3. **`R2-P2-3` (`Makefile:46-58`, `qwen4-max` + Council Independent Discovery):** When `NVCC` is empty, `make sass-audit` exits `0` silently without inspecting any SASS; and the grep pattern `^[[:space:]]*/\*.*\*/[[:space:]]+(LDL|STL)` misses predicated spills (`@P0 LDL` / `@!P0 STL`, live-verified `match=False`, though broad `\b(LDL|STL)\b` verified `0` actual spills). Add an `else` branch for missing `NVCC` and allow optional `(@!?P[0-9]+[[:space:]]+)?` before `(LDL|STL)`.
4. **`R2-P2-4` (`csrc/quant_kernels.cu:1305, 1987-1993`, `qwen4-max` + Verified):** Batched wrappers check `sv_fits_i32(B)` / `sv_fits_i32(M)` rather than `B <= 65535` (`sm_86` `gridDim.y` limit) and `M <= INT_MAX / 32` (`int row = (blockIdx.x * blockDim.x + threadIdx.x) >> 5` overflow guard). Bound `B <= 65535` and `M <= INT_MAX / 32`.
5. **`R2-P2-5` (`csrc/quant_kernels.c:945-953`, `native_bridge.py:679-689`, `qwen4-max` + Live CPU Repro):** `sv_detreduce_sum_i64` wraps mod $2^{64}$ (`[2**62]*3 -> -4611686018427387904`) whereas Python/Lean sum over exact $\mathbb{Z}$ (`13835058055282163712`). Permutation invariance holds; document the mod-$2^{64}$ C11 contract or enforce sum bounds.
6. **`R2-P2-6` (`tests/test_sili_vertical.py:1080-1087`, `qwen4-max` + Verified):** `except ImportError` wraps both `import torch` and `test_e2e_slqw4_native_parity()` (which imports `safetensors`), misreporting missing `safetensors` as `{"skipped": "torch_not_installed"}`. Isolate `import torch` in its own `try`/`except`.
7. **`R2-P2-7` (`csrc/quant_kernels.cu:166-178`, `csrc/quant_kernels.c:1112`, `qwen4-max` + Council):** `sv_cuda_reset()` acquires `g_cuda_init_mu` without `g_mxfp8_err_mu` (lock both in consistent order to prevent reset during an in-flight MXFP8 call); in `sv_dequant_d4_shift256_h64_rows_cpu` (`c:1112`), compute `n_rows * (cols / 64U)` instead of `(n_rows * cols) / 64U`.
8. **`R2-P2-8` (Panel Consensus: `vibe/mistral-large-4-0` + `qwen4-max` + Verified, `src/sili_vertical/slqw4_native_runtime.py:1544-1546, 1849, 1909-1912`, `README.md:10, 40`):** `hard_thermal_abort` (`>= 85 C`) halts speculative prefetch (`scale=0.0`) while token generation continues at full speed unless the caller passes `thermal_pace_max_sleep_s > 0.0`. Either rename to `hard_thermal_prefetch_abort` in telemetry/README or halt/pace generation on hard thermal abort (note: logits and 3-pass determinism remain completely unaffected).

---

## 6. Recommended R3 Hotfix & Delta Audit Plan

1. Close **`R2-P1-1`** (load-time D4/E8 FP8 scale scan in `_load_weights` + fail-closed CUDA D4/E8/NVFP4 NaN-scale handling + CUDA negative controls), **`R2-P1-2`** (fail-closed non-finite input guard across Python/C11/CUDA NVFP4 packers + `NaN`/`Inf` regression tests), and **`R2-P1-3`** (real streaming `hashlib.sha256` archive verification in `bench_e2e_slqw4_3pass.py` + tampered-archive negative control), plus low-effort `R2-P2-1..8`.
2. Re-run `make test-cpu` (`stderr == ""`), `make lib` + hardened `make sass-audit` (`18/18` `<= 48` regs, `0` spill, `LDL=0/STL=0`), Lean `4.36.0` + `leanchecker --fresh`, `3x -I` bit-exact (venv & bare Python), live `sm_86` `--cuda-parity` regression, and `aletheia audit-check`.
3. Run fast R3 delta blinded 2-arch non-Claude audit (`qwen4-max` + `vibe/mistral-large-4-0`); upon **`0 P0 | 0 P1` (`PASS`)**, post **`[BLINDED PASS]`** on private `Moissanite-Labs/sili-vertical#1` (keeping repo **private** until PI approves opening public).
