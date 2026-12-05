# Verbatim Blinded 2-Arch Non-Claude Critiques: `Moissanite-Labs/sili-vertical` (`R1`)

- **Date (UTC):** `2026-12-05`
- **Target:** `Moissanite-Labs/sili-vertical @ 534f36e5a0596d94d32423fccb624e38a87c0d3f` (locked read-only snapshot, deleted post-audit `SNAP_GONE=1`)
- **Policy:** `SOP-11` / `SOP-11b` / `H4` strict zero-Claude, blinded prompts (`0` model/vendor/tier/CLI/host-path/internal-ID leaks)

---

## 1. Reviewer A — `qwen` CLI (`qwen4-max`)

- **Command:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`)
- **Metrics:** `rc=0`, `elapsed=875.1s`, `45` assistant turns, `53` tool calls (`40` `read_file`, `13` `grep_search`)

Audit complete — all 17 critical files (13k+ lines) read in full via ≤500-line slices, plus Lean build config. Findings below are verified directly in source with exact line numbers; one float32 parity repro was derived analytically. No code was executed or modified (read-only, plan mode).

---

# Adversarial Audit Report — `sili-vertical` @ `534f36e5`

## 1. Verdict

**NEEDS-FIX** — `P0: 0 | P1: 4 | P2: 12`

No critical memory-UB/soundness hole was found in the normal operating paths: the mmap reader is genuinely fail-closed, CUDA warp shuffles use warp-uniform exits with valid masks, MoE hot/cold overlap is stream-ordered and race-free, and all 17 Lean theorems are constructively proved with no `sorry`/`axiom`/`native_decide` (grep-verified; toolchain `v4.36.0` matches). The four P1s are a CUDA fail-closed parity gap, a constructible NVFP4 pack bit-parity violation, missing manifest semantic bounds validation, and an unwired Center-2 thermal feedback claim.

*Verification limits (read-only):* Lean was not compiled (`lake build`), SASS was not dumped, and benchmarks/tests were not run. Numerical claims (8.97e-05 / 8.30e-05, 11.40 tok/s, `LDL=0`) are therefore assessed for mechanism/plausibility, not re-measured.

## 2. Findings by Severity

### P1 — Material Bug / Parity / Honesty / Contract

**P1-1 — CUDA MXFP8 GEMV/GEMM does NOT reject `0xFF` UE8M0 NaN scale (CPU does; README claims it for the devptr family).**
- `csrc/quant_kernels.cu:1268-1311` (`k_gemv_mxfp8_g32_batched`), scale read at **1292**: `float sc = s_ue8m0[gp[0]];` — no `gp[0]==255` guard anywhere in the `.cu` (grep-confirmed). `c_ue8m0_lut[255]=NAN` → `acc=NaN` → `y=NaN`, wrapper returns `SV_OK`.
- CPU rejects: `csrc/quant_kernels.c:971` (gemv) and `:1072` (validate) → `SV_ERR_NAN_SCALE (-17)`.
- `README.md:33` explicitly claims "`MXFP8_G32` with fail-closed `0xFF` UE8M0 NaN scale rejection" for the zero-copy device-pointer GEMV/GEMM.
- **Trigger:** any devptr caller passing a packed buffer with a `0xFF` group scale. **Impact:** silent NaN logits (argmax→0), CPU/CUDA fail-closed parity break, false README guarantee. Mitigated only for real archives by load-time `validate_mxfp8_scales_ptr` (`slqw4_native_runtime.py:480`), which does not cover the kernel API itself or non-mmap devptr users.
- **Fix:** add `if (gp[0]==255U) { nan_flag=1; }` per group (or pre-scan) and return `SV_ERR_NAN_SCALE` from `sv_cuda_linear_mxfp8_g32_devptr`; add a CUDA negative control mirroring `test_sili_vertical.c:332-338`.

**P1-2 — C11 NVFP4 pack uses reciprocal-multiply; Python/CUDA use division → constructible byte-parity violation of an asserted test contract.**
- `csrc/quant_kernels.c:583` `float inv_sc = 1.0f / sc_val;` and `:588` `float au = fabsf(val * inv_sc);`
- vs `csrc/quant_kernels.cu:1660` `fabsf(val / sc_val)` and `src/sili_vertical/codecs_ref.py:444` `min(abs(val / sc_val), 6.0)`.
- Contract asserted at `tests/test_sili_vertical.py:168` (`NVFP4_PACK_BIT_PARITY`, byte-for-byte).
- **Concrete repro (float32-exact):** 16-value block, `amax=9.75` → target `1.625` → scale code 125 (`sc_val=1.625`, identical in all three). For `val=2.84375`: true quotient `1.75` (exact E2M1 tie between 1.5 and 2.0). Python/CUDA division yields `au=1.75` → tie kept → **nibble 3**. C `fl(1/1.625)=0.61538463831` (rounded up, rel err ≈ 3.73e-8); `fl(2.84375 × that) = 1.75000011921` (> tie, exceeds half-ulp 5.96e-8) → **nibble 4**. Dequant differs by `0.5×1.625 = 0.8125` ≫ 5e-4 tolerance; can flip greedy tokens. Ordinary magnitudes — the random-uniform test data merely avoids exact ties.
- **Fix:** compute `au = fabsf(val / sc_val)` in `sv_nvfp4_pack_cpu` (match Py/CUDA); add a tie-boundary pack parity unit test.

**P1-3 — Runtime never cross-validates tensor `nbytes` against shape-implied packed size (nor `V` vs workspace, nor `hot_orders` domain) → OOB reads/writes on a CRC-valid malformed archive.**
- `src/sili_vertical/slqw4_native_runtime.py:469-471` uses `int(entry["offset"/"nbytes"/"codec_id"])` — accepts JSON `true`→1 and floats→truncation (`require_exact_int` is used for architecture but **not** tensor entries).
- MoE: `:517-518` `bpe = nbytes // n_exp` with only a divisibility check; no `bpe == (hdim/64)*17*2*interm` verification. `sv_moe_cold_experts_d4_cpu` / hot dispatch then read `M*row_bytes` from a slice of `bpe` → host read past mmap end (SIGSEGV) or device OOB read.
- Linear: `_linear_packed` checks `shape[1]==K` but not `nbytes == M*(K/64)*bpg`.
- lm_head: `_ws_lm_logits` allocated `cfg.vocab_size` (`:419`) but decode writes `V = lm_head.shape[0]` (`:746` path) → **device OOB write** if `V > cfg.vocab_size`.
- `hot_orders`: `:374` `[int(x) ...]` with no `0 ≤ eid < num_exp` / uniqueness check; `:383` `slots[eid] = slot_i` silently mis-assigns on negative `eid` (Python negative indexing); `:523-527` copy offset `abs_off + eid*bpe` can land in header/manifest region (in-bounds → no error) uploading wrong bytes.
- **Impact:** a crafted archive (CRC32 is attacker-computable, not a security barrier) causes silent wrong outputs or native crashes instead of structured fail-closed errors — contrary to the repo's stated parsing philosophy. **Fix:** validate every entry with `require_exact_int`, assert `nbytes == codec_expected_bytes(shape)`, assert `lm_head.shape[0] == cfg.vocab_size`, and validate `hot_orders` domain/uniqueness before slot assignment.

**P1-4 — Center-2 thermal/power homeostasis is not wired into the e2e runtime; controller sees hardcoded fake telemetry during real inference.**
- `src/sili_vertical/slqw4_native_runtime.py:1370` `def _center2_prefetch_next_layers(self, l_idx, sm_mhz=1545.0, temp_c=60, throttle_mask=0)`; sole call site `:1440` `self._center2_prefetch_next_layers(l_idx)` passes **no** live values.
- Consequently `thermal_or_power_active` / `hard_thermal_abort` in `center2_runtime.py:600-640` never fire from real NVML during decode; only `majflt`-driven prefetch is live. The NVML monitor samples for *reporting* only.
- `README.md:10,24,40` claims "zero-chatter hysteresis scale-down under thermal/power throttling" as part of the measured e2e run. (The microbench `bench_cold_warm_laptop.py:570-577` *does* pass real `nvml_summary` — so the claim holds only there, not in the headline e2e path.)
- **Fix:** thread the active `NvmlTelemetryMonitor` sample (or last summary) into `_center2_prefetch_next_layers`, or qualify the README claim to the microbench.

### P2 — Minor / Hardening / Editorial

**P2-1 — `make sass-audit` can never fail.** `Makefile:48` `cuobjdump ... | grep -E "...(LDL|STL)..." || true` forces exit 0 even when spills exist (or `cuobjdump` is missing); `README.md:53` advertises it as "Verifies LDL=0 / STL=0". Fix: `! cuobjdump ... | grep -qE ...` (and drop `|| true`).

**P2-2 — Lean `leakyUpdate` does not clamp α; C/Python do.** `lean/CausalEndocrineGate.lean:500,559` `leakyUpdate p.decayAlpha ...` (Nat subtraction saturates `(1024-alpha)` to 0 for α>1024) vs `quant_kernels.c:884` and `center2_runtime.py:315` clamp α≤1024. Divergence for `decayAlpha>1024` (out of the BIBO theorem's hypothesis, so theorems stay sound, but the unconditional "exact parity" framing in `README.md:41` is overstated). Fix: clamp in Lean `stepHormone` or document the α≤1024 domain.

**P2-3 — Bridge lacks integer-range and buffer-length validation.** `native_bridge.py:596-660` (`causal_endocrine_step_c11`, `detreduce_sum_i64`) accept any `int` (no `0..2^32-1` / int64 range check) → silent ctypes wrap on negative/oversized values, breaking Lean-Nat parity. `:560-595` (sparse attn), `:482-520` (GL128), `:448-480` (gemv bytes) pass raw pointers without verifying buffer lengths against `T/heads/hd/M/K` (the Python reference *does* check). Fix: range-check ints; validate `len(w_packed)==M*row_bytes`, KV/`gl_mats` sizes.

**P2-4 — D4/E8 paths don't reject `0xFF` E4M3FN NaN scale.** `quant_kernels.c:316,382,1096` read `g_fp8_lut[gp[0]]` (index 255 = NaN) with no guard → silent NaN, `SV_OK`. Only MXFP8 is validated. Fix: extend fail-closed scale checks (or load-time validation) to D4/E8.

**P2-5 — CUDA NVFP4 pack scale ceiling 254 vs CPU/Py 255.** `quant_kernels.cu:1618` `__shared__ float s_ue5m3[255]` + `:1642` `max_sc=s_ue5m3[254]` (114688) vs `quant_kernels.c:552` / `codecs_ref.py:428` use code 255 (122880). Diverges for `amax ≳ 712704`. Fix: size LUT 256 and clamp to 255.

**P2-6 — LoRA/reference check-then-use TOCTOU + silent missing-file skip.** `slqw4_native_runtime.py:571-572` `_open_regular_nofollow_check(lora_path)` then `load_file(str(lora_path))` (re-opens, follows symlinks; race window). `:409` `if lp.exists():` silently skips an explicitly-requested missing LoRA. Reference `:2090s` same check-then-`read_bytes`. Fix: open once with `O_NOFOLLOW` and deserialize from the fd/bytes; fail-closed when `lora_path` is given but absent.

**P2-7 — Decode lm_head returns a reusable workspace view.** `slqw4_native_runtime.py:746` `return self._ws_lm_logits.view(1,1,V)` — overwritten by the next forward; callers holding the tensor across steps get corrupted logits (current callers consume immediately). Fix: return a clone or document the aliasing contract.

**P2-8 — Center-2 telemetry honesty edges.** `center2_runtime.py:683` `c11_parity_exact = True` is reported even when `native_engine is None` (no comparison performed). `:224` `start_sampling` has no double-start guard (orphan sampler thread risk). `AsyncDeltaWCtxSlot`/`EmaSimplexMoERouter` (`:430-540`) are bookkeeping-only — no 5.5 MiB buffer is allocated and the runtime MoE uses plain top-k, not the EMA router — yet `README.md:41` lists them as active mechanisms. Fix: set parity flag `None` when unverified; guard double-start; qualify README.

**P2-9 — Benchmark methodology edges.** `bench_cold_warm_laptop.py:534` `time.sleep(0.22-elapsed)` pads idle time to force `telemetry_complete` (≥10 samples). `:479` IC schedule is compiled but the actual launches (`:484-505`) are a hardcoded sequence ignoring it (ERA never applied; `g_somatic=g_safe=1`). Soak thermal cap is unenforced when NVML is unavailable and `cuda_soak_burst` return codes are ignored (`bench_e2e_slqw4_3pass.py:~250`, `bench_cold_warm_laptop.py:~700`). e2e bench leaves `verify_payload_crc` at default `False` and silently skips SHA verification when `SHA256SUMS` is absent (`bench_e2e:~170-205`). Fix: disclose padding, drive launches from the IC schedule or drop the claim, abort soak without telemetry, check soak rc, opt-in payload CRC.

**P2-10 — CUDA API hardening.** `ensure_cuda_luts` uses a single global `g_cuda_luts_uploaded` flag (`quant_kernels.cu:~50-80`) → wrong/zero LUTs after `cudaSetDevice`. `sv_cuda_reset` = `cudaDeviceReset` (`:~90`, called at `bench_cold_warm_laptop.py:851`) destroys any foreign (torch) context if invoked while one is alive. Wrapper `(int)M`/`(int)n_grp` casts lack `>INT_MAX` guards (silent no-op on overflow). Fix: per-device LUT state; document/reset-only-own-context; add size guards.

**P2-11 — `codecs_ref` minor strictness gaps.** `:89` `require_finite_float` lets `float(huge_int)` raise bare `OverflowError` (not `SiliVerticalError`). `:556` `parse_slqw4_header_py` omits the `sku ∈ 1..3` check that C enforces. Fix: catch overflow; mirror sku check.

**P2-12 — Test coverage gaps + residual mmap window.** No CUDA MXFP8 `0xFF` negative control (would expose P1-1), no `use_cache=False` non-mutation test, no LoRA e2e parity test. `slqw_mmap.c:286-305` pre/post `fstat` narrows but cannot eliminate concurrent-truncation SIGBUS after `mmap` (inherent; consider `F_SEAL_WRITE`/document). The 16 R5 controls (`tests:367-490`) are genuine and distinct (≥12 requirement met).

## 3. Per-Subsystem Verification Matrix

| Component | What was checked | Status |
|---|---|---|
| `slqw_mmap.c` | `O_DIRECTORY\|O_NOFOLLOW` ancestor walk, leaf `O_RDONLY\|O_NOFOLLOW\|O_NONBLOCK\|O_CLOEXEC`, pre/post `fstat` (ino/dev/size), FIFO/dir/symlink rejection, overflow-checked slice/prefetch bounds, `munmap`/fd unwind, CRC32 | **PASS** (residual truncation SIGBUS window P2-12) |
| `quant_kernels.c` | D4 256-point codebook count, E8 exact-int decoder, FWHT/GL128, MXFP8 `0xFF` trap, NVFP4 pack, packed_q5 online-softmax + deterministic qsort, endocrine u64 intermediates, tiled lm_head, MoE cold | **NEEDS-FIX** (P1-2 pack parity; P2-4 D4/E8 NaN) |
| `quant_kernels.cu` | LUT mutex init, warp-uniform exits/masks, GDN dk≤256 & nv%nk guards, MoE hot n_hot≤16/no-atomics, sparse+tail decode, rms/silu/rope, devptr wrappers + `cudaGetLastError` | **NEEDS-FIX** (P1-1 MXFP8 NaN; P2-5/10) |
| `codecs_ref.py` | strict JSON (dup/const/CRLF/underflow), `require_exact_int` bool reject, header struct `<21I4Q4I32s92s`, archive `O_EXCL` atomic write, reference codecs/attn | **PASS** (P2-11 minor) |
| `native_bridge.py` | ctypes struct/ABI parity vs header, pointer lifetime, `slice_ptr`/`copy_to_cuda_devptr` open-checks, argtypes/restype | **NEEDS-FIX** (P2-3 range/length validation) |
| `slqw4_native_runtime.py` | manifest load, LoRA, PLE hash/shift/EOS, 4-stream HC, GDN chunked vs recurrent, QSA packed_q5 budget/tail/pos, MoE hot/cold stream ordering, lm_head tiling, teardown | **NEEDS-FIX** (P1-3 bounds; P1-4 wiring; P2-6/7) |
| `center2_runtime.py` | NVML lock/join/fail-closed getters, throttle mask 0xEC, endocrine Py mirror, OrthTriad D3+anchor, somatic hysteresis | **NEEDS-FIX** (P1-4; P2-8) |
| `CausalEndocrineGate.lean` (+`VerifyAxioms`) | all 17 theorems constructive, no sorry/axiom tokens, Thm-17 arithmetic witnesses recomputed, BIBO/rollback/D³ annihilation, reward isolation | **PASS** (P2-2 α-clamp domain note; not compiled) |
| `tensor_tile_ic.py` | cycle detection, deterministic Kahn+lex tie-break, ERA transitive pruning (active nodes never reference pruned deps), zero-launch accounting, clean-room | **PASS** |
| `bench/*` | 3-pass reset/soak cap/teardown, classifier correctness, NVML honesty, speedup labeling, micro vs e2e distinction | **NEEDS-FIX** (P2-9; P1-4 e2e wiring) |
| `tests/*` | 16 distinct genuine R5 traps, byte-level pack parity, C11/Py/CUDA e2e parity + determinism + 0 B VRAM, no tautological mocks | **PASS** (coverage gaps P2-12; P1-2 repro escapes random data) |
| `README.md` (+`Makefile`) | claims vs code: fail-closed MXFP8, 5845 B/tok (asymptotic ✓), 0.15 baseline (param), 0x404 raw, IC/Center-2/EMA integration, Build&Verify | **NEEDS-FIX** (P1-1/4 claims; P2-1/8/9) |

**Bottom line:** the cryptographic-grade parsing, CUDA concurrency, MoE overlap, and Lean proofs are solid. Fix the four P1s — CUDA MXFP8 `0xFF` trap, C NVFP4 division parity, manifest `nbytes`/shape/`hot_orders` validation, and live Center-2 thermal wiring — before trusting the fail-closed and homeostasis guarantees end-to-end.

---

## 2. Reviewer B — `vibe` CLI (`mistral-large-4-0`)

- **Command:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`)
- **Metrics:** `rc=0`, `elapsed=101.4s`, `8` assistant turns, `29` `read_file` tool effects (`0` bash/write)

All 23 files inspected. Compiling the verdict.

## Verdict: **NEEDS-FIX** — `P0: 0 | P1: 1 | P2: 3`

### Findings

**P1 — MXFP8 `0xFF` UE8M0 NaN scale is fail-closed on CPU but silently propagates NaN on CUDA.**
- `csrc/quant_kernels.c:817-855` (`sv_gemv_mxfp8_g32_cpu`) and `csrc/quant_kernels.c:795-806` (`sv_validate_mxfp8_scales_cpu`) both reject scale byte `0xFF` with `SV_ERR_NAN_SCALE`.
- `csrc/quant_kernels.cu:1252-1290` (`k_gemv_mxfp8_g32_batched`) loads `float sc = s_ue8m0[gp[0]]` where `c_ue8m0_lut[255] = NAN` (`quant_kernels.cu:116`) and never checks for it; `sv_cuda_linear_mxfp8_g32_devptr` (`quant_kernels.cu:1995-2015`) returns `SV_OK` regardless. A `0xFF` scale byte in a device-resident MXFP8 tensor therefore yields silent NaN logits on GPU instead of the contract's fail-closed error.
- Impact: mitigated in practice because `slqw4_native_runtime.py:507-512` (`_load_weights`) calls `validate_mxfp8_scales_ptr` on every MXFP8 tensor before upload, and `reference_greedy_decode_slqw4_py` (`slqw4_native_runtime.py:2123`) rejects `gp[0] != 255`. But the CUDA device-pointer kernel itself violates the stated "rejection on BOTH CPU and CUDA" contract.
- Fix: in `k_gemv_mxfp8_g32_batched`, track `if (gp[0] == 255U) nan_found = 1` (warp-reduce), write NaN to `y`, and have `sv_cuda_linear_mxfp8_g32_devptr` do a device-side check or a post-launch validation pass returning `SV_ERR_NAN_SCALE`.

**P2 — `lean/VerifyAxioms.lean:1-19` has every `#print axioms` line commented out.**
- The file imports `CausalEndocrineGate` but contains only commented `#print axioms` directives, so building it performs no active axiom-coverage check; the "17/17 [] axioms" claim rests solely on the proofs in `CausalEndocrineGate.lean` (which are indeed `sorry`/`axiom`-free by inspection). Fix: uncomment the 17 `#print axioms` lines so the build fails if any theorem ever depends on a non-`[]` axiom.

**P2 — `sv_cuda_moe_hot_dispatch_d4_devptr` does not upper-bound `hot_slots` (`csrc/quant_kernels.cu:2130-2145`).**
- Host wrapper checks only `hot_slots[i] < 0`; a slot ≥ number of VRAM-resident hot experts would index OOB into `hot_gu_base + slot*gu_bpe` on device. In-repo callers (`slqw4_native_runtime.py` `_run_moe_layer`) pass slots from `expert_gpu_slot` which are `< vram_experts`, so no live path is affected. Fix: pass `n_hot_slots` and reject `hot_slots[i] >= n_hot_slots` with `SV_ERR_BAD_BOUNDS`.

**P2 — README claims "AVX2+OpenMP" for `moe_cold_experts_d4_cpu` (`README.md:33`), but the expert loop in `csrc/quant_kernels.c:1373-1420` is serial** (OpenMP parallelism exists only inside the per-row GEMV). Editorial only; no safety impact.

### Verified-clean highlights (no finding)
- `slqw_mmap.c`: full `O_DIRECTORY|O_NOFOLLOW` walk, pre/post-`fstat` `S_ISREG` + inode/dev/size TOCTOU guard, `u64_range_valid` overflow guards (`offset > limit || length > limit - offset`), zero-reserved-byte check, CRC-32, page-aligned `madvise`/`posix_fadvise` — all correct.
- Lean ↔ C11 ↔ Python endocrine parity: C11 uses `uint64_t` intermediates (`quant_kernels.c:920-960`), so no fixed-width overflow divergence from Lean's unbounded `Nat`; inputs are uint32-bounded; `center2_runtime.py:655-660` enforces live C11==Py parity with `require`.
- GDN prefill (`_chunk_gdn_f32`) vs decode (`k_gdn_recurrent_step` / `_recurrent_gdn_f32_cpu`) paths are separate and `use_cache=False` does not mutate `cache["S"]`/`ple_*` state.
- NVML monitor: `Lock`, `not thread.is_alive()` before `nvmlShutdown()`, `_closed` double-close guard, fail-closed `telemetry_complete` (`center2_runtime.py:230-260, 300-320`).
- `tensor_tile_ic.py` cycle detection + fixed-point ERA propagation verified by test (R5-7, IC tests).
- Tests: 16 genuine R5 negative controls (≥12 required), non-tautological parity tests; `classify_bottleneck_regime` covered on all 4 regimes.

### Per-Subsystem Summary

| Subsystem | Status |
|---|---|
| `csrc/slqw_mmap.c` | PASS — fail-closed open/bounds/CRC all verified |
| `csrc/sili_vertical.h` | PASS — ABI structs match ctypes layouts |
| `csrc/quant_kernels.c` (CPU) | PASS — MXFP8 0xFF rejected, gather/moe bounds OK |
| `csrc/quant_kernels.cu` (CUDA) | **NEEDS-FIX (P1)** — MXFP8 NaN scale not rejected on device path |
| `csrc/test_sili_vertical.c` | PASS — genuine negative controls incl. symlink/magic/reserved |
| `Makefile` | PASS — ASan/UBSan test target, sane flags |
| `codecs_ref.py` | PASS — strict JSON (dup keys, NaN/Inf, underflow, CRLF, bool-via-exact-int) |
| `native_bridge.py` | PASS — signatures, keep-alive refs, closed-handle guards |
| `slqw4_native_runtime.py` | PASS — manifest/LoRA/PLE/EOS/stream-sync/teardown logic verified |
| `center2_runtime.py` | PASS — NVML thread safety, fail-closed telemetry, live C11 parity check |
| `lean/CausalEndocrineGate.lean` | PASS — 17 theorems, no sorry/axiom by inspection |
| `lean/VerifyAxioms.lean` | P2 — all `#print axioms` commented out |
| `tensor_tile_ic.py` | PASS — cycle detect + ERA pruning correct |
| `bench/bench_e2e_slqw4_3pass.py` | PASS — disclaimer, soak cap, teardown assert |
| `bench/bench_cold_warm_laptop.py` | PASS — classifier logic sound, 4-regime test |
| `tests/test_sili_vertical.py` | PASS — 16 R5 controls, non-tautological parity |
| `README.md` | PASS (minor P2 wording on OpenMP) — honest disclaimers present |
