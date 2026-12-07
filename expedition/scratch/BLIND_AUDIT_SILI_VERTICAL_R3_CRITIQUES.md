# Verbatim Blinded 2-Arch Non-Claude Critiques: `Moissanite-Labs/sili-vertical` (`R3` Delta)

- **Date (UTC):** `2026-12-05`
- **Target:** `Moissanite-Labs/sili-vertical @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96` (R3 delta vs R2 `4dd53f6ac413b2880140d39513e580219767e35a`; locked read-only snapshot, deleted post-audit `SNAP_GONE=1`)
- **Policy:** `SOP-11` / `SOP-11b` / `H4` strict zero-Claude, blinded prompts (`0` model/vendor/tier/CLI/host-path/internal-ID leaks)

---

## 1. Reviewer A — `qwen` CLI (`qwen4-max`)

- **Command:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`)
- **Metrics:** `rc=0`, `elapsed=687.2s`, `23` turns, `64` tool calls (`51` `read_file`, `11` `grep_search`, `2` `glob`)

All verification is complete — `ensure_cuda_luts` bounds-checks the device index (cu:55-58), and the GQA decode kernel NULL-guards `sel_blocks` (cu:1939). I have full evidence for every claimed closure and the residual gaps. Here is the audit report.

---

# R3 Delta Audit Report — `sili_vertical_r3_audit`

**Method:** Read-only; every claim verified against live `./r3/` source (all 23 files, ≤500-line slices) cross-checked with `./r2_to_r3.patch` (2,347 lines, fully read). No builds/tests executed (per audit constraints); hardware-pass claims in README taken as unverified assertions.

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 6`

All three blocking R2 P1s are genuinely closed in live source. 7 of 8 R2 P2s are closed; `R2-P2-4` is **PARTIAL** (wrapper guards present, but two kernels retain int32 pointer-arithmetic overflow *inside* the permitted bounds — non-blocking, unreachable on the 8 GiB sm_86 target). No new P0/P1 regressions introduced by the R3 patch.

## 2. R2 Closure Matrix

| ID | Status | Evidence (live source) |
|---|---|---|
| R2-P1-1 | **CLOSED** | C validator `csrc/quant_kernels.c:983-997` (`0x7F` mask, stride/overflow guards); bridge `native_bridge.py:904-925`; load-time validation `slqw4_native_runtime.py:636-644` (all non-skipped MXFP8/D4/E8 tensors) + `:695` (per-hot-expert before H2D); skipped groups (embed/PLE/cold-MoE) are mmap-resident and NaN-checked at use-time (`quant_kernels.c:1122-1124,1151-1153`, gemv paths). Exception-safe init `slqw4_native_runtime.py:421-429` → `close():2051-2076` (all touched attrs pre-initialized at `:404-417`; `hasattr`-guarded workspaces). Device flag `quant_kernels.cu:40`; traps in all 8 D4/E8/NVFP4 kernels + MXFP8 (`cu:275,381,526,561,1296,1350,1482,1712,1771,1953,1985`); zero/readback/sync/unlock in all 12 wrappers (e.g. `cu:638-651,684`, `2077-2093`, `2529-2563`); `sv_cuda_reset` `cu:177-191`. **Deadlock hunt: clean** — every `atomicExch` either continues (no return) or returns warp/half-warp-uniformly with no later `__syncthreads`/full-warp shuffle (`cu:1482-1487` ballot-return; `cu:1827-1834` half-mask ballot-return; all `row>=M` returns are warp-uniform, e.g. `cu:198`). No missed kernel/wrapper/tile-loop; no locked-path leak or double-unlock (single `cleanup:` unlock per wrapper, verified `cu:606-690,901-1016,1073-1219`); multi-device safe (per-device symbol + global `err_mu` serialization + per-dev LUT invalidation `cu:183-187`, dev-index bounds `cu:55-58`). |
| R2-P1-2 | **CLOSED** | `sili_vertical.h:48` (`-18`); C11 `quant_kernels.c:555-569` (`hd==0`/`n_vecs==0` → INVALID_ARG *before* `SIZE_MAX/hd`; full `isfinite` scan); CUDA `cu:1825-1834` (lane-0/15, odd trailing block via inactive-lane `bad_in=0` + half-mask ballot; `cu:1819` warp-uniform pre-return) + wrapper `cu:2571-2622` (`n_vecs==0`/`hd==0`/`hd%16`/mul-overflow guards); Python `codecs_ref.py:430-437`; bridge `native_bridge.py:25`. Tests: `tests:574-588,1059-1076` (NaN lane0, ±Inf lane15, odd-blk trailing NaN, 3-backend parity + recovery); `csrc/test_sili_vertical.c:419-437`. |
| R2-P1-3 | **CLOSED** | `bench/bench_e2e_slqw4_3pass.py:67-110` (single-open `O_DIRECTORY\|O_NOFOLLOW` walk, `O_NONBLOCK` leaf, pre/post `fstat S_ISREG` + `size==total`, fd-safe `finally`s), `:113-160` (prefix strip/lower/1..64-hex validation, `SHA256SUMS` cross-check via `_read_regular_nofollow_bytes` `slqw4_native_runtime.py:55-99`); hash runs **before** `NativeEngine()`/runtime load (`bench:262-272`); empty/malformed prefix → `BAD_SHA_PREFIX` (`:119,125`); root/`.`/FIFO/dir/symlink edges fail closed. Tamper tests `tests:604-636,1313-1330`. (Post-hash fstat dev/ino omitted — tautological on a pinned fd; residual two-open window noted as P2-5.) |
| R2-P2-1/2 | **CLOSED** | `center2_runtime.py:232-254` (spawn+start under `_lock`, `_last_sample=None` at `:242`, immediate `sample_once()` *outside* lock at `:254`), `:256-268` & `:311-330` (`join()` outside lock, identity-checked clear, `_last_sample=None` at `:325`, shutdown only after `not is_alive()`). Test `tests:640-668`. |
| R2-P2-3 | **CLOSED** | `Makefile:44-47` (empty `NVCC` → error+`exit 1`), `:52-57` predicated regex `(@!?U?P([0-9]+\|T)[[:space:]]+)?(LDL\|STL)([^[:alnum:]_]\|$$)`, `:63-65` clean. |
| R2-P2-4 | **PARTIAL** | Helpers `cu:13-30`; guards present in every batched/warp-row wrapper (`cu:603,698,795,897,1069,2038,2062,2113-2114,2173-2174,2227,2283,2477-2479,2632-2638`); boundary tests `tests:1082-1100`. **Residual:** kernel-side int32 arithmetic overflows *within* permitted bounds — see P2-1/P2-2/P2-3. |
| R2-P2-5 | **CLOSED** | Contract `sili_vertical.h:188-190`; C11 `uint64_t acc` `quant_kernels.c:953-965`; bridge exact-sum bounds + `require_exact_int` (bool rejected via `type is int`, `codecs_ref.py:84-86`) `native_bridge.py:683-706`; README §3; tests `tests:596-601` (`[1<<62]*3` → `DETRED_INT64_OVERFLOW`), `:571-573` (`1<<63` → range). |
| R2-P2-6 | **CLOSED** | `tests:1517-1531`: isolated `import torch` in `try/except ImportError`; core suite runs torch-less; `--cuda-parity` without torch → structured `CUDA_PARITY_NO_TORCH`. (safetensors edge → P2-6.) |
| R2-P2-7 | **CLOSED** | Hierarchy comment `cu:42`; only `err_mu→init_mu` nesting exists (`cu:178-179`); `ensure_cuda_luts` takes `init_mu` alone (`cu:48`); all 13 `err_mu` holders unlock on every path (grep-verified lock/unlock pairing); C11 overflow-safe row dequant `quant_kernels.c:1117-1121,1145-1149` (`cols==0` rejected at `:1110,1137`); C tests `csrc/test_sili_vertical.c:438-443`. |
| R2-P2-8 | **CLOSED** | Rename `center2_runtime.py:661,664,698,737`; opt-in `slqw4_native_runtime.py:1889,1903-1906` (strict `is bool`), token-0 halt `:1944-1946` (post-prefill check keeps first token), per-step halt `:1959-1961`, telemetry `:2009-2010`; zero stale `hard_thermal_abort_occurred`/`g_dev_mxfp8_nan_flag` repo-wide (grep); README §3; tests `tests:1228-1253` (default-False no-halt + opt-in halt). |

**Lean:** unchanged by patch (no lean hunks); zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`Quot.sound` in code (only doc-comment mentions, `CausalEndocrineGate.lean:8-11`); all 17 theorems present; `VerifyAxioms.lean:3-19` `#print axioms` for each.

## 3. Findings

### P0 (critical)
**None.** No reachable memory corruption, GPU deadlock, security bypass, or soundness break found. Specifically ruled out: early-return-before-sync after `atomicExch` (all traps continue or return convergence-safely); half-warp ballot/shuffle masks for odd `total_blks` (`cu:1817-1840`, inactive lanes participate with `bad_in=0`); NULL `sel_blocks` dense-decode deref (guarded, `cu:1939`); `ensure_cuda_luts` device-index OOB (bounded, `cu:55-58`); `close()` partial-init `AttributeError` (all attrs pre-initialized); `hd==0`/`cols==0` division-by-zero (guarded).

### P1 (blocking)
**None.**

### P2 (non-blocking hardening)

**P2-1 — `k_fwht64` int32 element-offset overflow inside `sv_fits_warp_rows` bound** (incomplete R2-P2-4)
- `csrc/quant_kernels.cu:200-201` (`x_in + wid * 64`, `x_out + wid * 64` — `int×int`), permitted by `cu:2038` (`n_blocks ≤ 67,108,860`) and host wrappers (e.g. `cu:603`).
- Repro: `sv_cuda_fwht64_devptr` with `n_blocks = 33,554,433` → `wid = 33,554,432` → `wid*64 = 2^31` → signed overflow → wrapped negative offset → OOB access. Needs 8.59 GiB in + 8.59 GiB out buffers: fails closed via alloc failure on the 8 GiB target; reachable only on 24 GiB sm_86 via the raw ABI. Crash, not silent corruption.
- Fix: `(size_t)wid * 64U` at `cu:200-201` (or bound `n_blocks ≤ INT_MAX/64`).

**P2-2 — `k_gl128` int32 matrix-offset overflow inside `sv_fits_i32(n_heads)` bound** (incomplete R2-P2-4)
- `csrc/quant_kernels.cu:235` (`gl_mats + h * (128 * 128)`), permitted by `cu:795` (`n_heads ≤ INT_MAX`).
- Repro: `n_heads = 131,073` (K = 16,777,344) → `h = 131,072` → `h*16384 = 2^31` → overflow. `gl_mats` = 8.59 GiB fits a 24 GiB 3090; unreachable on 8 GiB laptop. PLE realistically uses 16 heads.
- Fix: `(size_t)h * 16384U` (and `h*128` at `cu:233,246`), or bound `n_heads ≤ INT_MAX/16384`.

**P2-3 — stride-loop terminating-increment int32 overflow margins** (R2-P2-4 residual, same class)
- E8: `cu:372,375` & `cu:1341,1344` — guard `n_grp ≤ INT_MAX/8` (`cu:698,2062`) allows `n_sub = INT_MAX−7`; final `sb += 32` can reach `INT_MAX+24` (UB; wraps → OOB). MXFP8: `cu:1458` with `n_grp ≤ INT_MAX` (`cu:2227`) → `g+32` up to `INT_MAX+31`. Same pattern in rms/gdn/rope stride loops (pre-existing).
- Unreachable on any sm_86 device (E8 case needs a 68 GiB `x` buffer; MXFP8 274 GiB) — alloc fails first.
- Fix: tighten to `n_grp ≤ (INT_MAX−31)/8` (E8) / `INT_MAX−31` (MXFP8), or use `size_t` loop indices.

**P2-4 — `nvfp4_pack_py` accepts `n_vecs == 0`; C11/CUDA reject** (pre-existing degenerate parity gap)
- `src/sili_vertical/codecs_ref.py:430-431` (`len(vec) % hd == 0` passes for empty vec → returns `(b"", b"")`) vs `csrc/quant_kernels.c:555` and `csrc/quant_kernels.cu:2573` (`SV_ERR_INVALID_ARG`).
- NaN/±Inf parity (the actual R2-P1-2 claim) is unaffected; only the empty-input edge diverges.
- Fix: add `len(vec) > 0` to the `NVFP4_DIM` require.

**P2-5 — residual hash→load TOCTOU window in 3-pass bench**
- `bench/bench_e2e_slqw4_3pass.py:262-272`: archive is stream-verified, then `Slqw4NativeRuntime` re-opens the path via `sv_slqw_open`. A concurrent local writer can swap the file between hash and load (same-size in-place edits during hashing are also undetectable by the post-hash `fstat`, `bench:96-103`). Pre-hash tamper and symlink swaps fail closed; header/manifest CRC + load-time scale validation still constrain a swapped file.
- Fix (hardening): `fstat(rt.mm.fd)` after load and compare `st_dev/st_ino` against the hasher's leaf fd, or re-hash post-load.

**P2-6 — e2e test hard-imports `safetensors` without graceful skip**
- `tests/test_sili_vertical.py:1362` (`from safetensors.torch import save_file`): torch-present/safetensors-absent env aborts the whole suite with raw `ImportError` instead of a structured skip. README documents both as e2e prerequisites, and the R2-P2-6 torch isolation itself is correct (`tests:1517-1531`).
- Fix: probe `import safetensors` alongside torch in `main()` and mark e2e skipped when absent.

## 4. Notes
- All 13 flag-handling wrappers (12 × `SV_ERR_NAN_SCALE`, 1 × `SV_ERR_NAN_INPUT`) verified to zero → launch → stream-sync → read back → unlock on every path, including `goto cleanup` and early-return branches; `err_mu` is never nested or double-unlocked.
- Runtime NaN-scale coverage is complete: every byte uploaded to VRAM is validated pre-upload; every mmap-resident quantized tensor is validated at use-time by the C11 dequant/GEMV paths.
- Static audit only: `make test-cpu`, `make sass-audit`, and the `--cuda-parity` suite were **not** executed (read-only mandate); their live-hardware claims remain unverified by this audit.

---

## 2. Reviewer B — `vibe` CLI (`mistral-large-4-0`)

- **Command:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`)
- **Metrics:** `rc=0`, `elapsed=59.2s`, `5` turns, `32` `file_system.read_file` calls (`0` bash/write)

All four batches read and cross-verified. Here is the audit report.

# R3 Delta Audit Report — `sili_vertical` R3 vs R2

## 1. Verdict

**PASS** — `P0: 0 | P1: 0 | P2: 0`

No GPU deadlocks, lock-order inversions, leaked locks, fd leaks, or ABI mismatches found in the R3 delta. All 11 tracked R2 items verified closed directly in source.

## 2. R2 Closure Matrix

| Item | Status | Evidence |
|---|---|---|
| R2-P1-1 NaN-scale `-17` | CLOSED | `quant_kernels.cu:267,371,1706,1752,1306,1410` all trap via `atomicExch(&g_dev_err_flag,1)` with **no early return before shuffles/syncthreads**; MXFP8 ballot-return at `cu:1410-1416` is warp-uniform (no divergence); all wrappers (`cu:611-2680`) lock `g_cuda_err_mu` → reset flag → sync/readback → unlock on every `goto cleanup` path; `slqw4_native_runtime.py:621-715` validates every D4/E8/MXFP8 tensor + each VRAM hot expert (`validate_fp8_scales_ptr(exp_ptr, n_exp_groups, 17)` at `:704`); `__init__` pre-initializes cleanup containers (`:407-415`) and calls `self.close()` on mid-init failure (`:421-424`) |
| R2-P1-2 NVFP4 `-18` parity | CLOSED | `codecs_ref.py:431-437` rejects non-finite + bool; `quant_kernels.c:566-569` `isfinite` loop → `SV_ERR_NAN_INPUT`; `quant_kernels.cu:1795-1801` half-warp `__ballot_sync(half_mask,…)` reject with per-half masks (no cross-half sync after return → no deadlock); `sv_cuda_nvfp4_pack_devptr` returns `-18` (`cu:2640`); tests cover lane 0, lane 15, odd trailing block (`test_sili_vertical.py:1057-1075`) |
| R2-P1-3 streaming sha256 | CLOSED | `bench_e2e_slqw4_3pass.py:76-117` ancestor `O_DIRECTORY\|O_NOFOLLOW` walk, leaf `O_RDONLY\|O_NOFOLLOW\|O_NONBLOCK\|O_CLOEXEC`, pre/post `fstat` `S_ISREG` + size check, `finally: os.close` on both fds, 4 MiB chunks; `verify_archive_sha256_prefix:120-155` 1..64 lowercase-hex prefix validation, `SHA256SUMS` cross-check via `_read_regular_nofollow_bytes`, symlink-SUMS rejection tested (`test:617-621`) |
| R2-P2-1/2 thread lifecycle | CLOSED | `center2_runtime.py:234-262` start under `self._lock`, `_last_sample=None` + immediate `sample_once()` after lock release; `stop_sampling:264-274` and `close:340-356` call `th.join()` **outside** the lock and check `not th.is_alive()` before `nvmlShutdown()` |
| R2-P2-3 sass-audit fail-closed | CLOSED | `Makefile:48-65` empty `NVCC` → `exit 1`; predicated `(@!?U?P…)?(LDL\|STL)` regex with non-alnum boundary |
| R2-P2-4 grid/warp bounds | CLOSED | `quant_kernels.cu:17-27` `sv_fits_grid_y` (≤65535) / `sv_fits_warp_rows` (≤INT_MAX/32−3) applied in every devptr wrapper (e.g. `cu:2037,2141,2234`) |
| R2-P2-5 int64 contract | CLOSED | `quant_kernels.c:955-964` uint64 mod-2^64 accumulate; `native_bridge.py:686-706` exact `-(1<<63)..(1<<63)-1` bounds + `DETRED_INT64_OVERFLOW` + bool rejection |
| R2-P2-6 isolated torch import | CLOSED | `test_sili_vertical.py:1524-1531` lazy `import torch` in try/except inside `main()` |
| R2-P2-7 lock hierarchy + overflow | CLOSED | `quant_kernels.cu:46-48` documents `g_cuda_err_mu → g_cuda_init_mu`; every err-flag wrapper follows it; `quant_kernels.c:1117-1121,1148-1153` `SIZE_MAX`-guarded `n_rows * (cols/64\|32)` |
| R2-P2-8 thermal abort rename | CLOSED | `center2_runtime.py:660` `hard_thermal_prefetch_abort`; `slqw4_native_runtime.py:1860-1867` opt-in `halt_on_hard_thermal_abort: bool = False` with type check, honored at `:1912-1914` |

## 3. Findings

- **P0**: None
- **P1**: None
- **P2**: None

Notes (non-blocking observations, not findings): `_stream_sha256_regular_nofollow` permits `..` path segments during the ancestor walk, but the leaf is still opened with `O_NOFOLLOW` and post-`fstat` `S_ISREG`, so resolution cannot escape the fail-closed guarantee. Several devptr wrappers (`sv_cuda_fwht64_devptr`, `sv_cuda_rms_norm_devptr`, etc.) call `ensure_cuda_luts()` without `g_cuda_err_mu`; this is safe because they never touch `g_dev_err_flag`, and no path acquires `g_cuda_init_mu` before `g_cuda_err_mu`.
