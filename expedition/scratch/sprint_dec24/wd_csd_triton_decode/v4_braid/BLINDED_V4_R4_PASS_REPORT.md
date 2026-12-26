# Blinded Pre-GPU Audit Receipt — `WD-CSD v4` (`v4_braid/`, Round 4)

**VERDICT:** `PASS_WITH_MINOR_NOTES`
**Audited Pre-GPU `SHA256SUMS` Digest:** `b1bb937f1fbd66d6fc5903a22d4dd1999579893cee43bb705787bdf24c98db03`
**Audit Mode & Scope:** Independent read-only static CPU inspection of all five pre-GPU files and `SHA256SUMS`; zero GPU execution, zero file modifications. Because shell and subagent execution tools were disabled/confirmation-gated inside the isolated read-only audit environment, the auditor read `SHA256SUMS` verbatim without running `sha256sum`, the oracle, or the test suite inside the sandbox; host-side verification independently confirmed `sha256sum SHA256SUMS = b1bb937f1fbd66d6fc5903a22d4dd1999579893cee43bb705787bdf24c98db03` and `sha256sum -c SHA256SUMS` (`5/5 OK`) against the untouched pre-GPU snapshot.

## Audited Pre-GPU Manifest (`5/5 OK`)

- `d7ab96f3099665c905df2d1c8d2a2a0df940f9fa4c97334b62c4ec83a868c94b  V4_FINDINGS.md`
- `a8569e5d00988edc3c0483afa8504c4583e226414b04eb99dff45dda5f655bca  bench_wd_csd_v4_gpu.py`
- `e8ec9354bfe36cd14d4a888942bfb9488ce931b346ce4209fcda5765ece812ad  test_wd_csd_v4_cpu.py`
- `9e00e252eaf394383f310349f151008096b0f14219b298e11891e3de1af23a9a  verify_v4_exact_bound.py`
- `eb400995547397c42fd378138a346599ca77789662f028499e235a6f746115c1  wd_csd_v4_triton.py`

## Static Audit Findings (Zero P0 / P1 Blockers)

### Certificate Soundness (No Blocker Found)
- 3-term end-to-end bound (`wd_csd_v4_triton.py:1154-1161`) matches the exact-rational oracle (`verify_v4_exact_bound.py:96-110`): Higham $\gamma$, `ex2` $\pm 2^{-20}$, FTZ $n \cdot 2^{-126}$, and subnormal floor; exhaustive `c_tile` verification (`verify_v4_exact_bound.py:365-372`) matches kernel queue arithmetic (`wd_csd_v4_triton.py:172,247-250`).
- `INT4-V` packing and unpacking round-trip consistently: pack `lo | (hi << 4)` (`wd_csd_v4_triton.py:803`) matches kernel `d >> 1`, `(d & 1) * 4` (`wd_csd_v4_triton.py:271-275`) and dequantizer (`wd_csd_v4_triton.py:810-820`); unsigned $q \in [0, 15]$ and per-cluster `VS`/`VZ` indexed at `kv * C + cid` with `kv = row // G` (`wd_csd_v4_triton.py:220,277-278`) are correct for GQA and both 3-D and batched 4-D layouts.
- FP32 rounding of $\tau = \text{anchor} - \text{margin}$ (`wd_csd_v4_triton.py:161`) is absorbed by the screen pad $16 D \cdot u \cdot (1 + \text{mag})$ (`wd_csd_v4_triton.py:121`): $\text{anchor} \le M - \approx 14 D \cdot u \cdot (1 + \text{mag})$, so dropped logits satisfy $< M - \text{margin}$ across non-underflow regimes and a-priori mass $\text{len} \cdot e^{-\text{margin}}$ remains sound. `NaN`, `Inf`, $\pm 2^{50}$, non-power-of-two `N`, and empty rows are handled fail-closed.

### Kernel & Persistent Queue (No Blocker Found)
- Exclusive-prefix queue construction (`wd_csd_v4_triton.py:181-191`) plus strided CTA loop (`wd_csd_v4_triton.py:213`) covers every tile exactly once with `per = cdiv(count, n_tiles) <= CHUNK_C`, zero OOB accesses, zero skipped tiles, and zero double-counting. Empty splits emit `m = -inf, z = 0` via `safe_m` (`wd_csd_v4_triton.py:267,332`) yielding finite zero output without `NaN`.
- Screen and compaction operate per query head (`wd_csd_v4_triton.py:104-137,146-176`) rather than a fused GQA union, so no cluster active for any query head is dropped.
- `decode` contains zero `.item()` or host synchronizations (grep-verified) and is capture-compatible by inspection; CUDA Graph replay bypasses Python wrapper MAC checks (documented at `wd_csd_v4_triton.py:8-11`).

### Benchmark & Host Guards (No Blocker Found)
- FlashAttention-only GQA baseline is fail-closed (`bench_wd_csd_v4_gpu.py:545-553`). Per-length audit enforces five `isfinite`-guarded zero-violation counters including dedicated `apriori_bound_violations` (`bench_wd_csd_v4_gpu.py:422,446`) with strict zero slack (`mass <= n * exp(-margin)`).
- `nvmlDeviceGetMemoryInfo_v2` ABI matches `40 | (2 << 24)` (`bench_wd_csd_v4_gpu.py:115`); pre-run (`bench_wd_csd_v4_gpu.py:512`) and post-exit `< 50 MiB` polling (`bench_wd_csd_v4_gpu.py:716`), deadline-anchored `100 Hz` power telemetry with labeled fallback (`bench_wd_csd_v4_gpu.py:163`), and relative symlink-safe `mkstemp` publication after teardown (`bench_wd_csd_v4_gpu.py:64,482`) are verified. Zero bare `assert` statements across all four Python files.

## Non-Blocking Minor Notes (4)
1. **Compile-gate specialization gap:** `test_wd_csd_v4_cpu.py:125` couples `MASKED=AUDIT` in screen compilation and `test_wd_csd_v4_cpu.py:153` compiles gather only with `MASKED=False`; the benchmark invokes screen with `(MASKED=False, AUDIT=True)`, which was not spill-checked in Phase A. Add that specialization in `v5`.
2. **External runtime dependencies outside snapshot:** Live benchmarking imports `host_resource_guard.py`, `WD_CSD_ENGINE_DIR` (`bench_wd_csd_v4_gpu.py:46`), and the local Dory checkpoint snapshot, which are intentionally outside the self-contained audit snapshot.
3. **Single-GPU NVML assumption:** `bench_wd_csd_v4_gpu.py:134` requires `nvmlDeviceGetCount_v2 == 1`; energy counter fallback is labeled `"nvml_power_integrated"` when hardware energy counters are unavailable (on the live RTX 3080 run, `"nvml_counter"` succeeded at `100.55-100.95 Hz` with `1.000` deadline hit rate).
4. **CUDA Graph capture/replay unmeasured:** Acknowledged in `V4_FINDINGS.md`; callers using CUDA Graphs must keep `ClusterIndexV4` and `DecodeWorkspaceV4` immutable across replay.

## Disposition
All Round 3 P0/P1 blockers closed. Pre-GPU audit cleared with `PASS_WITH_MINOR_NOTES`, authorizing the guarded live RTX 3080 run recorded in `GPU_BENCH_RESULTS_V4.json` (`0` total certificate violations across all `18` sparse workload arms, `EXIT_VRAM_MIB = 1.0625`).
