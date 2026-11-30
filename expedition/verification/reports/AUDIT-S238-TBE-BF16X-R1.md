# Audit Report: `track-s238-tbe-bf16x` (`EXP-S238-TBE-BF16X`) — R1

- **Auditor:** `council-s238-r1` (CPU-only, blinded 2-CLI R1 audit)
- **Target:** `$HOME/Projects/expedition/track-s238-tbe-bf16x/`
- **Verdict Under Audit:** `KILL_FALSIFIED` (`overall_pass=False`; `KG-TB-1=PASS`, `KG-TB-2=FAIL`, `KG-TB-3=FAIL`, `KG-TB-4=PASS`)
- **Audit Outcome:** **PASS (HONEST_FALSIFICATION)** — `0` Critical, `3` High, `8` Medium, `10` Low defects. No Critical defect found; `KILL_FALSIFIED` is accurately derived and all CPU-side bit-exactness, ASan+UBSan, `3x -I`, and `aletheia audit-check` checks pass.

---

## 1. Independent CPU-Only Verification

| Check | Command | Result |
|---|---|---|
| CPU self-test | `make test-cpu && make clean` | **PASS** (`S238_CPU_SELFTEST_PASS: 65536_patterns=OK edge_shapes=OK corruption_refusals=OK`, exit 0) |
| ASan + UBSan | `make test-asan && make clean` | **PASS** (`asan_stderr.txt` = `0` bytes, exit 0) |
| Verifier `3x -I` | `3x CUDA_VISIBLE_DEVICES="" python3 -I -B verify_s238_tbe_bf16x.py --check` | **PASS x3** (`status=KILL_FALSIFIED r5_controls=32 sha256=b79d6d0a8c7aa53a`) |
| Hygiene & Safety | `aletheia audit-check track-s238-tbe-bf16x --safety-scan --include-host-hygiene --strict-ancestors` | **PASS** (`files_scanned=9`, `crlf=0`, `pycache=0`, `leaks=0`, `safety_findings=0`) |
| `PREREGISTRATION.json` SHA-256 | `sha256sum PREREGISTRATION.json` | `83662a2a6772378b0f0a004af819734cfd08671e79eb6bd04c72ec257d5a63d2` (exact match in `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`) |

---

## 2. Findings Summary

| Severity | Count | Summary |
|---|---:|---|
| **CRITICAL** | 0 | None. Codec math, ring pipeline, and `KILL_FALSIFIED` derivation are sound. |
| **HIGH** | 3 | `KNOWN_THROTTLE_MASK = 0xFFF` accepts `0x404` (`unk=0`); `cpu_selftest_ok` hardcoded `True` in `run_live`; `KG-TB-4` prereg sub-controls (`three_x_i_parity`, `make clean`, `audit-check`) not enforced in `verify_s238_tbe_bf16x.py`. |
| **MEDIUM** | 8 | No `M%8`/`K%256` shape guards in `sm_86` kernels; GPU `is_raw` path untested (`raw_tiles=0`); `bf16x` lacks payload CRC; `tbe_pack`/`tbe_unpack` `2^30` cap asymmetry; `safetensors` slice bounds unchecked; `sm_86`/SMEM anchors unchecked in `rederive_verdict`; `--check` self-consistency only; report overclaims ("all tensors", Law-4 `1.35-1.5x` TBE / unmeasured SiliQuant). |
| **LOW** | 10 | `bf16x_unpack` overlapping/non-canonical offsets; device `flag>1` treated as raw; ASan scope excludes `.cu` harness and `.so`; NVML power-getter skip & `NVML_CLOCK_GRAPHICS` label; NVML vs `cudaEvent` window width; pad zeros inflate tile span; TBE trailing-bit check; `_strict_parse_float` heuristic; stale `KG-TB-2` comment; `max_abs_diff` int/float JSON formatting. |

---

## 3. Detailed Findings

### High

1. **[HIGH] `KNOWN_THROTTLE_MASK = 0xFFF` accepts undefined NVML throttle bit `0x400` in shipped data**
   - **Location:** `s238_bf16x_sm86.cu:39,160`; `verify_s238_tbe_bf16x.py:218`; `STAGE1_VERDICT.json:110-111`
   - **Evidence:** `KNOWN_THROTTLE_MASK` is `0xFFF` (bits 0–11), whereas standard NVML throttle reasons occupy bits 0–8 (`0x1FF`). In `STAGE1_VERDICT.json`, `gpu_bench.arms[1].nvml_raw.throttle_mask` is `1028` (`0x404 = 0x4 | 0x400`), yet `unknown_bits` is `0` and `telemetry_complete` is `true`. Furthermore, `validate_nvml_block` trusts `nv["unknown_bits"]` rather than recomputing from `throttle_mask`.
   - **Impact:** The preregistered `unk=0` fail-closed invariant is bypassed for bits 9–11 (contained here because `KG-TB-3` already fails on speedup).
   - **Fix:** Narrow `KNOWN_THROTTLE_MASK` to `0x1FF` and recompute `unknown_bits` in `validate_nvml_block`.

2. **[HIGH] `cpu_selftest_ok` is hardcoded `True` in `run_live`, never executed by verifier**
   - **Location:** `verify_s238_tbe_bf16x.py:639`
   - **Evidence:** `raw_data` sets `"cpu_selftest_ok": True` literally without invoking `/tmp/s238_build/s238_cpu_test --self-test`.
   - **Impact:** `KG-TB-1`'s CPU self-test conjunct is trusted rather than measured by `verify_s238_tbe_bf16x.py` (mitigated externally by `make test-cpu` / `make test-asan`).
   - **Fix:** Execute the self-test binary inside `run_live` and record its actual exit status.

3. **[HIGH] Preregistered `KG-TB-4` sub-controls (`three_x_i_parity`, `make clean`, `audit-check`) omitted from verifier**
   - **Location:** `PREREGISTRATION.json:58-63` vs `verify_s238_tbe_bf16x.py:372-376`
   - **Evidence:** `PREREGISTRATION.json` lists `three_x_i_parity: true` and `make clean` / `aletheia audit-check PASS` under `KG-TB-4`, but `kg4_pass` only checks `asan_ubsan_ok`, `asan_stderr_bytes`, and `r5_controls_passed`.
   - **Impact:** `KG-TB-4` passes in `STAGE1_VERDICT.json` without programmatic enforcement of those three sub-controls inside the verifier.

### Medium

4. **[MEDIUM] `sm_86` kernels truncate `M / 8` and `K / 256` with no shape guard** (`s238_bf16x_sm86.cu:265-267,397-398`) — Non-conforming shapes (`M % 8 != 0` or `K % 256 != 0`) silently drop tail elements or leave `d_y_bx` uninitialized; shipped bench shapes (`16384x4096`, `32768x2304`) conform.
5. **[MEDIUM] GPU `is_raw` escape path never exercised on device** (`s238_bf16x_sm86.cu:348-353,476-490`; `STAGE1_VERDICT.json:70,115`) — Synthetic bench weights use exponents in `[120..128]`, yielding `raw_tiles = 0` in both arms.
6. **[MEDIUM] `bf16x` stream has no payload integrity check (CRC)** (`s238_codecs.hpp:140-193`) — Unlike TBE (`crc32_bytes`), in-bounds bit flips in `bf16x` sign-mantissa or valid-range exponent nibbles are silently accepted.
7. **[MEDIUM] `tbe_pack` / `tbe_unpack` `2^30` size-cap asymmetry** (`s238_codecs.hpp:536,565`; `s238_codec_lib.cpp:53`) — `tbe_pack` accepts `n > 2^30` while `tbe_unpack` rejects `n64 > (1ULL << 30)`.
8. **[MEDIUM] `safetensors` `mmap` offsets unvalidated** (`verify_s238_tbe_bf16x.py:265,282`) — Missing `0 <= off0 <= off1` and `data_base + off1 <= file_size` checks allow negative slice wraparound on malformed headers.
9. **[MEDIUM] `rederive_verdict` does not enforce `sm_86` / `49152 B` anchors** (`verify_s238_tbe_bf16x.py:351-370`) — `sm_major`, `sm_minor`, and `smem_ring_bytes` from `gpu_bench` are not checked against `PREREGISTRATION.json`.
10. **[MEDIUM] `--check` verifies self-consistency only** (`verify_s238_tbe_bf16x.py:653-668`) — Re-derives from stored `raw_measurements` without re-checking build artifacts or source freshness.
11. **[MEDIUM] Report overclaims tensor coverage and Law-4 TBE/SiliQuant transfer** (`verify_s238_tbe_bf16x.py:427,467-468,609-613`; `STAGE1_REPORT.md:11,36-37`) — Claims "all real BF16 tensors" despite 120/120/290 caps (`embed_lmhead_raw_bytes=0` on Inkling/Gemma), and cites `~1.35-1.5x` TBE (contradicting aggregate `1.2656x` FAIL) and `SiliQuant` `~0.76x` hybrid without SiliQuant code in the track.

### Low

12. **[LOW]** `bf16x_unpack` accepts overlapping/non-monotonic `tile_offsets` and non-minimal padding (`s238_codecs.hpp:140-193`).
13. **[LOW]** Device kernel treats any `meta >> 8 != 0` as raw without rejecting `flag > 1` (`s238_bf16x_sm86.cu:295,344`).
14. **[LOW]** ASan+UBSan (`Makefile:44-47`) covers `s238_cpu_test.cpp` only, excluding `.cu` host code and `libs238_codec.so`.
15. **[LOW]** `NvmlMonitor` skips failed `fp(dev, &mw)` reads without incrementing `getter_fail_cnt_` (`s238_bf16x_sm86.cu:127`) and queries `NVML_CLOCK_GRAPHICS` (`0u`) for `avg_sm_clock_mhz` (`s238_bf16x_sm86.cu:129`).
16. **[LOW]** `nvml.start()`/`stop()` wraps host sync outside `cudaEvent` timing (`s238_bf16x_sm86.cu:546-571`), yielding iteration-matched rather than duration-matched windows (`1.32s` vs `1.94s`).
17. **[LOW]** `bf16x_pack` includes zero-padding in tile exponent min/max (`s238_codecs.hpp:96-108`), which can force raw escape on edge tiles.
18. **[LOW]** `decode_plane` does not verify `byte_pos == payload_bytes` or zero padding bits (`s238_codecs.hpp:503-529`; covered by CRC).
19. **[LOW]** `_strict_parse_float` underflow check relies on `1-9` digit heuristic (`verify_s238_tbe_bf16x.py:53`).
20. **[LOW]** Stale `KG-TB-2` comment about checking primary flagship individually (`verify_s238_tbe_bf16x.py:344`).
21. **[LOW]** `%.10g` formats `max_abs_diff = 0.0` as JSON integer `0` (`s238_bf16x_sm86.cu:641`).

---

## 4. Clean Areas & Parity

- **Bit-exactness (`bf16x` & `TBE`):** All 65,536 BF16 bit patterns, `-0.0`, subnormals, `+-Inf`, `NaN`, and `17x53` edge shapes round-trip with `0` bit mismatches. Canonical Huffman Kraft-completeness (`2^24`), depth limit (`<= 24`), and CRC-32 refusals are sound.
- **`sm_86` Ring Pipeline:** 3-stage `49152 B` (`48 KiB`) `cp.async` ring, `cp_async_wait<2/1/0>`, `16 B` alignment, and 8-lane warp-shuffle reduction are barrier-safe and match host accumulation.
- **Verdict/Report Parity:** Every aggregate/per-model ratio, MiB value, tile count, GEMV speedup (`0.6802x`, `0.6835x`), and NVML metric in `STAGE1_REPORT.md` matches `STAGE1_VERDICT.json` and `render_stage1_report()`.
