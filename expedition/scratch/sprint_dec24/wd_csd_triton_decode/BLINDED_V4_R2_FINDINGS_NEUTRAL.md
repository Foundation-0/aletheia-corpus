VERDICT: FAIL
`SHA256SUMS` SHA-256 `5a7d80059009f7868dc8bf282874a608632ddaf3b06cf9bf340a26cb3eb08ba1` — all 5 entries verified.

**P0 — Correctness and memory-safety blockers**
- `wd_csd_v4_triton.py:287–288,338–340,1002–1009` — Unsound FP32 bound. MODE=3, N=64, BC=32, Q=K=0, V clusters constant 0 and 2⁻¹⁴⁹. Exact reconstruction, yet output error ≥7.00649e−46 exceeds the default certificate 7.89184e−50 by 8,878×.
- `wd_csd_v4_triton.py:831,75–78,116–119,155–159` — Valid extreme keys falsely poison outputs. Opposite keys ±(2⁵⁰,2⁵⁰) produce radius √2·2⁵⁰, exceeding the summary guard despite valid inputs.
- `wd_csd_v4_triton.py:1042–1078,168–175,223–232` — Workspace overlap unchecked. Set `tile_offsets=count.view(-1)` with three rows, C=1. Counts become `[0,1,2]`, causing an out-of-bounds `Ids[3]` read.
- `wd_csd_v4_triton.py:857–874,907–916` — Supplied certificates lack provenance validation. A same-shaped zero certificate from unrelated data bypasses recomputation, even when originals are supplied.
- `wd_csd_v4_triton.py:155,223–231,1003–1007` — Accumulation-depth premise is incorrect. C=64, MAX_TILES=128, CHUNK_C=8 gives eight serial clusters per tile while the certificate budgets one.

**P1 — Verification and benchmark gaps**
- `verify_v4_exact_bound.py:45–50,118–125` — Rational-to-FP64-to-FP32 double rounding breaks exactness. `1+2⁻²⁴+2⁻⁵⁴` incorrectly rounds to 1. The oracle also omits kernel accumulation rounding.
- `test_wd_csd_v4_cpu.py:256–277,294–305` — NaN errors can evade comparison-based violation counters. Explicit finite checks are missing.
- `wd_csd_v4_triton.py:1122–1129`; `bench_wd_csd_v4_gpu.py:521–538` — No explicit decode host synchronization found. Graph capture/replay remains untested, and replay bypasses Python version checks.
- `bench_wd_csd_v4_gpu.py:47,163–175,198–210` — Only 80 Hz enforced. Missing samples are skipped and fallback energy can still be labeled 100 Hz.
- `bench_wd_csd_v4_gpu.py:562–574,622–632` — Default coverage omits 16K. Dory L5 is optional. No live zero-violation results established.
- `bench_wd_csd_v4_gpu.py:59–66,442–450,580–583,647–655` — Relative destination validated, but predictable `.tmp` follows symlinks. Results publish before teardown and exit-VRAM validation.

**Checks passed**
- `wd_csd_v4_triton.py:205–207,257–269,688–715` — Unsigned INT4 nibble order, zero offset, cluster scales and GQA indexing agree.
- `wd_csd_v4_triton.py:87–112,131–154` — Independent per-query-head compaction. No fused GQA-union dropping mechanism.
- `wd_csd_v4_triton.py:155–175,198–226,318–340` — Disjoint workspace queue partition verified analytically and by CPU enumeration for C=0..4096. Empty splits reduce safely to zero.
- `bench_wd_csd_v4_gpu.py:135–139,222–241,393–416,491–532,647–655` — Flash-only shared-scale timing, original-FP64 comparisons and strict NVML v2 `<50 MiB` exit check present.

Read-only CPU audit completed. Fraction oracle passed 5/5 and 9/9 planted faults. AST scan found zero bare asserts across all four Python files. No GPU execution or file modifications.

**Hold GPU benchmarking until P0 findings are resolved.**
