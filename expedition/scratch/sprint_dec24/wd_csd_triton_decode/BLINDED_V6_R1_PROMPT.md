You are performing a read-only blinded technical audit of the snapshot at:
`[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/wd_csd_v6_audit/r1`

This is a Triton sparse-decode attention kernel (`WD-CSD v6`, hybrid ball-box exact pruning `min(||q||*R_mid, |q|.h_c)` with ExactPivot and `StageGraphsV6` per-stage CUDA Graph timing) and its CPU/GPU verification and benchmarking suite.

Audit steps (READ-ONLY; do NOT modify any files; do NOT run live GPU benchmarks — CPU-only / `CUDA_VISIBLE_DEVICES=""`!):
1. Verify `sha256sum -c SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/wd_csd_v6_audit/r1` (must be 5/5 OK) and verify `sha256sum SHA256SUMS` equals `46895077b210d4664b0fc0f7dab0d88b741b297b102a5d7d3a8e160326ace245`.
2. Inspect `wd_csd_v6_triton.py`:
   - Verify exact mathematical soundness of the interleaved `u16` `BMinMax` + `BScale` + `RMid` hybrid bound (`min(||q||*RMid, |q|.h_c)`), ExactPivot handling (including `N % BC != 0` tail clusters and simplex edge cases), and zero-violation guarantees in both Mode A and Mode B (`BF16`, `INT8-K/INT4-V`).
   - Check `StageGraphsV6` / `CUDAGraphV6` / `BoundV6Decode` for silent aliasing, stale workspace pointers, version-tracked MAC validation, or eager-vs-graph timing conflation.
   - Confirm zero bare `assert`s, zero silent fallbacks, and clean register/SMEM bounds (`0` spills, `0` `ld.global.b8`).
3. Inspect `bench_wd_csd_v6_gpu.py`, `verify_v6_exact_and_overhead.py`, and `test_wd_csd_v6_cpu.py`:
   - Confirm fair apples-to-apples head-to-head comparison against Dense BF16 Flash and `WD-CSD v5.1`, head-chunked FP64 zero-violation auditing, symlink-safe relative atomic output paths, NVML energy capture, and `EXIT_VRAM_MIB < 50` checks.
4. Run CPU-only verification in isolated mode (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`) on `verify_v6_exact_and_overhead.py`, `test_wd_csd_v6_cpu.py`, and `bench_wd_csd_v6_gpu.py --dry-run` (or verify R4 parity with `-I -O -B`).

Output requirements:
- Include the exact 64-hex `sha256sum SHA256SUMS` hash `46895077b210d4664b0fc0f7dab0d88b741b297b102a5d7d3a8e160326ace245` verbatim.
- End your report with a standalone verdict line: `VERDICT: PASS` (if zero blockers) or `VERDICT: FAIL` (if any blocker exists), plus a concise breakdown of verified checks and any blocking or non-blocking findings.
