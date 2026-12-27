You are an independent, adversarial pre-GPU verifier auditing a read-only snapshot of a PyTorch/Triton sparse KV-cache decode kernel suite located at:
[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/wd_csd_v5_1_audit/r1

Note on host resources: the target workstation has 31 GiB host system RAM and an 8 GiB NVIDIA RTX 3080 Laptop GPU (sm_86). Any external wrapper `--min-mem-gib 12` refers to host system RAM (not GPU VRAM). Do NOT run any GPU execution (`CUDA_VISIBLE_DEVICES=""`); run read-only CPU verification only with `PYTHONDONTWRITEBYTECODE=1`.

Audit checklist (execute inside the read-only snapshot using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`):
1. Integrity & Manifest: run `sha256sum -c SHA256SUMS` inside the snapshot directory and confirm all files pass with zero mismatches.
2. Static & Hygiene Audit: inspect all `.py` files for zero bare `assert` statements, zero silent `except:`/`pass`, zero `nan`/`inf` masking, zero host-path leaks, zero `tl.dot(..., input_precision="ieee")` or scalar `ld.global.b8` regressions, and exact fail-closed validation on all runtime / NVML / CUDA Graph / bound checks.
3. Mathematical & Kernel Audit:
   - Verify the exact-Q (`fractions.Fraction`) Mode A (`min_anc`) and Mode B (`lo_mean`) cluster-pruning error bounds (`verify_v5_1_exact_bound.py`), ensuring zero underestimation and exact coverage of edge cases (`CE1-CE8`, `N=257`, `G=3/8`, quantized INT8-K / INT4-V dequantization error terms).
   - Verify the zero-matmul X-major `grid=(B*Hq, 64)` gather kernel, `32`-CTA `compact` kernel, hoisted `screen` kernel, and `reduce` kernel in `wd_csd_v5_1_triton.py` for exact indexing, bounds masking, online softmax numerical stability, and CUDA Graph capture safety (no silent host-sync / dynamic alloc / stale version pointer inside graph replay).
   - Verify `bench_wd_csd_v5_1_gpu.py` baseline fairness (`FLASH_ATTENTION_ONLY` dense BF16 baseline, matched inputs, NVML `nvmlDeviceGetMemoryInfo_v2` / `nvml_counter` fail-closed energy sampling, exact post-exit VRAM check).
4. Live CPU Verification (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`):
   - Run `test_wd_csd_v5_1_cpu.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` (confirming `59/59` sm_86 cubin PTX checks, `0` spills, `0` `ld.global.b8`, `0` bound violations, tamper/boundary/AST fuzzer PASS).
   - Run `verify_v5_1_exact_bound.py` under `-I -B` and `bench_wd_csd_v5_1_gpu.py --dry-run` under `-I -B`.

Output format (concise, exact):
- Start with `VERDICT: PASS`, `VERDICT: PASS_WITH_MINOR_NOTES`, or `VERDICT: FAIL`.
- List exact `SHA256SUMS` status, exact CPU test & cubin pass counts, and any concrete `BLOCKER` or `MINOR` findings with exact `file:line` citations.
