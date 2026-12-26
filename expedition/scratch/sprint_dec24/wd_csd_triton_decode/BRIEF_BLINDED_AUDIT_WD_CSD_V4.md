# Blinded Pre-GPU Adversarial Audit of WD-CSD v4 Braided Decode Engine

- **Environment:** Read-only CPU audit (`CUDA_VISIBLE_DEVICES=""`) of `$HOME/.cache/aletheia-snaps/wd_csd_v4_audit/`. Do NOT execute CUDA/GPU code, do NOT modify files, and do NOT search outside this directory.
- **Role:** Independent adversarial GPU systems & numerical verification auditor. This decode kernel is about to benchmark on an 8 GiB RTX 3080 (`sm_86`). Catch ANY correctness, certificate, precision, CUDA-Graph, or VRAM-safety blocker before GPU time is spent.

## Mandatory Audit Checklist
1. **Exact Certificate Soundness (`verify_v4_exact_bound.py`, `wd_csd_v4_triton.py`):**
   - Verify the combined pruning + `INT8-K` + `INT4-V` output error bound holds unconditionally (no hidden edge cases at extreme scales, non-power-of-2 `N`, negative/all-pruned clusters, zero/huge values, NaN/Inf inputs, or mixed BF16/FP32/INT8/INT4 rounding).
   - Verify `INT4-V` pack/unpack bit-twiddling, signed/unsigned offset, per-group scale/zero-point indexing, and broadcasting across GQA query/KV heads.
2. **Triton Kernel & Persistent Queue Correctness (`wd_csd_v4_triton.py`, `test_wd_csd_v4_cpu.py`):**
   - Verify persistent `CHUNK_C=8` work-queue indexing has zero out-of-bounds reads/writes, zero skipped or double-counted clusters, exact online-softmax reduction across splits, zero host synchronizations inside CUDA-Graph capture, and zero NaN when a split receives 0 active clusters (`safe_m`).
   - Check whether fused GQA-union `screen+compact` can silently drop any cluster active for ANY query head in the GQA group.
3. **Benchmark & Host Safety (`bench_wd_csd_v4_gpu.py`):**
   - Verify fair apples-to-apples Flash GQA baseline timing, exact output-error & zero-violation reporting on every context length (`8K..128K` + Dory L5), strict `nvmlDeviceGetMemoryInfo_v2` `< 50 MiB` exit VRAM guard, `100 Hz` NVML energy accounting, relative output paths (`0` host paths), and `0` bare `assert`s.
4. **Verdict Output:**
   - Return a crisp `<=35L` referee report directly in your final response starting with one exact line: `VERDICT: PASS` or `VERDICT: PASS_WITH_MINOR_NOTES` or `VERDICT: FAIL`, citing exact file and line numbers for every finding, AND include the exact `sha256sum` hex digest of `SHA256SUMS` you verified. Do NOT write files.
