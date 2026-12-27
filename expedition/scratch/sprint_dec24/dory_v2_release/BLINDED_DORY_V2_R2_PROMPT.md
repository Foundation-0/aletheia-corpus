# Independent Blinded Code & Numerical Audit (Round 2: Chunked Giant-Tensor Quantization & FP64 SQNR Patch)

You are performing a strict, independent, read-only code and numerical audit of the snapshot in:
`~/.cache/aletheia-snaps/dory_v2_r2_audit/`

## Files to Inspect
Read every source file in the snapshot:
- `quant_core.py`
- `quantize_dory_v2_release.py`
- `fused_tfp6_ih4_beam.py`
- `test_dory_v2_release_cpu.py`
- `run_dory_v2_release_gpu.sh`

## What Changed Since Round 1
Round 1 passed CPU gates and ran on an 8 GiB GPU, where `compute_sqnr_db` hit an out-of-memory error casting a 402.6M-parameter tensor (`embed_tokens` / `lm_head`, 3.00 GiB in FP64) while 6.46 GiB was already allocated. This patch introduces chunked FP64 SQNR accumulation and row-chunked quantization for giant tensors (plus any memory-cleanup hardening).

## Mandatory Audit Checklist (Fail-Closed)
1. **Exact Mathematical Equivalence of Chunked FP64 SQNR:** Verify `compute_sqnr_db` (and any chunked helper) produces mathematically identical signal-energy and error-energy sums to full-tensor FP64 evaluation, handles non-divisible sizes/last chunks, zero-error/zero-signal edge cases, and non-contiguous views, while keeping peak FP64 temporary memory bounded (`<= 16 MiB`).
2. **Row-Chunked Giant-Tensor Quantization Exactness:** Verify that row-chunking (`embed_tokens`, `lm_head`, or any huge matrix) preserves per-row / per-group / per-block quantization indices, scales, zero-points, Hadamard/rotation alignment, bit-packing offsets, and metadata with ZERO boundary/padding/off-by-one/scale-indexing corruption!
3. **VRAM Ceiling & Clean Teardown (`8 GiB` GPU Budget):** Trace live tensors during giant-tensor quantization + Tier 1 / Tier 2 export + evaluation to verify peak VRAM stays safely inside an `8 GiB` GPU (no hidden full-tensor FP32/FP64 clones, cached autograd graphs, or dangling references before `empty_cache()`).
4. **Cross-Silicon Bit-Exactness & Integrity:** Verify zero bare `assert` statements in all Python files, `WEIGHTS=0` guard against writing weights into `expedition/`, ANE `Q15.16` + RNA parity, `H_64` bit-exact packing, and `run_dory_v2_release_gpu.sh` guard invocation (`host_resource_guard.py`, `TRITON_DEFAULT_FP_FUSION=1` or clean `-W error` handling, clean teardown).

## Output Format
End your review with an explicit final line:
- `VERDICT: PASS` (if zero Critical/High bugs remain and chunked streaming + VRAM hygiene are sound), OR
- `VERDICT: FAIL` followed by exact `file:line` bugs and minimal concrete fixes.
