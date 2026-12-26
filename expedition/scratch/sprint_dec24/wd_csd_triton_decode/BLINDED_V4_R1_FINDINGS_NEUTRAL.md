VERDICT: FAIL
SHA256SUMS SHA-256 `cb628e190a189557e45c1ef34c39c39f1599a6f7d6c2fb7d54a35a26eceaa428`
All five manifest entries verified. Read-only CPU audit, zero GPU execution, zero file modifications.

**P0 — Certificate blockers**
- `verify_v4_exact_bound.py:50–78`, `test_wd_csd_v4_cpu.py:201–214,246–252`, `bench_wd_csd_v4_gpu.py:337–355,379–384` — Both references reuse quantized K. The theorem omits INT8-K softmax perturbation entirely.
- `wd_csd_v4_triton.py:427–434,203–207` — Counterexample with scale 1, K=[(1,512),(0,512)], Q=(16,0), V=[1,−1]. INT8 collapses both logits to zero. Error 0.999999775 exceeds certificate 0.066666734 with no pruning.
- `wd_csd_v4_triton.py:451–461,218–220` — FP32 counterexample with V=[8388608,8388616,8388624]. Middle value reconstructs as 8388615. Error 1 exceeds certified 0.533333870.
- `wd_csd_v4_triton.py:185,207–228` — Even exact stored K fails. K=[(1,1,127),(1,0,127),(−2,−1,127)], Q=(2²⁶,2,0), V=[1,−1,0], scale 1. FP32 merges the leading logits. Error 0.761594 exceeds 0.066667.
- `wd_csd_v4_triton.py:497,509–522,565` — Caller-supplied `v_delta_max` defaults to zero without validation. Full-range ±2⁵⁰ V also produces a scale rejected by line 516.
- `wd_csd_v4_triton.py:55–59,643–645` — CUDA finiteness relies on debug-dependent `tl.device_assert`. The CPU-only NaN test at `test_wd_csd_v4_cpu.py:334–343` cannot establish production rejection.

**P1 — Kernel and capture**
- `wd_csd_v4_triton.py:316–317,620–621`, `bench_wd_csd_v4_gpu.py:500` — Inference tensors bypass version tracking, allowing stale screening metadata after mutation.
- `wd_csd_v4_triton.py:662–667` — Workspace reuse checks metadata without validating backing-buffer capacity, device or dtype. Unconditional memory safety is unsupported.
- `wd_csd_v4_triton.py:461,732–734` — `.item()` synchronizes quantization and selection-return paths. Default warmed decode has no explicit host synchronization. Capture/replay remains unverified.
- `wd_csd_v4_triton.py:74–98,113–136` — Screening shares KV loads but compacts independently per query head. No fused GQA union exists. No cross-head omission found.
- `wd_csd_v4_triton.py:133–152,173–210,232–264` — CPU reconstruction passed CHUNK_C=8 partitioning for every count 0–4096 across all tile caps. Empty splits reduce safely for finite inputs.
- `test_wd_csd_v4_cpu.py:299–302,328–329` — Both successful interpreter workloads use CHUNK_C=4, leaving production queue execution uncovered.
- `wd_csd_v4_triton.py:182–185,213–220,455–477` — Unsigned nibble order, affine offset, cluster indexing and GQA mapping are consistent.

**P1 — Benchmark and host safety**
- `bench_wd_csd_v4_gpu.py:434–440` — Efficient/math fallback permitted. Flash GQA timing and fallback VRAM safety are unverified.
- `bench_wd_csd_v4_gpu.py:359–384,438,465–468` — Missing original-K dense error, baseline numerical parity and explicit violation counts. Fixed tolerances weaken exact claims.
- `bench_wd_csd_v4_gpu.py:147–152,176–195` — Nominal 100 Hz sampling only. Missing telemetry and inadequate cadence can pass.
- `bench_wd_csd_v4_gpu.py:388–396,426,566` — Absolute output default and unrestricted destination. Only serialized metadata uses a basename.
- `bench_wd_csd_v4_gpu.py:118–122,406–407,574–589` — Strict NVML v2 preflight and post-child `<50 MiB` checks are correctly implemented. AST inspection found zero bare asserts across all four Python files.

**Release decision — Hold GPU benchmarking until the certificate counterexamples, production finiteness guard and Flash-only baseline are resolved.**
