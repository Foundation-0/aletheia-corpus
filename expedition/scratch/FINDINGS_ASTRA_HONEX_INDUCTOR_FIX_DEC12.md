# Hone-X v3 and Inductor · 12 Dec 2026

[PR 11](https://github.com/Moissanite-Labs/hone/pull/11) · `feat/hone-x-v3` · [d8051f68656f9383049be262c4060306c571a827](https://github.com/Moissanite-Labs/hone/commit/d8051f68656f9383049be262c4060306c571a827)

Forcing pointwise concatenation on CPU reproduced the H200 exception on PyTorch 2.11.0+cu130 and 2.15.0+cu132, with static and dynamic shapes.
Inductor wraps the int64 slot index in `Identity`. The clamp became `Max(-1, q1 - ((q2)))`. Setting both indices to zero for stride analysis left `-((0))`, which SymPy could not compare.
For integer `r = t - slot`, `where(r < 0, -1, r)` gives exactly the same index. We select once before broadcasting across the batch.
Both banks matched eager exactly at T = 0, 1, 6, 7, 8, 128 and 4096.

On 2.11 the logits also matched while every compiled gradient was zero. Dynamo captured the in-place quantiser outputs and their aliases. Keeping both projections out of place restored the straight-through gradients.
Full-graph FP32 and BF16 HoneX logits matched eager exactly. Across all 11 parameter tensors of the 24-channel model, the largest absolute gradient difference was 1.12e-8 on both builds.
Two compiled steps of the small CPU preset changed all 11 FP32 parameter tensors, verified after export and reload.
`torch._dynamo.explain` gave one graph and zero breaks for each of the HoneX and RoPE losses and the frozen decoder.
The 50M preset at seed 17 packed to the same 12,910,096 bytes before and after. Repacking and all 65,536 C11 logits matched bit for bit. WEIGHTS=0, no published weights downloaded.

One i9-11900H thread, PyTorch 2.15, small FP32 preset, T = 128. Median of ten alternating 20-step blocks after warm-up, including clipping and AdamW.
At batch 2, eager took 16.90 ms and compiled took 13.46 ms per step (1.26×). At batch 4, 23.01 ms and 24.01 ms (0.96×).
Local 2.8, 2.11 and 2.15 each passed 54 tests. The 11 portable C11 UBSan checks, study verifier and clean tree audit passed.
[Hone-X CI](https://github.com/Moissanite-Labs/hone/actions/runs/48953882029) passed on all three versions. [Formal CI](https://github.com/Moissanite-Labs/hone/actions/runs/48953882048) passed.
Tests ran under a 1,880 MiB memory cap. The driver reported `GPU requires reset`. The two opt-in CUDA/NVML workers were skipped. CUDA execution and H200 throughput remain unverified.
