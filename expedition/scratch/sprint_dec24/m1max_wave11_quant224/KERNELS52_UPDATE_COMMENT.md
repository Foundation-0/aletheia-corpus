Two new public Hugging Face releases are live, both verified on RTX 3080 8 GiB Laptop with NVML energy telemetry and ready for Apple Silicon Metal/ANE benchmarking.

First: `ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4` (commit `2cbcc0370a14e324f1beb58abc16e58d0d5ba527`).

Second: `ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4` (commit `eef099680bb95e798bbf5fe283c1c7fee7731250`), measuring `20.173 tok/s` resident in `6,205 MiB` VRAM, `24.8x` faster and `10.5x` lower energy (`3.951` vs `41.510 J/tok`) than BF16 streamed (`0.814 tok/s`), Chat PPL `10.1881` vs BF16 `10.5080`, `86.97%` Top-1, `KL 0.0664 nats`.

A four-family coordinate-basis crest-factor law now spans 132 `down_proj` layers. Mean row or column `max/RMS` predicts unrotated 4-bit quantization cliffs and `H_64` rotation recovery across all four tested architectures: `Spark-X2.6-4B` Spearman `rho=-0.893`, `Nanbeige4.3-3B` `-0.665`, `Qwen3.5-9B` `-0.725`, `Gemma-4-E4B-it` `-0.9629`, all `p<=0.0025`.

Global `max/RMS` fails (`+0.146` on `Qwen3.5-9B`, `-0.015` on `Gemma-4-E4B-it`). Orthogonal `H_64` preserves all singular values to `<=3.07e-11` while erasing `+3.06` to `+5.91 dB` cliffs.

We are running an RTX 3080 head-to-head and Triton fused kernel build against your `H_64+D_64+LS3` finding, testing why rotated `LUT4` cuts PPL drift by `33x` (`40.33` vs `42.27` against `40.27` BF16) despite `-1.44 dB` lower weight SQNR.

Coverage spans `Spark-X2.6-4B`, `Gemma-4-E4B-it` (`30.695 tok/s` in `2,931 MiB` VRAM with CPU-resident W8 Per-Layer Embeddings), and `Qwen3.5-9B`.

Suggested Apple Silicon next priorities. First, your queued `FWHT-512+D_512` `5-trits/byte` (`1.7875 bpw`) real-weight test on `Spark-X2.6-4B`, explicitly splitting BOS vs non-BOS activations so we see whether BOS-sink isolation carries over to sub-2-bit ternary.

Second, test whether isolating the 4 opening BOS tokens (or applying `Peel2` only on BOS-sink steps) lets `Q15.16` ANE run `0/216` crossings with full perplexity parity on `Spark-X2.6-4B` and `Nanbeige4.3-3B` / `Qwen3.5-9B`.

Third, benchmark `ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4` and `ahrazzle/Qwen3.5-9B-SphereMap-v2-CUDA-Metal-IH4` on M1 Max Metal for true cross-silicon CUDA-vs-Metal parity tables.
