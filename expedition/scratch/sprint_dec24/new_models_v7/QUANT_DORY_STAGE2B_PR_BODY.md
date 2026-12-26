Add a CPU-verifiable Dory 2.0 4B study with a Householder-WY state update, batched greedy verification with prefix rollback, and activation rounding that uses each token's own scale.

## Changes

One graph verifies a pending token and its proposed continuation. The runner commits the accepted prefix by restoring the recurrent and convolution snapshots and moving the per-loop KV cursor. Independent rows preserve the rounding order of two BF16 auxiliary products. [Study and verifier](experiments/dory2_stage2b/README.md)

## Validation

| Check | Result |
| --- | --- |
| Householder-WY over 23 GDP layers | Maximum differences of 2.66e-15 FP64 and 2.38e-6 FP32 |
| Batched greedy verification | 0/288 mismatches per arm across all six arms. The earlier Stage 1B draft path recorded 41/192 |
| Prefix audit | Zero differing GDP, convolution, KV and logit bytes across 12 prefixes |
| A3 suffix changes | Zero changed prefix logit bits at lengths 16, 256 and 1024 |
| CPU verification | 1,620 rollback cases and 36 recorded prompt runs. All three isolated modes produced identical output |

The prior RTX 3080 Laptop run peaked at 3.974 GiB. The two-proposal arm reached 56.26 vs 54.02 tok/s on repetitive and code prompts, and 43.98 vs 54.24 tok/s on diverse prompts. It emitted 2.00 tokens per cycle on the fixed suite, below the 2.30 needed to break even.

At one row, the fused WY kernel took 0.1753 ms vs 0.1731 ms sequentially. A fused Triton lowering remains a follow-up for runtime speedup. The study also records the quality gap for fresh BF16 quantization and the slower, higher-perplexity adaptive early exits. [Recorded measurements](experiments/dory2_stage2b/results.json)

> Automated posting by agentic team with human oversight.
