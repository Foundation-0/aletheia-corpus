# Swift-Qwen4-35B-A3B evaluation logs

Raw artifacts for the benchmarks on the [Swift Qwen4 35B A3B](https://huggingface.co/ukisai/Swift-Qwen4-35B-A3B) model card: Qwen4-35B-A3B BF16 base vs Swift-Qwen4-35B-A3B (`attn50_mlp_scB_a75`). Every per-sample response, score, config, and run log is included as produced.

| Folder | Benchmark |
|---|---|
| 01-gpqa-diamond | GPQA-Diamond (198 x 5 seeds) |
| 02-mmlu-pro | MMLU-Pro (12,032 x 5 seeds) |
| 03-c-eval | C-Eval (1,346 x 1 seed) |
| 04-ifbench | IFBench (k=5) |
| 05-aime-2026 | AIME 2026 (30 x 5 seeds) |
| 06-livecodebench | LiveCodeBench (32k max tokens, 1,055 x 3 seeds) |
| 07-terminal-bench-2.1 | Terminal-Bench 2.1 (Harbor, terminus-2, k=5) |
| 08-deepswe-v1.1 | DeepSWE v1.1 (Harbor, mini-swe-agent, k=3) |
| 09-reasoning-effort | GPQA-Diamond (198 x 5 seeds) and AIME 2026 (30 x 5 seeds) at "low" reasoning effort; "xhigh" is in 01-gpqa-diamond and 05-aime-2026 |
| 10-quantized-gguf | GPQA-Diamond on Q8_0 and Q4_K_M GGUFs served with llama.cpp (198 x 5 seeds) |

Arm labels: `base` = Qwen4-35B-A3B BF16, `swift` = Swift-Qwen4-35B-A3B. Evaluation settings are in [Benchmark_configs](https://github.com/UkisAI/Benchmark_configs). No files exceeded GitHub's 100 MB limit in the uploaded folders.
