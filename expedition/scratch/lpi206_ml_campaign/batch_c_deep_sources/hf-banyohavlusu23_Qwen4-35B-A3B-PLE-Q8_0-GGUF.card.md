---
base_model: Qwen/Qwen4-35B-A3B
license: apache-2.0
library_name: gguf
tags:
- qwen4
- qwen4-35b-a3b
- ple
- engram
- gguf
---

# Qwen4-35B-A3B Standalone `Q8_0` PLE / Engram Table (`--ple`)

Standalone 20.5B Per-Layer Embedding (`per_layer_token_embd.weight`) table exported directly from `Qwen/Qwen4-35B-A3B` BF16 via `convert_hf_to_gguf.py --ple-only` and quantized to `Q8_0` (~20.8 GB).

Download once and pair with any `--no-ple` `Qwen4-35B-A3B` backbone GGUF using `llama-server --ple Qwen4-35B-A3B-PLE-Q8_0.gguf` (CPU/mmap offloaded).
