# Field Notes from Shipping `Tess-4.5-26B-A3B` on `Inkling-2-Mini`

Every safeguard in `finetune-inkling-2-mini` comes from a concrete bug or discovery hit while training, merging, quantizing, serving, and evaluating `Inkling-2-Mini`:

1. **`tinker-cookbook 0.6.0` / `tml-renderers 0.4.x` silently tokenized `Inkling-2-Mini` with `o200k` instead of `h200k`.**
   An environment created a week earlier for `Inkling-2-Small` imported cleanly for `Inkling-2-Mini`, never raised an error, and returned `O200kBaseChatTokenizer` because `"Inkling-2-Mini"` wasn't in `0.6.0`'s registry yet. Upgrading to `tinker>=0.40.1`, `tinker-cookbook>=0.7.1`, `tml-renderers>=0.5.0` fixed it immediately (note that `0.7.1` wraps the tokenizer in `TmlRenderersTokenizerAdapter`, exposing the inner `H200kBaseChatTokenizer` on `.tml_tokenizer`). `scripts/inkling2.py` unwraps `.tml_tokenizer` and asserts `"H200k"` + `renderer == "tml_v0"` unconditionally.

2. **Patch BOTH sync and async LoRA constructors in `tinker>=0.40.1`.**
   `tinker_cookbook.supervised.train.main` calls `ServiceClient.create_lora_training_client_async` rather than the synchronous method. Patching only `create_lora_training_client` would silently ignore `train_mlp=False` and train an unmergeable `5.2 GB` all-linear adapter instead of the `99.5 MB` attention+unembed adapter. `scripts/train.py` patches both and prints the `[lora]` line on startup.

3. **`adapter_config.json` says `"target_modules": "all-linear"` even when `train_mlp=False`.**
   Don't panic when inspecting `adapter_config.json` from a `--adapter release` run. Check the tensor keys in `adapter_model.safetensors` (`python scripts/merge_lossless.py check --adapter-dir ...`): an attention+unembed run has exactly `290` tensors (`145` modules × `lora_A`/`lora_B`) and `99.5 MB` on disk.

4. **Tinker serves `Inkling-2-Mini` at 1,048,576 (1M) tokens natively — no 256K transplant step.**
   Unlike `Inkling-2-Small`, `tinker://<run>:train:0/sampler_weights/final` on `Inkling-2-Mini` accepts 1M-token prompts directly (`$0.15/M` uncached, `$0.015/M` cached, `$0.50/M` output) and hit 98.6% prompt-cache reuse on SWE-Bench Pro.

5. **Exact local merge takes ~5.5 seconds on a laptop CPU (no cloud box needed).**
   `Inkling-2-Mini` is `20.16 GB` (`1` main shard + `mtp.safetensors`). Patching the `145` BF16 attention + unembed tensors in FP32 while preserving NVFP4/MXFP8 experts, all `144` loop-controller tensors (`layers.6..17.controllers.*`), vision, and `mtp.safetensors` byte-for-byte takes under 6 seconds on Mac CPU with ~42 GB of disk.

6. **Native 17.6 GB NVFP4 GGUF needs `llama.cpp` PR `#33062` + `PYTHONPATH="$LLAMA_CPP/gguf-py"`.**
   Two traps during GGUF export:
   - Without `PYTHONPATH="$LLAMA_CPP/gguf-py"`, an older `gguf` package inside `.venv` shadows the checkout's `gguf-py` and crashes because `GGMLQuantizationType.NVFP4` is missing.
   - Passing `--outtype auto` with `llama.cpp` PR `#33062` repacks layers `0–19` NVFP4 experts directly (`NVFP4 --> NVFP4`) into a `17.6 GB` GGUF (`+ 642 MB` BF16 `mmproj` + `749 MB` BF16 `dspark`).

7. **RTX 4090 (24 GB) FlashAttention VMM OOM at 27K tokens — and the flat 23.3 GiB 256K fix.**
   Booting `llama-server` on a 24 GB GPU with `-c 262144`, default `--fit on`, F16 KV, and DSpark left ~533 MiB free at idle, then crashed with `CUDA error: out of memory` (`ggml_cuda_vmm_alloc`) inside FlashAttention once prompts grew past ~27K tokens. Using `-ngl 99 --fit off -c 262144 -np 1 -fa on -ctk q8_0 -ctv q8_0` (without `mmproj`/DSpark) locks VRAM flat at `23.3 / 24.5 GiB` across the entire 256K window at `74–92 tok/s` (or `-c 204800` with DSpark + `-ctkd q4_0 -ctvd q4_0` at `~158 tok/s`).

8. **`llama-server` drops tool calls if `tools` is omitted from `/v1/chat/completions`.**
   When curling `llama-server` with an agentic system prompt, always include `"tools": [...]` in the JSON body; otherwise if the model emits `<|tool_call|>`, `llama-server` strips it and returns `content: ""`.

9. **Never trust 0-token "failures" in containerized SWE benchmarks without checking `exit 139`.**
   7 of 51 SWE-Bench Pro tasks initially scored `0.0` with `0` tokens because `uv` Python 3.12 segfaulted (`SIGSEGV`, exit 139) inside Alpine/older Linux containers under Modal gVisor, masked by `| tee` without `pipefail`. Re-running those 7 tasks via host-side `HostMiniSweAgent` recovered **5/7** passes (`37/51 → 42/51`, **82.4%**).
