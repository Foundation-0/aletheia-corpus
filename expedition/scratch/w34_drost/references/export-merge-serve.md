# Serving Options, Local Merge, Native NVFP4 GGUF, and Optional Publishing

Choose how you want to use your fine-tuned model — **nothing is uploaded anywhere unless you explicitly choose Option C**:

- **Option A — Serve on Tinker (zero local disk, zero GPU):** Pass `tinker://<run-id>:train:0/sampler_weights/final` as the `model` string to `https://tinker.thinkingmachines.dev/services/tinker-prod/oai/api/v1` (`TINKER_API_KEY`). Serves up to **1,048,576 (1M)** tokens natively with 98–99% prompt caching (`$0.15 / $0.015 / $0.50` per M tokens). Stop here if that's all you need.
- **Option B — Merge locally & self-host (`llama.cpp` on Mac / 24 GB GPU, vLLM, or SGLang):** Download your `99.5 MB` adapter, merge it losslessly in **~5.5 seconds** on your laptop CPU, and either convert to **17.6 GB native NVFP4 GGUF** for `llama-server` or serve the HF directory directly on vLLM / SGLang.
- **Option C — Publish weights to Hugging Face (only if asked, private first):** Upload the merged HF folder and/or GGUF folder to private repos first, verify SHA-256 digests, and only flip visibility when explicitly requested.

---

## Step 1: Download the Adapter and Base Model (Options B & C)

```bash
# 1. Download the PEFT adapter from Tinker (~99.5 MB)
tinker checkpoint download tinker://<run-id>:train:0/weights/final --output ./adapters
# (If Tinker downloads a .tar archive, extract it into ./adapters/final/)

# 2. Download base Inkling-2-Mini (20.16 GB via hf_xet)
hf download thinkingmachines/Inkling-2-Mini --local-dir ./base/Inkling-2-Mini

# 3. Verify all 145 modules map cleanly to BF16 targets before merging
python scripts/merge_lossless.py check \
  --adapter-dir ./adapters/final \
  --base-index ./base/Inkling-2-Mini/model.safetensors.index.json
```

## Step 2: Lossless Local Merge (~5.5 Seconds on Laptop CPU)

```bash
python scripts/merge_lossless.py merge \
  --base-dir ./base/Inkling-2-Mini \
  --adapter-dir ./adapters/final \
  --out-dir ./merged/my-inkling2-mini
```

What `merge_lossless.py` guarantees:
- Computes `bf16(fp32(W) + (alpha / r) * B @ A)` on all **145 BF16 attention + unembed tensors** inside `model-00001-of-00001.safetensors` (`19.53 GB`).
- Copies all **1,099 remaining tensors** — NVFP4 experts (`layers 0–19`), MXFP8 experts (`layers 20–23`), loop controllers (`layers 6..17.controllers.*`), routers, norms, embeddings, vision tower — plus `mtp.safetensors` and configs **byte-for-byte**.
- Verifies zero safetensors byte-size mismatches and writes `MERGE_REPORT.json`.

---

## Step 3a: Native NVFP4 GGUF + `llama.cpp` (`Mac Metal` & `Single 24 GB GPU`)

Upstream `llama.cpp` supports `inkling2` (`inkling2-loop`), vision `mmproj`, and `--spec-type draft-dspark`. With PR `#33062` (native NVFP4 pass-through in `conversion/inkling2.py`), `--outtype auto` repacks layers `0–19` NVFP4 experts directly into GGML `NVFP4` without dequantization loss:

| Artifact | Size | Contents |
| --- | ---: | --- |
| `<name>-NVFP4.gguf` | **17.6 GB** | `744` tensors: `40` NVFP4 (L0–19 experts), `186` Q8_0 (attn, embed/unembed, L20–23 experts), `518` F32 (norms, biases, loop controllers) |
| `mmproj-<name>-BF16.gguf` | **642 MB** | Vision projector (`--mmproj --outtype bf16`) |
| `dspark-<name>-BF16.gguf` | **749 MB** | Bundled DSpark speculative draft head (`--dspark --outtype bf16`) |

### Build `llama.cpp` and convert

```bash
# Build a recent llama.cpp checkout (include PR #33062 if not yet on master)
git clone https://github.com/ggml-org/llama.cpp ~/src/llama.cpp
cd ~/src/llama.cpp
# Apple Silicon Metal:
cmake -B build && cmake --build build --config Release -j
# (On NVIDIA GPU instead: cmake -B build -DGGML_CUDA=ON && cmake --build build --config Release -j)

# Convert merged HF checkpoint -> NVFP4 + mmproj + dspark (~25s total)
LLAMA_CPP=~/src/llama.cpp PYTHON=.venv/bin/python \
  ./scripts/make_gguf.sh ./merged/my-inkling2-mini ./gguf/my-inkling2-mini My-Inkling2-Mini
```

> **PYTHONPATH trap:** `scripts/make_gguf.sh` always prepends `PYTHONPATH="$LLAMA_CPP/gguf-py"`. If you invoke `convert_hf_to_gguf.py` directly without that `PYTHONPATH`, an older `gguf` wheel in your `.venv` will fail with `AttributeError: GGMLQuantizationType.NVFP4`.

### Serve with `llama-server`

```bash
# Apple Silicon (32 GB+): 256K ctx + vision mmproj + DSpark (~49-68 tok/s)
PROFILE=metal LLAMA_CPP=~/src/llama.cpp \
  ./scripts/serve_gguf.sh ./gguf/my-inkling2-mini/My-Inkling2-Mini-NVFP4.gguf

# Single 24 GB GPU (RTX 4090): full 256K ctx, q8_0 KV, --fit off, flat 23.3 GiB (~74-92 tok/s)
PROFILE=cuda24 LLAMA_CPP=~/src/llama.cpp \
  ./scripts/serve_gguf.sh ./gguf/my-inkling2-mini/My-Inkling2-Mini-NVFP4.gguf

# Single 24 GB GPU with DSpark (~158 tok/s at 200K ctx):
PROFILE=cuda24 CTX=204800 DSPARK=1 DRAFT_KV=q4_0 LLAMA_CPP=~/src/llama.cpp \
  ./scripts/serve_gguf.sh ./gguf/my-inkling2-mini/My-Inkling2-Mini-NVFP4.gguf
```

Then run `scripts/probe.py --base-url http://127.0.0.1:8787/v1 --api-key-env NONE` to verify tool calling, greeting restraint, and zero think leaks.

---

## Step 3b: Serve Merged HF Weights on vLLM or SGLang (Single GPU, ~20 GB Weights)

Because the merged HF checkpoint is only `20.16 GB`, a single 48 GB–80 GB GPU (L40S, A100, H100, H200, B200) serves it with massive KV headroom (follows `thinkingmachines/Inkling-2-Mini`'s upstream recipe):

```bash
# vLLM (nightly / >=0.11 with Inkling2 support)
vllm serve ./merged/my-inkling2-mini \
  --reasoning-parser inkling2 --tool-call-parser inkling2 \
  --enable-auto-tool-choice --port 8000

# SGLang
python -m sglang.launch_server --model-path ./merged/my-inkling2-mini \
  --reasoning-parser inkling2 --tool-call-parser inkling2 \
  --host 0.0.0.0 --port 30000
```

When serving on SGLang, run `scripts/merge_check.py` (`render` → `tinker` → `sglang` → `compare`) to confirm per-token logprob parity against your Tinker checkpoint before production use.

---

## Step 4 (Optional, Only When Asked): Publish to Hugging Face Private-First

Never upload weights unless the user explicitly asks, and **always create private repositories first**:

```bash
# Always --private first! Flip visibility only when the user explicitly asks.
hf repo create <org-or-user>/<model-name> --private
hf upload-large-folder <org-or-user>/<model-name> ./merged/my-inkling2-mini --repo-type model --private

# Optional GGUF repo (also private first)
hf repo create <org-or-user>/<model-name>-GGUF --private
hf upload <org-or-user>/<model-name>-GGUF ./gguf/my-inkling2-mini --repo-type model
```

Verify the remote upload by checking each uploaded file's `lfs.oid` (SHA-256) via `huggingface_hub.HfApi().repo_info(..., files_metadata=True)` against `shasum -a 256` of your local merged / GGUF files. Remember Apache 2.0 attribution to `thinkingmachines/Inkling-2-Mini` (`NOTICE` / `LICENSE`).
