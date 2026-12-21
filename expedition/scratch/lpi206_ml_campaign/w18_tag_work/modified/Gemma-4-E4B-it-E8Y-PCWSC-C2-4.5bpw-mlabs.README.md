---
license: apache-2.0
license_link: LICENSE
base_model: google/gemma-4-E4B-it
base_model_relation: quantized
language:
- en
library_name: transformers
pipeline_tag: image-text-to-text
tags:
- quantization
- e8-lattice
- 4.5-bit
- moissanite-labs
- gemma4
- research
- research-iteration
---

# Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs

> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.

## In plain words

Moissanite Gemma-4-E4B is a 4.5-bit compressed copy of Google's Gemma 4 E4B instruction model, which takes text (and images) and writes replies. It is built from the original weights, with the 342 language-model linear layers repacked into a lattice format that stores 256 weights in 144 bytes, while embeddings, norms, vision and audio towers stay in 16-bit. It is for people who want to run the model with less memory: the whole checkpoint is 10.76 GiB instead of 16.04 GiB, and it fits in a 12 GiB GPU when loaded through the bundled Triton runtime. It is not a new model and it inherits the base model's limits; on MMLU it scores 32.50% against 35.83% for the 16-bit original, so expect a small quality loss. The honest trade-off is that the fused Triton kernel is slower in this measurement (7.945 tok/s) than the unpacked 16-bit path (20.580 tok/s), so the packed runtime buys memory, not speed. Use the chat template when prompting it, and compile the included C library if you want CPU inference.

| Quick read | Result |
| :--- | :--- |
| Base model | google/gemma-4-E4B-it (instruction tuned, text and images) |
| Weight size | 4.5044 bits per weight (E8 lattice, 144 bytes per 256 weights) |
| Checkpoint size | 10.76 GiB, down from 16.04 GiB (1.49x smaller overall) |
| Language layers | 3.55x smaller (2.07 GiB vs 7.35 GiB) |
| GPU memory when packed | 9.540 GiB allocated, 10.165 GiB peak |
| Quality, WikiText-2 | 66.9615 perplexity vs 68.8386 for the 16-bit model |
| Quality, C4 | 59.8317 perplexity vs 62.5761 for the 16-bit model |
| Quality, MMLU | 32.50% (39/120) vs 35.83% for the 16-bit model |
| Generation speed on H200 | 7.945 tok/s packed Triton, 20.580 tok/s unpacked |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Wishart ridge damping:** the quantization error calculation uses a slightly inflated version of each layer's statistics matrix, so the math never divides by something near zero. It is like adding a little water to a nearly empty tank before measuring it.
- **Realized-error channel scaling guard:** before rotating a block of weights, each input channel gets its own scale, and the method tries a few scale values and keeps the one with the smallest actual error after packing. The order matters: scaling first, rotation second.
- **Low-rank static fallback guard:** some narrow layers carry almost no independent information (effective rank as low as 1.00). For those, the method switches from error-feedback quantization to a simpler fixed projection, which removed all 18 factorization failures.
- **Register-direct E8 packing:** each 256-weight block is stored as even-parity 4-bit nibbles in the Gosset E8 lattice, a dense sphere packing in eight dimensions, with one parity bit that a verifier can check offline. All 493,158,400 blocks passed the parity check.

`Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs` is a `4.5044 bpw` quantized release of [`google/gemma-4-E4B-it`](https://huggingface.co/google/gemma-4-E4B-it) (`Gemma4ForConditionalGeneration`) packed in the zero-LUT, register-direct Gosset $E_8$ lattice format (`SQ4_E8Y`, `144 bytes / 256 weights = 4.5000 bpw` payload plus FP16 column inverse scales).

## Why Gemma-4-E4B-it Breaks Naive Hessian Quantization

Across its `42` language layers (`342` quantized linear projections, `3,945,267,200` weights), Gemma-4-E4B-it includes low-width `per_layer_input_gate`, `per_layer_projection`, and narrow attention projections whose activation Gram matrices collapse to effective rank as low as `1.00` (`114` of `342` projections measure effective rank below `32`, median `99.13`). Under standard undamped Hessian error feedback ($a = 0$), `18` Cholesky factorizations fail outright and out-of-domain C4 perplexity explodes (`224.35 -> 253.72`), while scalar 4-bit round-to-nearest collapses WikiText-2 (`115.68 -> 175.58`) and MMLU (`35.83% -> 24.17%`).

This release fuses four complementary mechanisms into one unified quantization pass:

1. **Wishart ridge damping:** Column scaling uses damped covariance $H_{\mathrm{col}} + 0.015\bar{h}I$ and error feedback uses $H_a = H + 0.15\bar{h}I$ in FP64 Gram precision, eliminating singular Hessian updates.
2. **Realized-error channel scaling guard in exact non-commuting order:** Per-channel scaling $D_\alpha$ is applied strictly before the block-$8$ Hadamard rotation $(W D_\alpha) H_8$ (never commuted past $H_8$), selecting the best realized $E_8$ output MSE over $\alpha \in \{0.0, 0.25, 0.375, 0.5\}$ plus a dyadic power-of-2 fallback (`253` layers selected $\alpha=0.5$, `85` selected $\alpha=0.375$, `2` selected $\alpha=0.25$, `2` selected dyadic $\alpha=0.5$).
3. **Low-rank static fallback guard:** Whenever a layer's activation Gram effective rank falls below `32`, activation-ordered superblock-256 Cholesky error feedback is automatically replaced by static preconditioned $E_8$ projection (`228` activation-ordered GPTQ layers, `114` low-rank-guarded static layers, **`0` Cholesky failures**).
4. **Register-direct Gosset $E_8$ lattice packing (`SQ4_E8Y`):** Each 256-weight superblock packs into `144` bytes (`FP32` super-scale, `8` uint8 sub-scales, `32`-bit coset mask, and `128` bytes of even-parity 4-bit nibbles). Offline verification across all `493,158,400` $E_8$ blocks confirms **`0` parity violations** and max FP16 scale roundtrip difference `0.00390625`.

## Footprint Breakdown

All `342` language-model linear projections (`3.945B` weights) are packed in `SQ4_E8Y`. Embeddings, norms, vision/audio towers, and non-linear heads remain intact in `bfloat16`:

| Component | BF16 Reference | Packed `SQ4_E8Y` Release | Compression |
|---|---:|---:|---:|
| Quantized language linear weights (`342` layers) | `7,890,534,400 B` (`7.35 GiB`) | `2,221,401,088 B` (`2.07 GiB`, `4.5044 bpw`) | **`3.55x`** |
| Untouched BF16 tensors (embeddings, vision/audio, norms) | `9,333,846,484 B` (`8.69 GiB`) | `9,333,846,484 B` (`8.69 GiB`) | `1.00x` |
| **Total checkpoint on disk (`3` safetensors shards)** | **`17,224,380,884 B` (`16.04 GiB`)** | **`11,555,568,004 B` (`10.76 GiB`)** | **`1.49x`** |

## Held-Out Benchmarks

### 1. BOS-Grounded Reload Verification (`bos_token_id=2`)

Gemma-4 instruction checkpoints require explicit beginning-of-sequence (`bos_token_id=2`) grounding. Reloading the exported `SQ4_E8Y` shards from disk via `*_e8y_runtime.py` (`0` parity violations, `0` missing keys, `0` unexpected keys) and evaluating `32,736` tokens per split with `bos_token_id=2` prepended (`bos2_grounded_eval.json`):

| Arm | WikiText-2 PPL (`bos=2`) | C4 OOD PPL (`bos=2`) |
|---|---:|---:|
| BF16 Reference (`google/gemma-4-E4B-it`) | `68.8386` | `62.5761` |
| **Converged `SQ4_E8Y` (this release)** | **`66.9615`** (`-1.8771`) | **`59.8317`** (`-2.7444`) |

### 2. Controlled 5-Arm Ablation (Raw Unformatted Stream, `65,472` Tokens/Split)

All five arms ran under identical calibration (`49,152` tokens) and evaluation splits on a single NVIDIA H200 SXM (`BENCHMARK_RECEIPT.json`):

| Arm | WT2 PPL (raw) | C4 OOD PPL (raw) | MMLU (`120` Q) | NIAH (`9` Q) | Cholesky Failures |
|---|---:|---:|---:|---:|---:|
| BF16 Reference | `115.6760` | `224.3532` | `35.83%` (`43/120`) | `100.0%` (`9/9`) | — |
| RTN 4-bit (`g=32`) | `175.5831` | `211.6955` | `24.17%` (`29/120`) | `100.0%` (`9/9`) | — |
| Unguarded AWQ ($\alpha=0.5$) | `137.4431` | `223.4840` | `35.00%` (`42/120`) | — | — |
| Undamped GPTQ ($a=0$) | `110.3888` | `253.7199` | `31.67%` (`38/120`) | — | **`18`** |
| **Converged `SQ4_E8Y` (this release)** | **`114.1834`** | **`220.5647`** | **`32.50%`** (`39/120`) | **`100.0%`** (`9/9`) | **`0`** |

### 3. Official Chat-Template Generation & GSM8K Check

Using the bundled `chat_template.jinja` (`enable_thinking=False`, greedy decoding, `chat_eval_verification.json`), the reloaded checkpoint produces coherent technical derivations, exact arithmetic (`17 x 23 = 391`), and scores **`10/32` (`31.25%`) on GSM8K** under a `max_new_tokens=256` generation cap (remaining misses reflect verbose Markdown step-by-step explanations truncating before the `#### <answer>` line at 256 tokens; verbatim samples and tails are archived in `chat_eval_verification.json`). Always apply the tokenizer's chat template rather than raw text prompts when prompting this `-it` checkpoint.

## Telemetry (Provisional Datacenter NVML)

`energy_power_status`: `UNCONTROLLED_DATACENTER_PROVISIONAL_TELEMETRY`

Measured on NVIDIA H200 SXM at `~99 Hz` NVML polling across identical `386`-token decode windows (`nvml_telemetry.json`, `BENCHMARK_RECEIPT.json`):

| Arm | Sample Rate / Count | Throughput | Avg Power | Energy / Token | Mean Temp / Throttle |
|---|---:|---:|---:|---:|---:|
| BF16 Reference | `99.09 Hz` (`2,309` samples) | `16.565 tok/s` | `140.454 W` | `8.478817 J/tok` | `36.0 C` / `0x0` |
| **Converged `SQ4_E8Y` (unpacked BF16)** | `99.12 Hz` (`1,859` samples) | `20.580 tok/s` | `146.056 W` | `7.096918 J/tok` | `37.0 C` / `0x0` |
| **Converged `SQ4_E8Y` (fused zero-materialization Triton)** | `98.80 Hz` (`4,514` samples) | `7.945 tok/s` | `166.924 W` | `21.010293 J/tok` | `35.7 C` / `0x0` |

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Bundled Zero-Materialization Runtime (`Triton SM80–90` + `C11 AVX-512F/AVX2`)

This release bundles the standalone zero-materialization runtime (`*_e8y_runtime.py`, `sq4_e8y_triton.py`, `sq4_e8y.c`, `sq4_e8y.h`) that keeps all `342` quantized language projections packed in `uint8` and transforms activations $(X D_a^{-1}) H_8$ once per projection (`fused_triton_gemma_verification.json`, `sq4_e8y_cuda_events_h200.json`, `sq4_e8y_cuda_h200_bench.jsonl`):

- **Zero-materialization GPU load & VRAM (NVIDIA H200, `backend="triton"`):** Loads in **`12.02 s`** (down from `152.28 s` when unpacking to BF16, `12.7x` faster cold start) with **`9.540 GiB` VRAM allocated (`10.165 GiB` peak)** vs `16.04 GiB` BF16, `0` parity violations, and `0` missing/unexpected keys.
- **Measured H200 CUDA-event kernel timing (`2560x10240` `down_proj`):** At `B=1`, the v1 Triton kernel runs in `0.1103 ms` (`133.84 GB/s` packed, `max_abs_fp32=3.10e-6`, `171.5x` faster than one-time Python unpack), compared to `0.0183 ms` cuBLAS BF16 (`2,863 GB/s`); at `B=32`, `1.4075 ms` vs `0.0190 ms` (`max_abs_fp32 <= 1.53e-5` at `B=128`, `~1.5e-7` relative error). Use `backend="triton"` when fitting inside a `12 GiB` GPU VRAM budget, or compile the bundled C11 AVX-512F/AVX2 library (`libsq4e8y.so`) for CPU inference (`1.81–2.05x` faster than FP32 on 1 thread, `2.43–2.99x` scaling at 4 threads):

```bash
cc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -fopenmp -fPIC -shared sq4_e8y.c -lm -o libsq4e8y.so
```

## Quickstart & Offline Integrity Verification

Because `SQ4_E8Y` stores packed `144`-byte Gosset $E_8$ superblocks (`*.weight_e8y` + `*.col_inv_scale`), load the repository via the bundled `*_e8y_runtime.py`:

```python
import sys
import torch
from huggingface_hub import snapshot_download
from transformers import AutoTokenizer

repo_dir = snapshot_download("ahrazzle/Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs")
sys.path.insert(0, repo_dir)
# The repository ships one *_e8y_runtime.py; import its loader:
from <runtime module> import <e8y loader>

tokenizer = AutoTokenizer.from_pretrained(repo_dir)
model, info = <e8y loader>(repo_dir, device="cuda", dtype=torch.bfloat16)
print("Reload check:", info)  # parity_violations=0, missing_keys=0, unexpected_keys=0

messages = [{"role": "user", "content": "What is 17 multiplied by 23? Show the calculation briefly."}]
prompt = tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True, enable_thinking=False)
inputs = tokenizer(prompt, return_tensors="pt").to("cuda")
with torch.inference_mode():
    out = model.generate(**inputs, max_new_tokens=160, do_sample=False)
print(tokenizer.decode(out[0, inputs["input_ids"].shape[1]:], skip_special_tokens=True))
```

To verify every $E_8$ block parity bit offline on CPU:

```bash
python3 -B *_e8y_runtime.py verify .
# VERIFIED SQ4_E8Y: quant_layers=342 e8_blocks=493158400 parity_violations=0
```

## Verification Artifacts

- `BENCHMARK_RECEIPT.json`: full 5-arm ablation, per-layer effective rank & mode histogram, NVML telemetry
- `bos2_grounded_eval.json`: `bos_token_id=2` reload verification against BF16 on WikiText-2 and C4
- `chat_eval_verification.json`: chat-templated generation and 32-item GSM8K check
- `fused_triton_gemma_verification.json`, `sq4_e8y_cuda_events_h200.json`, & `sq4_e8y_cuda_h200_bench.jsonl`: zero-materialization Triton SM90 VRAM, generation, NVML, and CUDA-event kernel measurements
- `*_e8y_manifest.json`, `*_e8y_runtime.py`, `sq4_e8y_triton.py`, `sq4_e8y.c`, & `sq4_e8y.h`: packing manifest, fused Triton/C11 runtime, and bit-exact parity verifier
- `SHA256SUMS`: SHA-256 digests covering every file in the release

## License

Derived from [`google/gemma-4-E4B-it`](https://huggingface.co/google/gemma-4-E4B-it) under the Apache License 2.0 (`LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`).
