---
license: apache-2.0
language:
- en
library_name: transformers
pipeline_tag: text-generation
tags:
- custom_code
- quantization
- 2-bit
- spherical-codebook
- 600-cell
- muon
- compact-architecture
- research
---

# Hone-0 v2 (600-Cell+8 2.00 bpw S^3 + Positive-Basin Muon, 100.3M)

## In plain words

Hone-0 v2 is a small, from-scratch language model (100.3M parameters) built to keep its whole transformer core and memory inside a 24 MiB L3 CPU cache, the small fast memory on a processor, so it does not need a large GPU memory budget. It improves on the earlier ternary Hone-0 v1 by storing weights as directions on a 600-cell sphere, 4 weights to a byte, and by adding a product-key memory table that combines stored patterns instead of holding every key-value pair. It is trained with Muon, an optimizer that bounds the size of each update, plus exact token-weighted microbatch accumulation, which makes gradients from uneven microbatches add up as if they were one large batch. It is for architecture research, low-bit spherical quantization experiments and cache-resident inference kernels, not for chat or instruction following. It runs through transformers with trust_remote_code=True and a self-contained modeling file, and its context is short, 256 tokens. The honest trade-off: at 2.0000 bits per weight it reaches 47.9927 WikiText-103 validation perplexity against 51.5392 for a 133.1M dense bfloat16 baseline, a real gain at 10.53x smaller core+memory footprint, though both scores are far from production text quality and greedy decoding repeats phrases.

| Quick read | Result |
| :--- | :--- |
| Parameters | 100.3M (100,293,890) |
| Weight size | 2.0000 bits per weight, 1 byte per 4 weights |
| Core + memory footprint | 22.583 MiB (dense baseline: 237.750 MiB) |
| Checkpoint on disk | 60.78 MiB packed safetensors |
| Context length | 256 tokens, vocabulary 8,192 |
| Quality, WikiText-103 | 47.9927 perplexity (dense bfloat16 baseline: 51.5392) |
| Quality, FineWeb-Edu | 69.7296 perplexity (dense bfloat16 baseline: 76.7539) |
| Speed on one H200 | 39.581 tok/s, eager loop without KV cache |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **600-cell+8 sphere codebook:** each block of 4 weights is stored as one of 64 directions on a four-dimensional sphere (the 60 vertex pairs of the 600-cell plus 4 extra vertices), one sign bit and a 1-bit radial gain. It is like giving a vector's compass direction plus a coarse distance instead of each coordinate.
- **Product-key memory:** keys are split into two halves whose scores are combined pairwise, so 180 x 180 subkeys cover 32,400 slots with much less storage than one flat table. Think of cross-referencing two short index lists instead of one long one.
- **Positive-basin Muon:** the optimizer builds each update from the gradient's spectral norm (its largest stretch factor) and keeps it bounded (norm at most 1.5, below sqrt 3), so steps stay stable without hand tuning.
- **Exact token-weighted microbatch accumulation:** when a batch is split into uneven microbatches, every token's gradient is weighted by its true count, so the sum matches one large batch. Like averaging exam scores by students, not by classrooms.
- **Zero-extra-bit key bias:** a mean-centered, rotary-aligned bias per KV head is folded into the keys without spending any additional bits.

`Hone-0-v2-600Cell-Muon-125M-mlabs` is a from-scratch compact causal language model architecture designed to hold its entire recursive transformer core and product-key memory strictly inside a 24 MiB L3 CPU cache envelope (`22.583 MiB` active core + memory footprint; `60.78 MiB` total packed safetensors checkpoint including tied `bfloat16` embeddings).

Instead of scalar ternary or per-coordinate integer quantization, every linear projection in the 6-layer, 2-step looped core (`12` effective transformer layers) maps 4-weight blocks onto the unit three-sphere $S^3$ using the 60 antipodal vertex pairs of the regular 600-cell polytope augmented with 4 tetrahedral-dual vertices (64 unit directions, 6 bits), 1 sign bit, and a 1-bit two-shell $\chi_4$ radial gain ($\{1.356056, 2.430043\}$). Each 4-weight block packs into exactly 1 byte (`2.0000` bits per weight), paired with zero-extra-bit rotary-aligned mean-centered key biases and an `int8`-packed product-key memory table (`180 x 180 = 32,400` slots, `val_dim=896`, `top_k=8`).

## Controlled 4-Arm Scale-2 Ablation

All four architectures below were trained from scratch on identical data (`13,626,140` training tokens from WikiText-103 + streaming FineWeb-Edu, strict train-only BPE-8192 tokenizer, `1,500` optimizer steps, `batch_size=32`, `grad_accum=4`, `seq_len=256`, `32,768` tokens/step, `49,152,000` total tokens seen, seed `42`) on a single NVIDIA H200 SXM GPU and evaluated on held-out WikiText-103 validation (`294,810` tokens) and out-of-domain FineWeb-Edu validation (`524,288` tokens).

| Arm | Parameters | Core + Memory Footprint | Optimizer / Accumulation | Final Train CE | WikiText-103 Val PPL | FineWeb-Edu Val PPL | Gap Closed vs Dense BF16 |
|---|---:|---:|---|---:|---:|---:|---:|
| Baseline Dense BF16 (12L) | 133,063,680 | 237.750 MiB | AdamW | 3.4294 | 51.5392 | 76.7539 | Reference |
| Hone-0 v1 Ternary (1.67 bpw) | 129,992,450 | 25.422 MiB | AdamW | 3.9067 | 56.7245 | 82.3249 | 0.0% |
| Hone-0 v2 600-Cell+8 (2.00 bpw) | 100,293,890 | **22.583 MiB** | AdamW | 3.8064 | 54.8681 | 80.1894 | 35.8% / 38.3% |
| **Hone-0 v2 600-Cell+8 + Muon (this release)** | **100,293,890** | **22.583 MiB** | **FP32-master Positive-Basin Muon + Exact Token-Weighted Microbatch Accumulation** | **3.5978** | **47.9927** | **69.7296** | **168.4% / 226.1%** |

Two comparisons separate the geometry from the optimizer:

1. **Architecture isolation under matched AdamW:** Replacing the ternary `1.67 bpw` core (`25.422 MiB`, exceeding a 24 MiB L3 budget) with the `2.00 bpw` 600-cell+8 $S^3$ core plus `int8` product-key memory shrinks active footprint to `22.583 MiB` while closing `35.8%` of the WikiText-103 perplexity gap (`56.7245 -> 54.8681`) and `38.3%` of the FineWeb-Edu gap (`82.3249 -> 80.1894`).
2. **Optimizer and accumulation isolation on identical `22.583 MiB` weights:** Training the FP32 shadow masters of the 2D core projections with spectral-norm-guarded positive-basin Newton-Schulz Muon ($\|X_0\|_2 \le 1.5 < \sqrt{3}$) and exact additive token-weighted microbatch gradient accumulation drops validation perplexity further from `54.8681 -> 47.9927` on WikiText-103 (`-6.8754` PPL) and `80.1894 -> 69.7296` on FineWeb-Edu (`-10.4598` PPL). At `10.53x` smaller core+memory footprint than the 133.1M dense `bfloat16` baseline (`22.583 MiB` vs `237.750 MiB`), this configuration outperforms the AdamW-trained dense baseline by `-3.5465` PPL on WikiText-103 and `-7.0243` PPL on FineWeb-Edu. Because the dense baseline used AdamW rather than Muon, the cross-optimizer margin reflects the joint architecture-plus-optimizer stack rather than geometry alone.

## Packed Checkpoint Reload Verification

The published `model.safetensors` (`63,736,856` bytes) stores exact packed `uint8` 600-cell+8 codes (`codes_u8` + FP32 `row_scale`) for every linear layer in the looped core and packed `int8` slots (`values_i8` + FP16 `values_scale`) for product-key memory, rather than dequantized dense matrices. Reloading the exported directory directly through `AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True)` verified:

- Missing / unexpected / mismatched keys: `0 / 0 / 0` (`113/113` tensors loaded cleanly)
- Reloaded WikiText-103 Val PPL (`293,632` evaluated tokens): `48.1224` (`|diff| = 0.1297` PPL vs in-training FP32/BF16 master eval)
- Reloaded FineWeb-Edu Val PPL (`522,240` evaluated tokens): `69.7154` (`|diff| = 0.0142` PPL vs in-training eval)

## Telemetry (Provisional Datacenter NVML)

`energy_power_status`: `UNCONTROLLED_DATACENTER_PROVISIONAL_TELEMETRY`

Measured during autoregressive decoding (`6 x 4` prompts, `1,536` generated tokens via greedy `model.generate(..., use_cache=False)`) on NVIDIA H200 SXM with 100 Hz NVML polling (`nvml_telemetry.json`):

| Metric | Measured Value |
|---|---:|
| Device | NVIDIA H200 |
| Sampling rate / count | `99.18 Hz` (`3,849` samples over `38.8066 s`) |
| Throughput (unoptimized eager Python loop, no KV cache) | `39.581 tok/s` |
| Average GPU power | `146.113 W` |
| Energy per token | `3.691488 J/tok` (`0.2709 tok/J`) |
| Total run energy | `1.575035 Wh` |
| Mean GPU temperature / throttle mask | `34.3 C` / `0x0` |

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Quickstart

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

repo_id = "ahrazzle/Hone-0-v2-600Cell-Muon-125M-mlabs"
tok = AutoTokenizer.from_pretrained(repo_id, trust_remote_code=True)
model = AutoModelForCausalLM.from_pretrained(
    repo_id, trust_remote_code=True, dtype=torch.bfloat16
).to("cuda").eval()

prompt = "During the nineteenth century, European railway networks expanded rapidly because"
ids = tok(prompt, return_tensors="pt")["input_ids"].to("cuda")
with torch.inference_mode():
    out = model.generate(ids, max_new_tokens=64, do_sample=True, temperature=0.8, top_p=0.9, use_cache=False)
print(tok.decode(out[0], skip_special_tokens=True))
```

## Architecture Summary

- `model_type`: `hone_v2` (`HoneV2ForCausalLM`, self-contained `configuration_hone_v2.py` + `modeling_hone_v2.py`)
- `vocab_size`: `8,192` (train-only BPE, tied `tok_emb` / `lm_head`)
- `d_model`: `1,024`, `n_heads`: `16`, `n_kv_heads`: `4`, `d_ff`: `2,496`
- Looped recursive core: `6` unique layers executed for `k_steps=2` passes (`12` effective layers) with learned per-step residual modulation
- Core linear encoding: `600-cell+8` $S^3$ vector codebook (`1 byte / 4 weights = 2.0000 bpw`, FP32 per-row scale)
- Key bias: zero-extra-bit mean-centered rotary-aligned `k_bias` per KV head
- Product-key memory: `180 x 180` subkeys (`32,400` slots), `val_dim=896`, `top_k=8`, `int8` packed values with FP16 per-slot scales
- Context length: `256` tokens (`max_position_embeddings=256`, `rope_theta=10000.0`)

## Scope and Limitations

This is a compact research architecture checkpoint trained for `49.15M` tokens on a 256-token window with an 8,192-vocabulary BPE tokenizer. It is intended for architectural ablation, low-bit spherical quantization research, and L3-cache-resident inference kernel development—not general chat or instruction following. Under deterministic greedy decoding (`do_sample=False`), short-context models trained at this token budget exhibit phrase repetition (verbatim samples are recorded in `BENCHMARK_RECEIPT.json`); use mild temperature/top-p sampling or repetition penalty for open-ended text inspection.

## Verification Artifacts

- `BENCHMARK_RECEIPT.json`: full 4-arm ablation metrics, reload verification, NVML telemetry, and verbatim greedy samples
- `nvml_telemetry.json`: standalone 100 Hz NVML measurement record
- `SHA256SUMS`: SHA-256 checksums for every file in the repository

## License

Apache License 2.0 (`LICENSE`). Original architecture and weights trained from scratch on public WikiText-103 and FineWeb-Edu text corpora.
