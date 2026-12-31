---
license: other
license_name: river-1-open-model-license
license_link: LICENSE
library_name: transformers
pipeline_tag: text-generation
---

# River-1 Base

**River-1 Base** is a 2.66T-parameter (`52.8B` active per token, `50.4×` sparsity), native 1M-context pretrained Mixture-of-Experts foundation model trained on 15.42T tokens.

> **Base model notice:** `River-1 Base` is a pretrained base checkpoint, not an instruction-tuned or chat model. Use raw document/code completion prompts (with explicit `[BOS]` token ID `128000` where expected by your evaluation protocol).

## Architecture Overview

| Property | Value |
| --- | --- |
| Total / Active Parameters | `2.66T` total (`52.8B` active non-embedding matmul parameters per token, `50.4×` sparsity) |
| Layers | 62 (`46` local SWA + `16` global projected-MLA: every 4th layer + layer 61) |
| Hidden Size | `8,192` |
| Residual Topology | 4-stream DS-mHC (`mhc_streams=4`, 20-iter Sinkhorn, simplex `pre`, softcap `3.0` on `post`) |
| Local Attention (46 layers) | GQA (`64` Q heads, `16` KV heads, `head_dim=128`), `sliding_window=2048`, partial adjacent-pair RoPE (`rotary_dim=64`, `theta=10000`) |
| Global Attention (16 layers) | Projected MLA (`latent=512`, `64` Q heads, `32` projected KV heads, `head_dim=128`), NoPE, clipped SSMax (`max(1, ((1 + (p+1)/2048)/3)^0.1)`) |
| Attention Details | QK RMSNorm (`eps=1e-6`), `qk_mult=1.3`, Exclusive Self-Attention (`eps=1e-6`), per-head `2 * sigmoid` gate |
| Short Convolutions | 4-tap document-causal depthwise convs on local `K` / global MLA latent, attention output, and MLP output |
| Normalization | Gated RMSNorm (`eps=1e-5`, rank `128`) at `embedding`, `attention`, `mlp`, and `readout` |
| Mixture of Experts | Latent MoE (`latent_dim=4096`), `1,536` routed experts (`top-16`, `intermediate=2048`) + `2` shared experts (`intermediate=4096`), quantile-balanced router bias, unbiased sigmoid combine (`sum=2.5`) |
| Conditional Memory (Engram) | Layers `1` and `30`: `max_ngram=4`, `8` heads, `dim=160` (`~733.3M` rows per layer, `engram.json` SplitMix64 hash, smooth gate) |
| Context Length | `1,048,576` tokens (native 1M) |
| Vocabulary | `128,256` (`BOS=128000`, `EOS=128001`, `tokenizer.json`) |

## Checkpoint Format & Numerical Contract

- **Weights on disk:** `254` safetensors shards (`4,957.64 GiB` / `5.32 TB`), stored in **BF16** (with DS-mHC controllers, router biases, and Layer-0 router in **FP32**).
- **Linear weight orientation:** Attention, MoE, shared-expert, Engram, gated-norm, and LM-head linear matrices are stored in **`[in, out]`** (and `[E, in, out]`) layout, matching `x @ w`; DS-mHC controller projections (`*.mhc.projection`) are stored in **`[out, in]`** layout.
- **Evaluation precision (`numerical_contract` in `config.json`):** Our evaluations load these exact BF16 safetensors and apply the selective low-precision forward contract on the fly:
  - **NVFP4** (E2M1, 16-element blocks, E4M3 block scales, FP32 global scale, Four-Over-Six per-row activation rounding, six-max weight rounding) on eligible dense projections (`fan_in % 512 == 0`, `fan_out % 512 == 0`, including attention `w_q`/`w_k`/`w_v`/`w_o`, MoE `w_latent_down`/`w_latent_up`, and shared experts) and routed expert `w_gate`/`w_up` across layers `0..50` (`num_hidden_layers - ceil(num_hidden_layers / 6)`).
  - **MXFP8** (E4M3, 32-element blocks, E8M0 scales) on routed expert `w_down` across all layers and on eligible dense projections (including shared experts) and routed expert `w_gate`/`w_up` across layers `51..61`.
  - **BF16-pair SwiGLU** with `tanh.approx.bf16x2` (`tanh_bf16.npz`, required unless `allow_approx_tanh=True` or `set_eval_numerics(False)`) inside FP8 routed experts.
  - **BF16** on global MLA (`w_c`, `w_k`, `w_v`), routers (layers `1..61`), attention gates, gated norms, Engram tables and projections (`engram.wkv` has `fan_in = 3840`, which is not a multiple of `512`), embeddings, and LM head (FP32 output logits).
  - **FP32** on DS-mHC controllers (`*.mhc.*`), Layer-0 router (`layers.0.mlp.router`), and router biases (`layers.*.mlp.router_bias`).

## Serving Notes

- **Engram table host offload:** The two Engram tables (`layers.1.engram.table` and `layers.30.engram.table`, `437.1 GiB` / `469.3 GB` combined, stored as single `~218.6 GiB` shards) are accessed via sparse row gathers (`24` rows/token/layer) and are designed to reside in host CPU DRAM while GPU HBM holds the remaining weights (`~1.71 TiB` / `~1.88 TB` packed in NVFP4/MXFP8 including block scales — `~1.69 TiB` / `~1.86 TB` routed experts + `~24.8 GB` non-expert weights — across EP16). Individual routed-expert projections (`~24.0 GiB` / `~25.8 GB` per shard) and Engram tables are single safetensors tensors; distributed serving should shard along expert/tensor dimensions rather than relying on single-node `device_map="auto"` alone.
- **Stateful decode:** Incremental decoding requires caching (1) per-layer KV tensors (bounded to `sliding_window` = `2048` on local layers, full context on global layers), (2) the last `3` tokens of input state for each 4-tap causal short convolution (`sconv_k`/`sconv_c`, `sconv_attn`, `sconv_mlp`), and (3) the last `3` token IDs for Engram `max_ngram=4` hashing. See `River1Cache` in `modeling_river1.py`.

## Reference Usage (`transformers`)

The Python modules in this repository (`configuration_river1.py`, `modeling_river1.py`, `numerics_river1.py`) are a self-contained PyTorch reference implementation matching the checkpoint layout and evaluation numerics (verified with `torch 2.13`, `transformers 5.11`, `safetensors 0.7`, `accelerate 1.13`, and `numpy`):

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

repo = "riverai-org/River-1-Base"  # or local directory containing weights + these files

tokenizer = AutoTokenizer.from_pretrained(repo, trust_remote_code=True)
model = AutoModelForCausalLM.from_pretrained(
    repo,
    trust_remote_code=True,
    dtype="auto",
    device_map="auto",
)

# River-1 Base uses explicit BOS (128000); tokenizer_config.json sets add_bos_token=false.
prompt = "def fibonacci(n: int) -> int:\n"
ids = [tokenizer.bos_token_id] + tokenizer.encode(prompt, add_special_tokens=False)
input_device = (
    model.token_embed.device if model.token_embed.device.type != "meta" else "cpu"
)
input_ids = torch.tensor([ids], device=input_device)

with torch.inference_mode():
    out = model.generate(input_ids, max_new_tokens=64, do_sample=False)
print(tokenizer.decode(out[0]))
```

> **Note:** `device_map="auto"` is intended for smaller test configs or multi-GPU hosts with sufficient aggregate HBM. For full 2.66T serving, place `layers.1.engram` and `layers.30.engram` on `"cpu"` in your `device_map` (see [Serving Notes](#serving-notes)); `from_pretrained()` keeps CPU-placed Engram tables pinned in host DRAM so they are not copied to GPU HBM during forward passes.

To disable selective NVFP4/MXFP8 GEMM quantization and run quantized projections in BF16 (while retaining FP32 DS-mHC controllers, Layer-0 router, router biases, and FP32 output logits):

```python
model.set_eval_numerics(False)
```

## License

Released under the **River-1 Open Model License Agreement** (see the `LICENSE` and `NOTICE` files in this repository).
