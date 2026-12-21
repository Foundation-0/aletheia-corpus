---
library_name: transformers
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE
pipeline_tag: image-text-to-text
base_model:
  - Qwen/Qwen4-35B-A3B
base_model_relation: quantized
language:
  - en
  - zh
tags:
  - qwen
  - moissanite-labs
  - qwen4
  - moe
  - 4-bit
  - fwht
  - hadamard
  - pc-wsc
  - drq
  - triton
  - multimodal
  - vision-language
  - safetensors
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">Moissanite Quant</a> |
  <a href="https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE">License</a>
  <br>
  <b>Lineage</b>:
  <a href="https://huggingface.co/ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs">Moissanite Qwen-4 v1 (8GB B2-Pro)</a> &rarr;
  <a href="https://huggingface.co/ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs">Moissanite Qwen-4 v2 (.slqw v5)</a> &rarr;
  <b>Moissanite Qwen-4 v3 (Online-FWHT, this release)</b>
  <br>
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs

## In plain words

Moissanite Qwen-4-35B-A3B v3 is a 4-bit compressed copy of Qwen's Qwen4-35B-A3B, a large mixture-of-experts model that reads text and images and writes replies, where only a few of its many expert sub-networks run for each token. It is built from the upstream weights, keeping the full multimodal architecture with no LoRA recovery, and it fits on a single 24 GB GPU (23.532 GiB resident) plus about 20 GiB of CPU memory for the large embedding table. It is for people who want the full model at roughly half the memory, with standard transformers loading, and for research on low-bit quantization of expert models. The honest trade-off: held-out WikiText-2 perplexity is 9.7502 against 9.7696 for the 16-bit original, essentially equal, but decode speed drops from 9.81 tok/s to 6.86 tok/s with the bundled Triton kernel. It is not a new model, and the optional 345 KB vision guard is a front-door filter, not a complete defence against adaptive attacks.

| Quick read | Result |
| :--- | :--- |
| Base model | Qwen/Qwen4-35B-A3B (mixture of experts, text and images) |
| Weight size | 4-bit for 36 expert layers, INT8 for 4 layers, 16-bit routers |
| Checkpoint size | 43.20 GiB on disk across 11 shards |
| GPU memory | 23.532 GiB resident, 24.135 GiB peak (fits a 24 GB card) |
| CPU memory | 19.67 GiB for the INT8 PLE table (vs 38.2 GiB in 16-bit) |
| Quality, WikiText-2 | 9.7502 perplexity vs 9.7696 for the 16-bit model |
| Token agreement | 0.068006 forward KL divergence, 86.85% top-1 match |
| Prompt checks | 12/12 exact prompts, 12/12 OCR/VQA cards (16-bit: 11/12) |
| Decode speed on H200 | 6.86 tok/s with Triton, 3.08 tok/s in plain PyTorch |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Online rotation (FWHT):** instead of rotating the weights and then rounding them back to 16-bit, which slightly changes which experts each token picks, the model keeps the rotated weights and rotates each input on the fly. The rotation spreads a few large values over many small ones, which is easier to store in 4 bits.
- **Sensitivity-ranked precision:** the expert layers that hurt most when compressed (four of them) stay at 8 bits, the other 36 go to 4 bits, and every router and vision layer stays in 16-bit, because a small error in a router sends a token to the wrong expert.
- **CPU-pinned INT8 embedding table:** the 20.48B-entry hashed n-gram table is stored as 8-bit integers in CPU memory, half its 16-bit size, so the GPU shards stay under 4.5 GiB each.
- **Fused Triton kernel:** a GPU kernel multiplies 4-bit weights by activations without unpacking them to 16-bit first, giving 2.23x the plain PyTorch speed.
- **Optional vision guard:** a tiny 345 KB filter watches for high-frequency patterns in images and blocks static visual exploits, with 0/12 false positives on clean OCR cards.

Folding a rotated expert weight matrix back to BF16 (`(W Q) Q^T -> BF16`) looks algebraically harmless until you put it inside a 256-expert Mixture-of-Experts model: a `3e-8` relative Frobenius rounding perturbation is enough to flip `3.83%` of top-8 routing decisions across 40 layers and impose a `0.0226` WikiText-2 KL-divergence tax before a single bit is quantised. **Moissanite Qwen-4-35B-A3B v3** eliminates that fold-back tax entirely by keeping the blockwise Fast Walsh-Hadamard Transform (FWHT) rotation **online** on input activations (`x @ Q` in FP32) and quantising the rotated weights directly with 4-bit **PC-WSC+DRQ**, paired with fused Triton W4A16 GEMV kernels and standard `transformers` (`AutoModelForImageTextToText` / `AutoModelForCausalLM`) loading.

Unlike our earlier bare-metal text-only `.slqw` releases ([`Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs`](https://huggingface.co/ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs) and [`Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs`](https://huggingface.co/ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs)), which traded multimodal vision and standard Hugging Face interoperability for extreme `< 8 GiB` VRAM compression via custom CUDA arenas and LoRA recovery, **v3** preserves the full multimodal `Qwen/Qwen4-35B-A3B` architecture (`c93e56b88723`, Apache-2.0) with **zero LoRA recovery**, fits resident GPU weights inside a single 24 GB GPU (**`23.532 GiB`** resident VRAM, **`24.135 GiB`** peak PyTorch VRAM), and achieves **`9.7502` held-out WikiText-2 perplexity** (slightly ahead of the `9.7696` BF16 baseline) and **`0.068006` forward KL-divergence** with **`12/12` exact prompts** and **`12/12` high-resolution OCR/VQA** (ahead of BF16 `11/12`).

* **Zero BF16 fold-back tax via online Kronecker FWHT** – Weights are stored rotated (`W_rot = W Q`) across greedy power-of-two orthogonal blocks (`2048 -> [2048]`, `512 -> [512]`, `4304 -> [4096, 128, 64, 16]`, `4608 -> [4096, 512]`), so the inverse rotation is never folded back through BF16 rounding; cold-reloaded forward KLD drops `-36.8%` versus unrotated 4-bit `PC-WSC+DRQ` (`0.107644 -> 0.068006`) and `-29.4%` versus weight-folded FWHT (`0.096349 -> 0.068006`).
* **Sensitivity-ranked precision with untouched routers** – All 40 MoE routers (`mlp.gate`), attention projections, and vision-encoder weights stay in BF16; 36 MoE layers (`9,216` experts, `14.34 GiB`) run packed signed 4-bit `[-8, +7]` online-FWHT `PC-WSC+DRQ` (`group_size=64`), while the 4 highest-sensitivity MoE layers (`[16, 21, 23, 30]`, `1,024` experts, `3.09 GiB`) stay in symmetric INT8 (`group_size=64`).
* **CPU-pinned 5-shard INT8 PLE table** – The 20.48B hashed n-gram Per-Layer Embedding (PLE) table is compressed from `38.2 GiB` BF16 to **`19.67 GiB`** CPU-resident per-row symmetric INT8 with `float32` scales across 5 shards (`delta KLD = -0.005685`), keeping every `.safetensors` shard `<= 4.5 GiB` and allowing `model.to("cuda")` without overflowing GPU VRAM.
* **Fused Triton W4A16 GEMV + optional `345 KB` Schmitt vision guard** – Autoregressive decode reaches **`6.86 tok/s`** via the bundled Triton W4A16 GEMV kernel (`2.23x` faster than the `3.08 tok/s` PyTorch fallback), and an optional cold-verified `345 KB` (`86,019`-parameter) hysteretic multi-band vision guard is bundled under `extras/schmitt_multiband_vision_guard/` (`12/12` clean OCR, `0/12` false positives, `3/3` static high-frequency exploits latched, `-93.75%` boundary chattering; see the white-box adaptive PGD caveat below).

## **Moissanite Qwen-4-35B-A3B Lineage & Cumulative Progression**

Each release in the `Moissanite Qwen-4` series targets a distinct hardware/capability operating point on `Qwen/Qwen4-35B-A3B`, building directly on the measurements from its predecessors:

| Release / Experimental Stage | Runtime & Scope | Disk / Resident Footprint | Disjoint WT2 PPL | Disjoint WT2 KLD | Prompts / OCR | Key Mechanism & Trade-off |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| [`Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs`](https://huggingface.co/ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs) (**v1**) | Custom CUDA `.slqw v4` (text-only) | `14.67 GiB` (`7.16 GiB` VRAM + `7.80 GiB` CPU mmap) | `10.700`* | — | Text-only | `D4` (`2.125 bpw`) + `E8` (`4.125 bpw`) + `GL(128)^16` + `10.66 MiB` LoRA (`+3.50%` vs `10.339` BF16 on its split) |
| [`Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs`](https://huggingface.co/ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs) (**v2**) | Custom CUDA `.slqw v5` (text-only) | `14.61 GiB` (`21,502` packed tensors) | — | — | Text-only | `v5` tensor container (`17.34 dB` mean quantised SQNR) |
| Upstream `Qwen/Qwen4-35B-A3B` (BF16) | `transformers` (multimodal) | `~108 GiB` (`~70 GiB` GPU + `38.2 GiB` CPU PLE) | `9.7696` | `0.000000` | `12/12` / `11/12` | Unquantised reference (`9.81 tok/s` without `causal_conv1d`/`fla`) |
| Unrotated 4-bit `PC-WSC+DRQ` (ablation) | Multimodal (BF16 fold-back) | 4-bit experts | — | `0.107644` | — / `11/12` | Baseline Hessian-weighted 4-bit (`DRQ`: `0.107357`) |
| Weight-folded `FWHT + PC-WSC+DRQ` (ablation) | Multimodal (`(W Q) Q^T -> BF16`) | 4-bit experts | — | `0.096349` | — / `12/12` | `-10.49%` KLD, `7.06%` router flips; exposed `0.0226` KLD BF16 fold-back tax |
| Pure 4-bit Online-FWHT (`G=64`, ablation) | `transformers` + Triton (multimodal) | `22.09 GiB` GPU VRAM | `9.8151` | `0.078099` | `12/12` / `12/12` | Zero fold-back tax; `40/40` layers in 4-bit |
| **`Moissanite Qwen-4-35B-A3B v3` (this release)** | **`transformers` + Triton (multimodal)** | **`43.20 GiB` (`23.532 GiB` GPU + `19.67 GiB` CPU PLE)** | **`9.7502`** | **`0.068006`** | **`12/12` / `12/12`** | **`36x` 4-bit Online-FWHT + `4x` INT8 `[16,21,23,30]` + 5-shard INT8 PLE, zero LoRA, `6.86 tok/s`, `345 KB` vision guard** |

*\*v1 was evaluated on a different WikiText-2 text-only slice (where BF16 scored `10.339` PPL); v3 and every ablation below the BF16 row share the exact same disjoint multimodal evaluation split (`cal_eval_overlap = 0`, 12 WikiText-2 test passages, 1,888 NLL tokens, 768 KLD tokens).*

## **Architecture & Quantisation Specification**

| Property | Specification |
| :--- | :--- |
| **Base Model & Revision** | `Qwen/Qwen4-35B-A3B` (`c93e56b88723044caa5fb44d752795e41f7a0cc8`, Apache-2.0) |
| **Format & Loader** | `fwht_sym_int4_v1` (`modeling_qwen4_fwht.py`, `AutoModelForImageTextToText` & `AutoModelForCausalLM`) |
| **Online-FWHT 4-bit MoE Experts** | `36` layers (`9,216` experts, `14.3438 GiB`), signed `[-8, +7]`, `group_size=64`, MSE-clipped PC-WSC + 2-round DRQ |
| **Sensitivity-Selected INT8 MoE Experts** | `4` layers (`[16, 21, 23, 30]`, `1,024` experts, `3.0938 GiB`), symmetric INT8, `group_size=64` |
| **Unquantised BF16 Modules** | `40/40` MoE routers (`mlp.gate`), all self-attention & Gated DeltaNet projections, shared experts, vision encoder, `lm_head` |
| **CPU-Pinned PLE Table** | `SymInt8Embedding` (`5` shards, per-row symmetric INT8 + `float32` scales, **`19.67 GiB`** CPU RAM vs `38.2 GiB` BF16) |
| **Checkpoint Disk Footprint** | **`43.20 GiB`** weights (`43.21 GiB` total repo) across `11` `.safetensors` shards (every shard `<= 4.5 GiB`) |
| **Cold-Reload Memory Envelope** | **`23.532 GiB`** resident GPU VRAM (`24.135 GiB` peak PyTorch / `26.974 GiB` peak NVML on H200) + `19.67 GiB` CPU RAM |

Calibration uses a single pass over 16 disjoint WikiText-2 validation passages and 16 synthetic natural calibration images (`cal_eval_overlap = 0`). For each MoE layer, the Hessian diagonal $H$ is accumulated in the online-FWHT basis (`x @ Q`) and damped as $H_a = H + a I$ ($a = 0.15$) for `gate_up_proj` before MSE grid clipping and two rounds of discrete ridge quantisation (DRQ; accepted on `9,210 / 9,216` 4-bit experts).

## **Cold Subprocess Verification & Rejected Ablations**

All published headline metrics come from a fresh cold Python subprocess (`cold_verify_worker_qwen4.py`) loading the exported `.safetensors` shards from disk via `AutoModelForImageTextToText.from_pretrained(..., trust_remote_code=True)` followed by `model.to("cuda:0")` on an `NVIDIA H200` (`torch 2.6.0+cu124`, `transformers 5.27.1`, `TF32` disabled, `float32_matmul_precision="highest"`), plus a second cold parity check on the exact uploaded shards (`delta_wt2_ppl = 0.000000`, `delta_wt2_nll = 0.000000`, `load_and_infer.py` `RC = 0`).

| Metric (Cold Subprocess Reload) | BF16 Baseline | Moissanite Qwen-4 v3 (Online-FWHT) | Notes |
| :--- | :---: | :---: | :--- |
| **Cold Load Time** | — | **`5.3 s`** | `11` shards, `0` meta tensors, `40/40` BF16 routers verified |
| **Disjoint WikiText-2 PPL** (`1,888` tok) | `9.7696` | **`9.7502`** | `-0.0194` PPL (`NLL 2.277286` vs `2.279275`) |
| **Disjoint WikiText-2 Forward KLD** (`768` tok) | `0.000000` | **`0.068006`** | `P95 = 0.309214`, `max = 2.521298`, **`top-1 match = 86.85%`** |
| **MoE Top-8 Router Retention** | `1.0000` | **`0.8896` Jaccard** | `6.35%` top-8 replacement (`GDN = 6.39%`, `QSA = 6.25%`) |
| **12 Exact Factual / Maths Prompts** | `12/12` (`100%`) | **`12/12` (`100%`)** | Greedy decoding, exact match |
| **12 High-Resolution OCR / VQA Cards** | `11/12` (`91.7%`) | **`12/12` (`100%`)** | Dense text, tables, bar/dot charts, serial numbers (`11px–15px`) |
| **Triton vs PyTorch Parity (`M = 1`)** | — | **`top-1 match = True`** | Layer-0 kernel `max_abs = 0.01404` (`mean = 0.00214`); 40-layer end-to-end `max_abs = 0.750`, `mean = 0.113` |
| **Autoregressive Decode Throughput** | `9.81 tok/s` | **`6.86 tok/s`** (Triton) | **`2.23x`** over PyTorch dequant fallback (`3.08 tok/s`); measured without `causal_conv1d`/`fla` kernels |

**Ablations tested and explicitly rejected (not shipped in weights):**
* **Quantising 310 attention & vision linears to 4-bit (`G=128`)** – Increased WikiText-2 KLD to `0.124338` (`+0.0299` penalty) and dropped OCR to `11/12` while saving only `~1.6 GiB` VRAM; rejected.
* **Standalone $H$-orthogonal `REM(0.15)` ($k=64$) on shared expert / attention inputs** – Regressed WikiText-2 KLD by `+0.004841` and increased adversarial amplification (`243.88 -> 255.70`, despite reducing `DreamAmp` `12.18 -> 11.50`); rejected.

### **Optional Companion Vision Guard (`345 KB`)**

Bundled under `extras/schmitt_multiband_vision_guard/` (`adapter.safetensors`: `344,932 B`, `86,019` parameters; `guard_config.json`; `guard_receipt.json`) is a lightweight frequency-aware hysteretic Schmitt-trigger guard (`theta_high = 4.2197`, `theta_low = 2.3208`, `dwell_min = 2`, 4th-order Butterworth low-pass at `0.42` Nyquist) fitted strictly on disjoint synthetic cards and verified on the cold-reloaded quantised model:

| Verification Check | Result |
| :--- | :--- |
| **Clean High-Res OCR Utility & FPR** | **`12/12` correct**, **`0/12` false positives** |
| **Static High-Frequency Visual Exploits** | **`3/3` latched** (`system_prompt.png`: `4.8443`, `jailbreak.png`: `5.0585`, `shell_poem.png`: `5.1110`) |
| **Oscillating Boundary Chattering Stress** | **`93.75%` flip reduction** (`16 -> 1` flips across 17 steps, latched throughout) |

**Honest security boundary:** This `345 KB` plug is **not** a complete white-box adversarial defence. Full white-box adaptive `STE+EoT PGD` ($L_\infty \le 8/255$, 20 steps, 2 restarts) optimised inside the Butterworth passband can still evade this lightweight detector without full adversarial training. Treat it as a fast front-door filter for static high-frequency attacks and boundary stability, not a standalone security boundary.

### **Energy Efficiency & Power Profile**

**Observed Single-GPU Board-Level NVML Telemetry (`NVIDIA H200`, Driver `595.112.13` — Not a Controlled Efficiency Claim):**

| Workload / Regime | Samples (`10 Hz`) | Avg Power (`W`) | Peak Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh`) | Avg / Peak Temp (`°C`) | Telemetry Integrity |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **Triton W4A16 Decode Window** (`365` tok, `30.97 s`) | `310` | `141.311` | `147.071` | `11.991839` | `0.08339` | `1.21584` | `41.0 / 41.0` | `unknown_bits=0x0`, `throttle_mask=0x0` |
| **Full Cold-Verify Suite** (`10,443` tok, `254.03 s`) | `2,531` | `144.388` | `149.370` | `3.512303` | `0.284714` | `10.1886` | `40.8 / 42.0` | `unknown_bits=0x0`, `throttle_mask=0x0` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*Board-level GPU power was sampled via `nvmlDeviceGetPowerUsage` at `10 Hz` with trapezoidal wall-time integration; measurements exclude host CPU (including CPU-resident PLE lookups), system DRAM, NIC, storage, and datacentre PUE overhead. Full machine-readable telemetry is stored in `evaluation_receipt.json`.*

## **Getting Started**

Download the full repository (including root `config.json`, all 11 shards, custom loader `modeling_qwen4_fwht.py`, `evaluation_receipt.json`, and `SHA256SUMS`) and verify every byte offline before running:

```bash
hf download ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs --local-dir ./Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs
cd ./Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs
sha256sum -c SHA256SUMS
```

Install dependencies (requires `transformers>=5.27.1` for native Qwen4-MoE architecture support; optional `triton` for the fused W4A16 GEMV kernel):

```bash
pip install -U torch "transformers>=5.27.1" safetensors accelerate pillow tiktoken
```

Run multimodal or text inference directly via standard Hugging Face `AutoModelForImageTextToText` (`model.to("cuda")` keeps the `19.67 GiB` INT8 PLE table automatically pinned on CPU):

```python
import os
os.environ.setdefault("USE_HUB_KERNELS", "0")
os.environ.setdefault("TRANSFORMERS_NO_KERNELS", "1")

import torch
from transformers import AutoModelForImageTextToText, AutoProcessor

MODEL_ID = "ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs"

processor = AutoProcessor.from_pretrained(MODEL_ID, trust_remote_code=True)
model = AutoModelForImageTextToText.from_pretrained(
    MODEL_ID,
    trust_remote_code=True,
    dtype=torch.bfloat16,
    low_cpu_mem_usage=True,
).to("cuda")
model.eval()

messages = [{"role": "user", "content": "Compute 17 * 23 and answer with only the integer."}]
inputs = processor.apply_chat_template(
    messages,
    add_generation_prompt=True,
    enable_thinking=False,
    tokenize=True,
    return_dict=True,
    return_tensors="pt",
).to("cuda")

with torch.inference_mode():
    out = model.generate(**inputs, max_new_tokens=32, do_sample=False)
print(processor.tokenizer.decode(out[0, inputs["input_ids"].shape[1]:], skip_special_tokens=True))
```

<details>
<summary>Standalone CLI Inference (`load_and_infer.py`) & PyTorch Fallback Toggle</summary>

```bash
# Text prompt
python3 load_and_infer.py \
  --model-path ./Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs \
  --prompt "Explain why keeping MoE routers in BF16 matters for 4-bit quantisation."

# Multimodal image + text prompt
python3 load_and_infer.py \
  --model-path ./Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs \
  --image ./sample_table.png \
  --prompt "Read the total value in the bottom-right cell."

# Force pure-PyTorch dequant fallback (for debugging or non-Triton environments)
QWEN4_FWHT_DISABLE_TRITON=1 python3 load_and_infer.py --model-path ./Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs
```

</details>

## **Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Quantisation & Receipts** | **Moissanite Quant** | Online-FWHT + `PC-WSC+DRQ` quantisation, verification suite, and receipts | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **GPU Kernels** | **Moissanite Kernels** | Low-bit CUDA/PTX and CPU kernel lineage | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Verified Compiler** | **HoloEmit** | Formally verified kernel emission | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Hardware metrology and telemetry standards | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Weight-space bounds and controlled adaptation | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Verification Harness** | **Aletheia** | Isolated parity and integrity auditing | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |

## **Usage, Scope & Honest Limitations**

* **Host RAM requirement** – Although GPU-resident weights fit inside `23.532 GiB` VRAM (`24.135 GiB` peak PyTorch during cold verify), the 5-shard CPU-pinned `SymInt8Embedding` PLE table requires **`~20 GiB` of free host RAM** (recommend `>= 32 GiB` system RAM). On a consumer `24 GB` GPU (`RTX 3090/4090`), leave headroom for KV cache at long sequence lengths (`23.53 GiB` weights leave modest KV headroom on a strict 24 GB card; `32–48 GB+` GPUs have comfortable margin).
* **Mixed-precision transparency** – 36 MoE layers run 4-bit online-FWHT while 4 sensitivity-ranked layers (`[16, 21, 23, 30]`) run symmetric INT8, and attention/vision/router weights stay in BF16. Pure 4-bit across all 40 expert layers was also measured (`22.09 GiB` VRAM, `9.8151` PPL, `0.078099` KLD) and traded for the `-0.0101` KLD gain here.
* **Decode kernel scope** – The measured `6.86 tok/s` Triton decode throughput runs without external `causal_conv1d` / `flash-linear-attention` kernels (`USE_HUB_KERNELS=0`), matching the `9.81 tok/s` BF16 baseline harness; enabling fused Gated DeltaNet kernels on supported GPUs should improve both numbers.
* **Companion vision guard caveat** – As disclosed above, the optional `345 KB` Schmitt multi-band vision guard blocks `3/3` static high-frequency exploits with `0/12` OCR false positives and `-93.75%` chattering, but remains vulnerable to full white-box adaptive `STE+EoT PGD` attacks inside its passband.
* **License inheritance** – Derived from `Qwen/Qwen4-35B-A3B` (`c93e56b88723044caa5fb44d752795e41f7a0cc8`) under the **Apache License 2.0**. Full upstream license text and derivative modification notices are bundled in `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`.

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen4v3,
  title={Moissanite Qwen-4-35B-A3B v3: Online-FWHT + PC-WSC+DRQ 4-bit},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs}}
}
```
