---
library_name: transformers
license: apache-2.0
license_link: https://www.apache.org/licenses/LICENSE-2.0
pipeline_tag: text-generation
base_model:
  - Nanbeige/Nanbeige4.3-3B
language:
  - en
tags:
  - nanbeige
  - looped-transformer
  - dual-loop
  - pc-wsc
  - drq
  - 4-bit
  - quantization
  - post-training-quantization
  - triton
  - safetensors
  - research-iteration
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/pc-wsc">PC-WSC</a> |
  <a href="https://github.com/Foundation-0/aletheia">Aletheia</a> |
  <a href="https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs

> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.

## In plain words

Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs is a 4-bit compressed copy of Nanbeige's 4.3-3B model, a "looped" transformer that runs the same 22 layers twice, so one forward pass behaves like 44 layers. It is built from the upstream weights, with all 154 decoder linear matrices packed to 4.125 bits per weight, while embeddings, the output head and norms stay in 16-bit. It is for people who want to run the model on a small GPU (about 3.44 GiB resident memory) and for research on post-training quantization of looped models, not as a new model or a full reasoning benchmark. It loads through standard transformers with trust_remote_code=True, and a bundled Triton kernel speeds up single-batch decoding on CUDA. The honest trade-off: WikiText-2 perplexity is 31.8153 against 31.7334 for the 16-bit original (+0.258%), a small loss, and the 16-prompt exact check scores 9/16 for both. The checkpoint is 3.6655 GB, 2.275x smaller than the 8.34 GB original, built in 6.3 minutes on one L4 with no training.

| Quick read | Result |
| :--- | :--- |
| Base model | Nanbeige/Nanbeige4.3-3B (22 layers run twice, 166,144-token vocabulary) |
| Unique parameters | 4.17B (3.15B in the 154 quantized decoder matrices) |
| Weight size | 4.125 bits per weight, symmetric int4 in groups of 128 |
| Checkpoint size | 3.6655 GB (3.4138 GiB), 2.275x smaller than 8.34 GB |
| GPU memory | 3.442 GiB resident, 3.686 GiB peak (vs 7.832 GiB for 16-bit) |
| Quality, WikiText-2 | 31.8153 perplexity vs 31.7334 for the 16-bit model |
| Token agreement | 0.1931 KL divergence, 81.81% top-1 match |
| Prompt suite | 9/16 exact, same as the 16-bit model |
| Decode speed on L4 | 13.64 tok/s with the Triton kernel, 1.17 tok/s in plain PyTorch |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Joint dual-loop Hessians:** because the same weights see two different input distributions, one per loop, the method measures both and averages them before choosing how to round. Calibrating on the first loop alone would leave the second pass with the wrong picture.
- **Wishart ridge damping:** a small amount is added to the measured matrix so the error-feedback step never divides by near zero, the same idea as steadying a shaky measurement with a little smoothing.
- **DRQ refinement:** after rounding, the method tries flipping individual values and pairs of values that sum to zero, keeping a flip only when it lowers a mix of average error and worst-case error, with a guard that calibration error does not grow.
- **Packed int4 format with fused Triton kernel:** weights are stored as 4-bit nibbles offset by 8 plus 16-bit group scales, and a GPU kernel multiplies them directly without unpacking to 16-bit first, which is 11.66x faster than eager dequantization in decode.

Standard post-training quantisation assumes every weight matrix sees a single stationary input covariance, which breaks directly on a weight-tied recurrent transformer. [`Nanbeige/Nanbeige4.3-3B`](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) executes `22` physical decoder layers twice per forward pass (`num_loops = 2`, `44` effective layers) with shared parameters; across all `88` unique layer/projection sites, the Loop-2 calibration covariance shifts away from Loop-1 by `2.27x` in Frobenius distance and `7.44x` in generalised condition ratio relative to a matched split-half null (`87/88` sites above null, with QKV projections reaching `3.72x` Frobenius and `15.42x` generalised condition). Because Loop 1 acts as an intermediate latent pass (logit-lens perplexity `5,013.95` on Loop 1 versus `31.73` at Loop 2, matching the Direct Mixture Optimization (`DMO`, `arXiv:2612.14712`) finite-mixture Jensen-gap identity $L_{\mathrm{Exp\text{-}CE}}(\pi) = L_{\mathrm{DMO}}(\pi) + \mathrm{KL}(\pi \| r)$ to `7.11e-15` residual), calibrating Hessians on Loop 1 alone leaves the second pass exposed to out-of-regime curvature, while weight reuse compounds worst-case spectral amplification across iterations.

**Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs** resolves both failure modes in pure post-training quantisation—zero quantisation-aware training, zero distillation, and zero 8-bit fallback layers—by pairing **Joint Dual-Loop Wishart-Damped PC-WSC** ($H_{\mathrm{joint}} = \tfrac{1}{2}(H^{(1)} + H^{(2)}) + 0.15\,\bar{h}\,I$) with **Distributionally Robust Refinement (`DRQ`, `arXiv:2610.11226`)** across all `154` decoder linear matrices (`3,148,873,728` unique weights packed as symmetric `int4`, `g = 128`, `4.125 bpw`). The resulting `model.safetensors` occupies **`3.6655 GB` (`3.4138 GiB`, `3,665,532,632` bytes)**—`2.275x` smaller than upstream BF16 (`8.34 GB`) and `0.32 GiB` smaller than upstream's QAD + RL-QAT mixed-precision `Nanbeige4.3-3B-INT4` (`3.73 GiB`)—and loads natively through standard `transformers` (`AutoModelForCausalLM.from_pretrained(..., trust_remote_code=True)`).

Reloaded cold from disk in a fresh subprocess on NVIDIA L4 after discarding the BF16 checkpoint, this release reaches **`31.8153` WikiText-2 validation perplexity** (`+0.0819` / `+0.258%` over BF16's `31.7334`, versus `35.2420` for 4-bit RTN and `33.0871` for Pass-1-only PC-WSC), **`0.1931` KL divergence** (`81.81%` top-1 token match to BF16), and **`9/16` (`56.25%`)** on the exact-check prompt suite—matching BF16 per category on both the bundled Triton W4A16 GEMV kernel (`13.64 tok/s`, `3.442 GiB` resident VRAM) and the pure PyTorch fallback.

* **Joint Dual-Loop Wishart-Damped Hessians ($H_{\mathrm{joint}}$)** – Calibration second moments are accumulated separately on Loop 1 ($H^{(1)}$) and Loop 2 ($H^{(2)}$) across `32 x 512 = 16,384` disjoint `wikitext-2-raw-v1` training tokens, averaged equally as $H_{\mathrm{joint}} = \tfrac{1}{2}(H^{(1)} + H^{(2)})$, and ridge-damped via $H_a = H_{\mathrm{joint}} + 0.15\,\bar{h}\,I$ ($\bar{h} = \operatorname{tr}(H_{\mathrm{joint}})/d_{\mathrm{in}}$) prior to blocked Schur-complement Cholesky error feedback (`block_size = 128`). Equal dual-loop weighting alone cuts WikiText-2 KL divergence against BF16 from `0.2800` (Pass-1-only) to `0.1973`.
* **Distributionally Robust Spectral Refinement (`DRQ`, `arXiv:2610.11226`)** – Following dual-loop PC-WSC, three rounds of coordinate and zero-sum integer-pair flips per row optimise $(1 - \alpha)\,\operatorname{tr}(\Delta W H_a \Delta W^\top) + \alpha\,\lambda_{\max}(\Delta W^\top \Delta W)$ ($\alpha = 0.30$, $\beta = 0.10$, calibration MSE guard $\le +3\%$). All `154/154` matrices improve strictly (`-14.93%` mean top-eigenvalue $\lambda_{\max}$ and `-2.74%` mean calibration MSE across `2,219,504` row updates and `2,218,177` pair updates), tightening held-out WikiText-2 perplexity from `32.2572` to `31.8153` and recovering BF16's `9/16` prompt score.
* **Genuine Packed `dualloop-sym-int4-v1` Format & Fused Triton W4A16 Decode** – Every quantised linear layer stores `uint8` packed offset-binary nibbles (`u = q + 8`, $q \in [-7, +7]$, shape `[out_features, in_features // 2]`) alongside `float16` per-group scales (`shape [out_features, in_features // 128]`), with `max_pack_dequant_abs_err = 0.001953` (1 BF16 ULP) and dtype protection inside `SymInt4Linear._apply` so `.to(torch.bfloat16)` never unpacks or casts quantised weights. On CUDA decode (`M <= 4`), a bundled Triton W4A16 GEMV kernel sustains `13.64 tok/s` on NVIDIA L4 (`11.66x` over eager PyTorch dequantisation at `1.17 tok/s`, and `83.0%` of dense cuBLAS BF16 at `16.44 tok/s`).

## **Models Overview**

`Nanbeige/Nanbeige4.3-3B` comprises `4.17B` unique parameters: `3.15B` (`3,148,873,728`) parameters in `154` decoder linear projections (`22` physical layers x `7` matrices: `q_proj`, `k_proj`, `v_proj`, `o_proj`, `gate_proj`, `up_proj`, `down_proj`, looped twice for `44` effective layers) plus `1.02B` untied parameters in `embed_tokens` (`166,144 x 3,072`), `lm_head` (`166,144 x 3,072`), and `45` RMSNorm vectors. Quantising all `154` decoder linears to `4.125 bpw` compresses the decoder weights `3.88x` (`6.30 GB` BF16 -> `1.6236 GB` packed: `1,574,436,864 B` nibbles + `49,201,152 B` `float16` scales), while retaining `embed_tokens`, `lm_head`, and norms in BF16 (`2.0419 GB`) yields a `3.6655 GB` (`3.4138 GiB`) single-file checkpoint.

| Property | Specification |
| :--- | :--- |
| **Base Model / Architecture** | [`Nanbeige/Nanbeige4.3-3B`](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) (`22` physical layers, `num_loops = 2`, `44` effective layers, `hidden_size = 3072`, `intermediate_size = 10752`, GQA `48Q / 8KV`, `vocab_size = 166144`) |
| **Format / Recipe** | `dualloop-sym-int4-v1` — Joint Dual-Loop PC-WSC ($a_{\mathrm{rel}} = 0.15$) + DRQ ($\alpha = 0.30, \beta = 0.10$, `3` rounds, `g = 128`, symmetric `int4` $q \in [-7, +7]$) |
| **Quantised Linear Layers** | `154 / 154` decoder projections (`3,148,873,728` weights, `4.125 bpw` effective; `0` 8-bit fallback layers) |
| **Unquantised Modules** | `embed_tokens`, `lm_head`, `norm`, `input_layernorm`, `post_attention_layernorm` (BF16, `2.0419 GB`) |
| **Checkpoint Footprint** | `3,665,532,632` B (`3.6655 GB` decimal / `3.4138 GiB`, `2.275x` smaller than `8.34 GB` BF16; `7.0325 bpw` over all unique params) |
| **Resident CUDA VRAM (L4)** | `3.442 GiB` (`3.686 GiB` peak during decode) vs `7.832 GiB` BF16 (`2.275x` VRAM reduction) |
| **Verified `model.safetensors` SHA-256** | `1e374e3d1b4cdb92e6fd26dfab5f95429472880426b9624a3c133fdfb809003e` |

## **Benchmark Results & Ablation Progression**

Calibration used `32 x 512 = 16,384` tokens from `Salesforce/wikitext` (`wikitext-2-raw-v1/train-00000-of-00001.parquet`, seed `42`, SHA-256 `c7e619174d02...`). All perplexity, KL divergence, and top-1 match measurements were evaluated on the strictly disjoint `wikitext-2-raw-v1/validation-00000-of-00001.parquet` split (`32 x 512` chunks, `16,352` predicted tokens, SHA-256 `d05ef39ba38c...`). The `16`-prompt exact-check suite runs greedy decoding (`enable_thinking=False`) across `4` arithmetic/algebra, `4` factual/science, `4` logic/number, and `4` code/algorithm prompts. The final row is measured after **cold reload from the packed `model.safetensors` file in a fresh subprocess** on NVIDIA L4 (`PyTorch 2.6.0+cu124`, `transformers 4.51.1`).

| Configuration / Arm (`g = 128`, 4-bit) | Held-Out WT2 PPL ($\downarrow$) | WT2 KLD vs BF16 ($\downarrow$) | Top-1 Match ($\uparrow$) | 16-Prompt Exact ($\uparrow$) | Footprint / Notes |
| :--- | :---: | :---: | :---: | :---: | :--- |
| Upstream `Nanbeige4.3-3B` (BF16) | `31.7334` | `0.0000` | `100.00%` | `9/16` (`56.25%`) | `8.34 GB` disk, `7.832 GiB` VRAM, `16.44 tok/s` L4 |
| RTN 4-bit (baseline PTQ) | `35.2420` | `0.4745` | `70.54%` | `5/16` (`31.25%`) | Simulated 4-bit symmetric `g = 128` |
| Pass-1-Only PC-WSC 4-bit ($H^{(1)}$ only) | `33.0871` | `0.2800` | `77.35%` | `8/16` (`50.00%`) | Misses `2.27x` Loop-2 covariance shift |
| Joint Dual-Loop PC-WSC 4-bit ($H_{\mathrm{joint}}$) | `32.2572` | `0.1973` | `81.62%` | `8/16` (`50.00%`) | Equal `0.5*(H^(1) + H^(2))` ridge Hessian |
| **Joint Dual-Loop PC-WSC + DRQ 4-bit (This Release, Cold-Reloaded Packed)** | **`31.8153`** | **`0.1931`** | **`81.81%`** | **`9/16` (`56.25%`)** | **`3.6655 GB` (`3.4138 GiB`), `3.442 GiB` VRAM, `13.64 tok/s` Triton L4** |

*(Reference context: upstream `Nanbeige/Nanbeige4.3-3B-INT4` uses QAD + RL-QAT with mixed INT4/INT8 fallback layers and occupies `3.73 GiB` / `4.00 GB`. This checkpoint is pure PTQ—built in `6.3 min` on a single L4 GPU with no training or 8-bit fallback layers—and occupies `3.4138 GiB` / `3.6655 GB`. Note also that cold-reloaded packed PPL `31.8153` is `0.0069` tighter than the in-process BF16-scale simulation `31.8222` because `float16` group scales carry `10` mantissa bits against BF16's `7`.)*

### **Cold-Reloaded Runtime & Kernel Parity (NVIDIA L4, `bs = 1`, `3 x 128 = 384` Generated Tokens)**

| Backend | Load Time | Resident / Peak VRAM (`torch`) | Decode Throughput | 16-Prompt Exact | Layer-0 `M = 1` Max Rel Diff vs PyTorch |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Packed 4-bit — Triton W4A16 GEMV (default)** | `4.14 s` | `3.442 / 3.686 GiB` | **`13.64 tok/s`** | `9/16` (`56.25%`) | `0.00365` (`q_proj`), `0.00319` (`gate_proj`) |
| Packed 4-bit — PyTorch Eager Fallback (`NANBEIGE_INT4_DISABLE_TRITON=1`) | `4.14 s` | `3.442 / 3.705 GiB` | `1.17 tok/s` | `9/16` (`56.25%`) | `0.0` (reference) |
| Upstream BF16 — Dense cuBLAS | — | `7.832 / 7.884 GiB` | `16.44 tok/s` | `9/16` (`56.25%`) | — |

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Cloud GPU Telemetry (Not a Controlled Efficiency Claim)** — direct `10 Hz` NVML sampling (`nvmlDeviceGetPowerUsage`, trapezoidal integration over wall time) recorded on an NVIDIA L4 (`driver 620.73.04`, `72 W` TDP, `unknown_bits = 0x0`) in [`evaluation_receipt.json`](evaluation_receipt.json):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Peak Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Avg / Peak Temp (`°C`) | Throttle Mask |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| NVIDIA L4 (`22.5 GiB`) | **Packed 4-bit Triton Decode (`384` tok, `28.12 s`)** | `62.02` | `71.36` | `4.541` | `0.2202` | `0.4844` | `71.2 / 72.0` | `0x4` |
| NVIDIA L4 (`22.5 GiB`) | Upstream BF16 Dense Decode (`384` tok, `23.33 s`) | `71.76` | `72.56` | `4.361` | `0.2293` | `0.4651` | `48.0 / 51.0` | `0x4` |
| NVIDIA L4 (`22.5 GiB`) | Packed 4-bit PyTorch Fallback (`384` tok, `326.85 s`) | `72.04` | `72.46` | `61.313` | `0.0163` | `6.5401` | `77.2 / 82.0` | `0x4` |
| NVIDIA L4 (`22.5 GiB`) | Full Quantisation + DRQ Build (`196,608` tok, `462.42 s`) | `50.74` | `77.03` | `0.119` | `8.3791` | `6.5178` | `56.8 / 67.0` | `0x5` |
| NVIDIA L4 (`22.5 GiB`) | Full Cold-Verify Suite (`17,396` tok, `513.91 s`) | `70.71` | `74.32` | `2.089` | `0.4787` | `10.0944` | `74.1 / 82.0` | `0x4` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Scope: board-level GPU power via NVML `nvmlDeviceGetPowerUsage` at `10 Hz`; excludes host CPU, system DRAM, NIC, storage, and datacenter PUE overhead. `throttle_mask = 0x4` reflects the NVIDIA L4's nominal `72 W` software power cap; `unknown_bits = 0x0` across all runs. Full machine-readable fields—`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `gpu_temp_c_avg`, `gpu_temp_c_peak`, `throttle_mask`, `unknown_bits`—are sealed in `evaluation_receipt.json`.)*

## **Getting Started**

Download the full repository (including `config.json`, `model.safetensors`, custom runtime modules, tokenizer files, `evaluation_receipt.json`, and `SHA256SUMS`) and verify every file checksum offline before loading:

```bash
hf download ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs --local-dir ./Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs
cd ./Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs
sha256sum -c SHA256SUMS
```

Load and run directly with standard `transformers` (`pip install -U torch transformers safetensors accelerate sentencepiece protobuf`; add `triton` on Linux CUDA GPUs for the `13.6 tok/s` W4A16 decode kernel):

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL_ID = "ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs"
device = "cuda" if torch.cuda.is_available() else "cpu"

tokenizer = AutoTokenizer.from_pretrained(MODEL_ID, trust_remote_code=True)
model = AutoModelForCausalLM.from_pretrained(
    MODEL_ID,
    torch_dtype=torch.bfloat16,
    attn_implementation="sdpa",
    trust_remote_code=True,
).to(device)
model.eval()

messages = [{"role": "user", "content": "What is 2^12 - 1000? Reply with only the integer."}]
prompt = tokenizer.apply_chat_template(
    messages, tokenize=False, add_generation_prompt=True, enable_thinking=False
)
inputs = tokenizer(prompt, return_tensors="pt", add_special_tokens=False).to(device)

with torch.inference_mode():
    output = model.generate(**inputs, max_new_tokens=64, do_sample=False)
print(tokenizer.decode(output[0, inputs["input_ids"].shape[1]:], skip_special_tokens=True))
```

<details>
<summary>Standalone End-to-End CLI Smoke Script (`load_and_infer.py`)</summary>

The repository includes a verified standalone loader that prints resident VRAM, inspects the packed `uint8`/`float16` tensors of layer 0, and runs generation directly from the packed checkpoint:

```bash
python3 -B load_and_infer.py \
  --model ./Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs \
  --prompt "What is 2^12 - 1000? Reply with only the integer." \
  --max-new-tokens 64
```

To force the pure PyTorch dequantisation path (for CPU runs or numerical parity checks), pass `--disable-triton` or set `NANBEIGE_INT4_DISABLE_TRITON=1`.

</details>

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Weight-Space Compiler** | **PC-WSC** | Wishart ridge damping ($H_a = H + a I$) and blocked Schur-complement Cholesky error feedback | [`Moissanite-Labs/pc-wsc`](https://github.com/Moissanite-Labs/pc-wsc) |
| **Quantisation Format & Kernels** | **Moissanite Quant** | Packed integer quantisation tooling and cross-stack verification conventions | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Verification & Audit Harness** | **Aletheia** | Disjoint split checking, checksum sealing, and public-release hygiene audits | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |

## **Usage, Scope & Honest Limitations**

* **Intended Usage** – Low-VRAM (`~3.44 GiB` resident) research inference and evaluation of dual-loop post-training quantisation on `Nanbeige4.3-3B`, running natively inside `transformers` without external quantisation runtimes.
* **Calibration & Evaluation Scope** – Dual-loop Hessians were calibrated on `16,384` tokens of `wikitext-2-raw-v1` train. The `16`-prompt exact-check suite (`enable_thinking=False`) is a fast regression guard verifying parity with BF16 (`9/16` vs `9/16`), not a full reasoning benchmark; broad downstream scores (MMLU-Pro, GPQA, AIME, long-context `enable_thinking=True` traces) have not yet been evaluated on this checkpoint.
* **Kernel & Footprint Tradeoffs** – The bundled Triton W4A16 GEMV accelerates single-batch decode (`M <= 4`) by `11.66x` over eager PyTorch dequantisation (`13.64` vs `1.17 tok/s` on L4), while prefill (`M > 4`) and CPU execution use on-the-fly BF16 dequantisation. Because `Nanbeige4.3-3B` keeps untied `166,144`-token `embed_tokens` and `lm_head` matrices in BF16 (`2.04 GB`, `55.7%` of `model.safetensors`), total checkpoint compression is `2.275x` even though all `154` decoder projections are compressed `3.88x` (`4.125 bpw`).
* **`trust_remote_code=True` Requirement** – Upstream `Nanbeige/Nanbeige4.3-3B` already uses custom modeling files for its looped decoder; this release extends `configuration_nanbeige.py` and `modeling_nanbeige.py` with `SymInt4Linear`, the optional Triton W4A16 decode kernel, and a minimal `AttentionMaskConverter` fallback shim verified on both `transformers 4.51.1` and `5.24.0`.
* **License Inheritance** – Inherited under the Apache License 2.0 from `Nanbeige/Nanbeige4.3-3B`; see bundled `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`.

## **Citation**

```bibtex
@misc{moissanitelabs2026nanbeige43dualloopint4,
  title={Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs}}
}

@misc{nanbeige2026nanbeige43,
  title={Nanbeige4.3-3B},
  author={Nanbeige Team},
  year={2026},
  howpublished={\url{https://huggingface.co/Nanbeige/Nanbeige4.3-3B}}
}

@article{zhao2026drq,
  title={When Lower Reconstruction Loss Hurts: Distributionally Robust Refinement for Low-Bit LLM Quantization},
  author={Yanlong Zhao and Xiaoyuan Cheng and Huihang Liu and others},
  year={2026},
  eprint={2610.11226},
  archivePrefix={arXiv}
}

@article{wei2026dmo,
  title={Direct Mixture Optimization: Your Looped Language Model is Secretly a Finite Mixture Model},
  author={Ziqi Wei and Kexin Huang and Leheng Sheng and Junkang Wu and Jiancan Wu and Xiang Wang},
  year={2026},
  eprint={2612.14712},
  archivePrefix={arXiv}
}
```
