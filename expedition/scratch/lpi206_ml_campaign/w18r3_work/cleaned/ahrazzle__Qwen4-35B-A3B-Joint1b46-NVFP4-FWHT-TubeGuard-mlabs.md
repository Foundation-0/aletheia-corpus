---
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE
base_model:
  - Qwen/Qwen4-35B-A3B
base_model_relation: quantized
language:
  - en
pipeline_tag: image-text-to-text
library_name: transformers
tags:
  - qwen4
  - moe
  - nvfp4
  - fwht
  - quantisation
  - tubeguard
  - moissanite-labs
---

# Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs

## In plain words

Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs is a 5.5625-bit compressed copy of Qwen's Qwen4-35B-A3B, a large mixture-of-experts model that reads text and images and writes replies, where only a few expert sub-networks run per token. It is built from the upstream weights, packing the routed expert layers into a 4-bit format with 6-value blocks (NVFP4) while routers, attention, vision encoder, embeddings and the output head stay in 16-bit. It is for running the model on a workstation GPU with at least 32 GiB of VRAM and 48 GB of host memory, and for research on low-bit expert quantization, not as a new model. It loads through a bundled zero-dependency PyTorch loader or standard transformers with trust_remote_code=True, and the fused Blackwell CUDA kernel is published separately. The honest trade-off: WikiText-2 perplexity is 9.3132 against 9.2252 for the 16-bit original, with 22.2630 dB signal-to-quantization-noise ratio and 88.75% top-1 agreement, while the GPU backbone shrinks 2.45x to 26.954 GiB. The included TubeGuard monitor flags uncertain tokens by their top-2 margin (AUROC 0.9423), but vision and OCR benchmarks are left for follow-up.

| Quick read | Result |
| :--- | :--- |
| Base model | Qwen/Qwen4-35B-A3B (mixture of experts, text and images) |
| Weight size | 5.5625 bits per weight (Joint1b x 4/6 NVFP4, blocks of 16) |
| GPU memory | 26.954 GiB resident (2.45x smaller than 66.094 GiB) |
| Host memory | about 40.96 GB for the untouched 16-bit embedding table |
| Quality, WikiText-2 | 9.3132 perplexity vs 9.2252 for the 16-bit model |
| SQNR | 22.2630 dB, 88.75% top-1 match |
| Router flips | 47.50% over 40 layers (lower than both 4-bit ablations on 39/39 layers) |
| Uncertainty monitor | TubeGuard AUROC 0.9423 [0.9349, 0.9497] |
| Cold load | 23.07 s on H200 |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Per-block format choice (Joint1b):** each block of 16 weights tries two encodings, the raw 4/6-bit NVFP4 form and a version rotated by a Walsh-Hadamard transform, and keeps whichever has lower error. The 1-bit choice is recorded in a mask. It is like trying two ways to pack a suitcase and keeping the tighter one per pocket.
- **Mean-centred FWHT branch:** before packing, the block mean is subtracted and an orthogonal fast transform spreads the values evenly, which suits blocks whose weight values cluster rather than spread.
- **Domain-matched global scales:** each expert gets its own overall scale computed from its largest value, so experts with different weight ranges are not forced to share one scale.
- **TubeGuard monitor:** a runtime check that watches the margin between the top two predicted tokens and flags steps where they are close, so a caller can slow down or ask for more compute exactly where the model is unsure. It is a signal, not a fix.
- **Untouched sensitive parts:** routers, the huge hashed embedding table and the vision encoder stay exactly in 16-bit, since small errors there change which experts a token visits.

`Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs` is a bit-exact **`Joint1b × 4/6` NVFP4** (`5.5625 bpw`, micro-block `b = 16`) packed release of **`Qwen/Qwen4-35B-A3B`**, paired with an inference-observable **`TubeGuard`** top-2 logit-margin monitor (`tau_cal = 0.50`). Rather than forcing every 16-weight block through a single static quantiser, each micro-block solves an exact per-block rate-distortion comparison between a raw `Adaptive 4/6` NVFP4 branch and a mean-centred orthonormal `FWHT-16` `4/6` branch, storing the 1-bit winner in a bit-packed mask alongside domain-matched per-expert global scales.

All `10,240` routed Mixture-of-Experts projections (`32,212,254,720` parameters across `40` layers × `256` experts) are packed in `Joint1b × 4/6`, compressing the GPU-resident backbone from **`70.968 GB` (`66.094 GiB`)** BF16 down to **`28.942 GB` (`26.954 GiB`, `2.45×`)** with **`26.954 GiB`** resident VRAM on cold reload. All `40` MoE routers (`mlp.gate.weight`, `41.943 MB`), `shared_expert` blocks, Gated DeltaNet and QSA attention projections, vision encoder, norms, embeddings (including the `40.960 GB` CPU-pinned hashed n-gram PLE table split into `10` BF16 shards), and LM head stay bit-identical in `BF16`.

## Lineage Across Our Qwen4-35B-A3B Releases

| Generation | Release / Study | Quantisation Method | Measured Cold-Reload / Benchmark Outcome |
|---|---|---|---|
| v1 | `ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs` | `.slqw v4` | Initial 8 GiB consumer-GPU Qwen4-35B-A3B release |
| v2 | `ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs` | `.slqw v5` | Revised packed format and calibration layout |
| v3 | `ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs` | Online FWHT + 4-bit PC-WSC+DRQ + 4 INT8 MoE layers | `23.532 GiB` cold-reload VRAM (`66.095 GiB` BF16), `9.7502` vs `9.7696` WT2 PPL |
| **v4 (This Release)** | **`ahrazzle/Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs`** | **Bit-exact `Joint1b × 4/6` NVFP4 (`5.5625 bpw`, `b = 16`, BF16 routers & PLE) + `TubeGuard`** | **`26.954 GiB` cold-reload VRAM, `9.3132` WT2 PPL (`22.2630 dB` SQNR), strictly lower router flip rate on `39/39` layers (`47.50%`), `TubeGuard` AUROC `0.9423` (`+34.22 pp` matched / `+40.47 pp` OOS 64-tok survival)** |

## Packed Checkpoint Footprint & Layout

Every safetensors shard stays strictly under `4.5 GB` across **`17` shards** (max shard `4.497 GB`). Because the upstream `160M × 128` hashed n-gram PLE table (`40.960 GB` BF16) stays CPU-resident and bit-identical in `BF16` rather than being lossily compressed, we report the routed-expert, GPU-backbone, and full on-disk footprints separately:

| Scope | Packed Footprint | BF16 Reference | Compression Ratio | Notes |
|---|---:|---:|---:|---|
| Routed MoE Experts (`32.212B` params) | `22.398 GB` (`20.860 GiB`) | `64.424 GB` (`60.000 GiB`) | `2.876×` | `5.5625 bpw` incl. FP32 global scales |
| **GPU-Resident Backbone (All CUDA Weights)** | **`28.942 GB` (`26.954 GiB`)** | **`70.968 GB` (`66.094 GiB`)** | **`2.452×`** | **`26.954 GiB`** allocated on cold CUDA load |
| CPU-Resident PLE Table (`160M × 128`) | `40.961 GB` (`38.148 GiB`) | `40.961 GB` (`38.148 GiB`) | `1.000×` | Untouched BF16 split into `10 × 4.096 GB` CPU buffers |
| Total Packed `.safetensors` (`17` shards) | `69.903 GB` (`65.102 GiB`) | `111.929 GB` (`104.242 GiB`) | `1.601×` | `1.626×` vs `113.65 GB` upstream Hub repo (which also stores unused MTP weights) |

Each of the `40` `Joint1b46MoEExperts` layers stores `12` packed buffers (`prefix` ∈ `{gate_up, down}`):
- `{prefix}_qweight` (`uint8`, `[256, M, K/2]`): low/high packed signed `E2M1` 4-bit nibbles.
- `{prefix}_scales` (`uint8`, `[256, M, K/16]`): unsigned `E4M3FN` micro-block scales (`0x00..0x7E`).
- `{prefix}_mu` (`float16`, `[256, M, K/16]`): IEEE-754 `FP16` pairwise tree-summed block mean (`0.0` when bypassed).
- `{prefix}_gate_mask` (`uint8`, `[256, M, K/128]`): bit-packed 1-bit selector (`1` = raw `4/6` bypass when `L0 <= L1`, `0` = `MC-FWHT-16` `4/6`; measured `42.09%` bypass, `39.42%` `4`-scale active across `2,013,265,920` blocks).
- `{prefix}_gs_raw_46`, `{prefix}_gs_mc_46` (`float32`, `[256]`): per-expert domain-matched global scales `amax / (6 × 256)`.

## Cold-Subprocess Round-Trip Verification

Before publishing to Hugging Face Hub, a brand-new isolated Python subprocess loaded the checkpoint strictly from the saved `.safetensors` directory on NVIDIA H200 (`zero` shared in-memory tensors), verified all `40` `Joint1b46MoEExperts` buffer dtypes, verified CPU pinning of all `10` BF16 PLE shards, verified SHA-256 bit-identity of all `40/40` BF16 MoE routers, and ran both held-out perplexity and live `use_cache=True` generation gates:

| Cold-Subprocess Gate | Measured Result | Reference / Gate | Status |
|---|---|---|---|
| Cold Load & Resident VRAM | `23.07 s`, `26.954 GiB` CUDA VRAM | `40` packed layers, `10` CPU PLE shards, `40/40` BF16 routers exact | PASS |
| Held-Out WikiText-2 `test` PPL (`32,768` tok, SHA-256 `9367ab056472...`) | **`9.3132`** (`mean_nll = 2.231428`, `0` NaN/Inf) | `9.3132 ± 0.01` (`|Δ| = 0.000047`) | PASS |
| Live `16`-Prompt `use_cache=True` Greedy (`6` GSM8K, `5` ARC-Challenge, `5` MBPP; `bs=1`, `64` steps) | **`16/16` coherent**, `0` NaN/Inf, `174.2 s` | `16/16` coherent non-degenerate, `0` NaN/Inf | PASS |
| `TubeGuard` Live Margin Telemetry (`1,024` steps, `tau_cal = 0.50`) | mean `4.688`, median `3.875`, p10 `0.375`, min `0.0000`, esc `133/1024` (`12.99%`) | Inference-observable top-2 logit margin | PASS |

Representative live `use_cache=True` greedy outputs from the cold-reloaded packed checkpoint:
- **GSM8K** (mean margin `6.979`, esc `3.1%`): "Step 1: Calculate the total number of eggs laid by Janet's ducks per day. Janet's ducks lay 16 eggs per day. Step 2: Calculate the number of eggs Janet eats for breakfast. Janet eats 3 eggs for breakfast. St..."
- **ARC CHALLENGE** (mean margin `3.082`, esc `12.5%`): "The correct answer is C. Planetary days will become shorter. Explanation: A planet's day is defined by the time it takes to complete one full rotation on its axis. If the planet's rotation speed increases, i..."
- **MBPP** (mean margin `4.569`, esc `10.9%`): "def remove_Occ(string, x): # Step 1: Initialize an empty string to store the result result = "" # Step 2: Find the first occurrence of the character first_occurrence = string.find(x) # Step 3: Find the last"

## Six-Arm H200 Benchmark & Honest Negative Finding (`USWS-MLP`)

From our controlled six-arm evaluation in [`Moissanite-Labs/quant#185`](https://github.com/Moissanite-Labs/quant/pull/185) on one NVIDIA H200 across the exact same `32,768` WikiText-2 `test` tokens and `128` held-out reasoning/code prompts (`48` GSM8K, `40` ARC-Challenge, `40` MBPP; `64`-token greedy horizon):

| Arm | Scheme | bpw | SQNR (dB) | WT2 PPL | % Deg. Recov. | WT2 Top-1 Match | 40-Layer Router Flip | 64-Tok Unguarded | TubeGuard 10% (Matched) | Rand-10% (5-Seed) | Margin AUROC [95% CI] |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Arm 0 | BF16 Reference | 16.0000 | ∞ | 9.2252 | 100.00% | 100.00% | 0.00% | 100.00% | — | — | — |
| Arm 1 | Plain NVFP4 | 4.5000 | 20.4799 | 9.3480 | 0.00% | 87.90% | 51.05% | 3.91% | 37.50% | 5.47% | 0.9280 [0.9188, 0.9372] |
| Arm 2 | Adaptive 4/6 NVFP4 | 4.5000 | 21.2241 | 9.3448 | 2.61% | 88.25% | 49.55% | 6.25% | 41.41% | 8.44% | 0.9323 [0.9238, 0.9407] |
| Arm 3 | MC-FWHT-16 NVFP4 | 5.5000 | 20.7719 | 9.3148 | 27.01% | 87.80% | 50.40% | 3.91% | 33.59% | 5.78% | 0.9304 [0.9220, 0.9387] |
| **Arm 4 (Published)** | **`Joint1b × 4/6`** | **5.5625** | **22.2630** | **9.3132** | **28.36%** | **88.75%** | **47.50%** | **4.69%** | **40.62%** | **6.41%** | **0.9423 [0.9349, 0.9497]** |
| Arm 5a (Excluded) | Joint1b×4/6 + Full-MoE USWS-MLP | 5.5625 | — | 9.1120* | 192.23%* | 87.26% | 52.46% | 1.56% | 18.75% | 2.81% | 0.9264 [0.9182, 0.9346] |
| Arm 5b (Excluded) | Joint1b×4/6 + Shared USWS-MLP | 5.5625 | — | 9.2991 | 39.79% | 88.84% | 47.53% | 4.69% | 40.62% | 6.56% | 0.9393 [0.9316, 0.9470] |
| Arm 5-null | Joint1b×4/6 + Haar RandSpecNull | 5.5625 | — | 9.2978 | — | — | — | — | — | — | — |

- **Why `USWS-MLP` is excluded:** Applying zero-training spectral consolidation (`USWS-MLP`) directly to routed `down_proj` experts appears to drop WikiText-2 PPL (`9.1120*`) only because it over-specialises to the WikiText-2 calibration distribution while destroying out-of-domain reasoning (`64`-token `TubeGuard` survival collapses from `40.62%` down to `18.75%` and router flips worsen from `47.50%` to `52.46%`). Restricting `USWS-MLP` to the shared expert avoids the collapse but fails its Frobenius-norm-matched Haar random spectral null (`9.2991` vs `9.2978`). Consequently, this release ships clean **`Joint1b × 4/6`** without `USWS-MLP`.
- **Router & `TubeGuard` statistical guarantees:** Arm 4 achieves strictly lower top-8 router flip rates than both `Adaptive 4/6` and `MC-FWHT-16` on all `39/39` non-zero layers (`L1..L39`; `L0 = 0.00%` identically). Matched `10%` `TubeGuard` beats the 5-seed Random-10% null by `+34.22 pp` (Holm-Bonferroni adjusted `p = 2.35 × 10⁻¹¹`); out-of-sample calibrated `tau_cal = 0.50` (`10.78%` realised escalation) lifts 64-token survival to `46.09%` vs `5.62%` (`+40.47 pp`, Holm `p = 8.88 × 10⁻¹⁵`).

## Blackwell GPU Kernel Profile (`k_joint1b_mcfwht_46`)

While this Hugging Face release includes a portable zero-build PyTorch dequantiser (`*_loader.py`) so it runs immediately on any PyTorch CUDA or CPU environment, the bit-identical fused Blackwell CUDA kernel (`k_joint1b_mcfwht_46`) is published in [`Moissanite-Labs/kernels#34`](https://github.com/Moissanite-Labs/kernels/pull/34) and verified on real `sm_120a` hardware (`NVIDIA RTX PRO 4500 Blackwell`, `cc 12.0`, `8192 × 4096` matrix):

| Kernel (`sm_120a`, `8192×4096`) | Latency | Effective Bandwidth | Registers / SMEM / Spills | DRAM SOL | Steady Power | Energy per Token |
|---|---:|---:|---|---:|---:|---:|
| `k_joint1b_mcfwht_46` Quantiser | `0.2579 ms` | `610.98 GB/s` | `40` regs / `0 B` SMEM / `0/0` spills | `90.64%` | `165.01 W` | `5.195 µJ/tok` (`0.2701 J/GB`) |
| `k_joint1b_mcfwht_46` Dequantiser | `0.2194 ms` | `718.08 GB/s` | `21` regs / `0 B` SMEM / `0/0` spills | `83.91%` | `165.01 W` | `4.418 µJ/tok` |

### Energy Efficiency & Power Profile

Real GPU board-rail power was logged continuously at `10.0 Hz` via NVML (`nvmlDeviceGetPowerUsage`, trapezoidal integration) on `NVIDIA H200` (driver `595.112.13`, `140.401 GiB` VRAM):

| Run Scope | Wall Time | `nvml_avg_power_w` | Peak Power | `energy_wh_run` | Tokens | `energy_j_per_tok` | `energy_tok_per_j` | Temp (Mean / Peak) | Throttle Mask |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| Cold-Reload Verification (WT2 + Live 16-Prompt) | `271.8 s` | `287.954 W` | `347.038 W` | `21.74189 Wh` | `35,114` | `2.229048 J/tok` | `0.4486 tok/J` | `40.32 °C / 44.0 °C` | `0x0` |
| Combined Packed Export + Cold-Reload Verification | `461.0 s` | `233.627 W` | `347.038 W` | `29.91462 Wh` | `35,114` | `3.066943 J/tok` | `0.3261 tok/J` | — | — |
| Six-Arm H200 Evaluation (`quant#185`) | `4,280.1 s` | `135.549 W` | `402.275 W` | `161.15541 Wh` | `496,481` | `1.168543 J/tok` | `0.8558 tok/J` | `35.84 °C / 47.0 °C` | `0x1` (`gpuIdle` only) |

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

NVML measures GPU board-rail power only (`UNCONTROLLED_CLOUD_H200_NOT_CONTROLLED_BENCHMARK`) and excludes host CPU, system DRAM, NIC, storage, and datacenter PUE overhead. Board-rail GPU energy per token sits roughly twenty orders of magnitude above the Landauer physical erasure floor (`k_B T ln 2 ≈ 2.87 × 10⁻²¹ J/bit` at `300 K`) because CMOS capacitance switching, HBM/SRAM movement, and static leakage dominate real hardware dissipation.

## Getting Started

Download the full repository (including `config.json`, `*_loader.py`, tokenizer assets, and `SHA256SUMS`) and verify integrity:

```bash
hf download ahrazzle/Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs --local-dir ./Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs
cd Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs
sha256sum -c SHA256SUMS
```

Run inference with live `TubeGuard` top-2 logit-margin monitoring via the bundled zero-dependency loader (`transformers >= 5.27.0`, `torch >= 2.6.0`, `safetensors >= 0.4.3`, `>= 32 GiB` GPU VRAM + `>= 48 GB` host RAM for the CPU-pinned BF16 PLE table):

```python
import os
os.environ["USE_HUB_KERNELS"] = "0"
os.environ["TRANSFORMERS_NO_KERNELS"] = "1"

import torch
# The repository ships one *_loader.py:
from <loader module> import TubeGuardMonitor, <joint1b46 loader>

model, processor = <joint1b46 loader>(
    "./Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs",
    device="cuda",
    verify_sha256=False,
)

messages = [{"role": "user", "content": "State Parseval's identity for the orthonormal Walsh-Hadamard transform in one paragraph."}]
inputs = processor.apply_chat_template(
    messages,
    enable_thinking=False,
    add_generation_prompt=True,
    tokenize=True,
    return_dict=True,
    return_tensors="pt",
)
inputs = {k: v.to("cuda") if isinstance(v, torch.Tensor) else v for k, v in inputs.items()}

guard = TubeGuardMonitor(tau_cal=0.50)
gen_ids = []
model.config.text_config.use_cache = True
with torch.no_grad():
    out = model(**inputs, use_cache=True)
    pkv, logits = out.past_key_values, out.logits[0, -1, :]
    for _ in range(96):
        step = guard.observe(logits)  # step["escalate"] flags narrow top-2 margin <= 0.50
        tok = step["top1_id"]
        gen_ids.append(tok)
        if tok == processor.tokenizer.eos_token_id:
            break
        out = model(input_ids=torch.tensor([[tok]], device="cuda"), past_key_values=pkv, use_cache=True)
        pkv, logits = out.past_key_values, out.logits[0, -1, :]

print(processor.tokenizer.decode(gen_ids, skip_special_tokens=True))
print("TubeGuard summary:", guard.summary())
```

Standard `AutoModelForImageTextToText.from_pretrained("ahrazzle/Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs", trust_remote_code=True, dtype=torch.bfloat16, low_cpu_mem_usage=True)` is also wired directly through `auto_map` in `config.json`.

## Known Limitations

- **Portable eager PyTorch dequantisation:** `*_loader.py` dequantises active experts in chunked pure PyTorch for zero-build portability and exact bit parity; for peak decode throughput on Blackwell (`sm_120a`), pair the packed buffers with the fused CUDA kernel in `Moissanite-Labs/kernels#34`.
- **Host RAM for untouched BF16 PLE:** Keeping the `160M × 128` hashed n-gram PLE table bit-identical in `BF16` preserves perplexity and routing behaviour without PLE quantisation error, at the cost of `40.96 GB` of CPU RAM (`10` sharded CPU buffers).
- **Multimodal evaluation scope:** Vision encoder weights remain untouched in `BF16`, while formal empirical verification in this release focused on WikiText-2 perplexity, 40-layer MoE routing stability, and text/math/code greedy generation (`GSM8K`, `ARC-Challenge`, `MBPP`); full vision/OCR benchmark suites are left for follow-up evaluation.

## Licence & Attribution

- **Upstream model:** Derivative of [`Qwen/Qwen4-35B-A3B`](https://huggingface.co/Qwen/Qwen4-35B-A3B) under the **Apache License 2.0** (full text in `LICENSE`, derivative notice in `NOTICE_UPSTREAM_LICENSE.txt`).
- **Adaptive 4/6 scaling:** Builds on *Four Over Six: More Accurate NVFP4 Quantization with Adaptive Block Scaling* (Cook et al., 2025; `arXiv:2512.02010`; [`mit-han-lab/fouroversix`](https://github.com/mit-han-lab/fouroversix)).
- **Open verification code & kernels:** Full offline reproduction scripts, pure-stdlib bit-exact verifiers, and Blackwell kernels are published in [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant/pull/185) and [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels/pull/34).
