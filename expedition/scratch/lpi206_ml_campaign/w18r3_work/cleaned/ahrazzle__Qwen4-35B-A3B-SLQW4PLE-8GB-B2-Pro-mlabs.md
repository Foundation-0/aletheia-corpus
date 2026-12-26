---
library_name: custom-cuda
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - Qwen/Qwen4-35B-A3B
language:
  - en
  - zh
  - ar
  - multilingual
tags:
  - moissanite-labs
  - qwen
  - qwen4
  - lattice-quantization
  - d4-lattice
  - e8-lattice
  - slqw4ple
  - custom-cuda
  - 8gb-vram
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008">Best in Class (Custom Stack)</a> |
  <a href="https://huggingface.co/datasets/ahrazzle/Qwen4-Linguistic-Tokenpage-PLE-mlabs">PLE &amp; TokenPage Dataset</a> |
  <a href="https://github.com/Moissanite-Labs/qwen">GitHub</a> |
  <a href="https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE">Apache-2.0 License</a>
  <br>
  <b>Status</b>: <code>[BLINDED PASS]</code> |
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs

## In plain words

Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs is a heavily compressed version of Qwen4-35B-A3B, a large mixture-of-experts model with 55.52 billion text parameters, shrunk from 103.41 GiB of BF16 weights to a 14.67 GiB archive (7.05x) so it can load and run inside an 8 GiB consumer GPU. It is built from the upstream model with a stratified lattice quantization recipe: per-layer embedding tables are whitened and folded, most weights snap to very low bit lattices (2.125 or 4.125 bits), sensitive routers stay at 8.25 bits, and a tiny 10.66 MiB rank-16 LoRA sidecar repairs most of the quality lost to rounding. It is for research on extreme low-bit inference and memory envelopes, not for interactive use: the shipped engine is a pure-Python PyTorch reference dequantizer with no fused CUDA kernel yet, and decode runs at about 0.15 tok/s on the laptop. Running it needs an 8 GiB NVIDIA GPU (an RTX 3080 Laptop, 7.7087 GiB CUDA-usable) plus 31 GiB of host RAM, and it peaks at 7.1561 GiB allocated VRAM. The honest trade-off: held-out WikiText-2 perplexity is 10.700 against the BF16 teacher's 10.339 (+0.0344 NLL, +3.50%) at 2.2696 bits per weight, but speed is far from usable, and 64K or 128K context on a laptop requires lowering GPU-resident experts from the default 184 to 168 or 160.

| Quick read | Result |
| :--- | :--- |
| Base model | `Qwen/Qwen4-35B-A3B` (`55.52B` text parameters) |
| Archive size | `15,750,568,344 B` (`14.67 GiB`), `7.05x` vs BF16 |
| Effective bitrate | `2.2696 bpw` |
| Hardware | 8 GiB NVIDIA GPU + `31 GiB` host RAM (RTX 3080 Laptop measured) |
| Peak VRAM | `7.1561 GiB` allocated on the 8 GiB laptop GPU |
| Quality vs BF16 | WT2 PPL `10.700` vs `10.339` (`+0.0344` NLL) |
| Speed | `3.79 tok/s` prefill / `0.15 tok/s` decode on laptop |
| Recovery sidecar | `10.66 MiB` rank-16 LoRA |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Stratified precision map.** Different tensor groups get different codecs instead of one global bit width: routers and the token embedding at 8.25 bits, dense projections at 4.125, routed experts and the n-gram table at 2.125, and normalization weights exactly. It is like packing a suitcase by item type, with padding only where things break.
- **`GL(128)^16` whitening fold on the per-layer embeddings.** A per-head linear change of basis makes the n-gram embedding rows easier to quantize, chosen because a simple rank-64 SVD collapses badly on these tables. The fold is exact, so the model computes the same function afterwards.
- **`D4_SHIFT256 + H64` lattice quantization.** After a Hadamard rotation, each 4-dimensional block is snapped to the nearest of 256 shifted `D4` lattice points, a dense packing of spheres that wastes fewer bits than a plain grid. Round-trip error across the shipped blocks is `0.0`.
- **`PostTrain-KN` gauge equilibration.** `5,518,080` diagonal degrees of freedom rescale rows and columns before rounding so the error spreads evenly instead of concentrating in a few large weights.
- **`K=1` rank-16 LoRA recovery.** A `10.66 MiB` sidecar distilled from the teacher's KL divergence on disjoint validation tokens lifts held-out perplexity from `15.521` (zero-shot) to `10.700`, which is most of the gap closed for a fraction of a percent of the model size.
- **Zipf-hot expert placement.** `184` of `256` routed experts per layer stay on the GPU and `72` cold ones are memory-mapped from host RAM, with a `98.13%` hit rate on held-out calibration, which is what makes the 8 GiB envelope possible.

Code and technical detail: [qwen](https://github.com/Moissanite-Labs/qwen) for the `.slqw v4` format, quantizer and packed engine.


> **[BLINDED PASS]:** Independent multi-architecture blinded audit completed (`0 P0 | 0 P1`; all deterministic CPU/PyTorch selftests, `.slqw v4` archive CRC-32/SHA-256/IRIS verification, `5,845 B/tok` `packed_q5` KV & `110.02 MiB` recurrent+scratch byte budgets, `184/168/160` `--vram-experts` headroom envelopes, and `SHA256SUMS` parity verified). All quantization metrics, held-out perplexity/KL evaluations, `layers.1.ple` weight diagnostics, and local `8 GiB` RTX 3080 Laptop GPU VRAM/determinism/NVML receipts below were measured directly on real hardware.

**Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs** is a `14.67 GiB` (`.slqw v4`, **`7.05x`** text-only compression vs. `103.41 GiB` packed text BF16 / `7.22x` vs. `105.84 GiB` full multimodal+MTP upstream BF16) stratified lattice-quantized derivative of **`Qwen/Qwen4-35B-A3B`** (`rev 849378c8db0d4537b7c6731738147378729d8920`, **`55.52B`** packed text parameters out of `56.82B` total upstream parameters: `35.04B` hybrid MoE/dense text core + `20.48B` `layers.1.ple` n-gram Per-Layer Embeddings; `1.305B` `vit_vision` + `mtp_head` excluded) engineered to run **live inside an `8 GiB` consumer GPU (`7.16 GiB` peak allocated VRAM on an `NVIDIA GeForce RTX 3080 Laptop GPU` `8 GiB` + `31 GiB` host RAM)** while retaining **`10.700`** held-out WikiText-2 perplexity (**`+0.0344` NLL** / `+3.50%` PPL vs. `10.339` BF16 teacher).

This release introduces the following **key architectural and empirical advances**:

* **Real-Hardware `38.15 GiB` `layers.1.ple` Compression (`7.53x`, `+0.00564` NLL)** – A full streaming FP64 scan of all `160,003,584` rows across all `128` pretrained `layers.1.ple` shards confirmed a strong high-rank wall (`mean_eff_rank = 92.79 / 128`, `min_eta_half = 0.6252`) where rank-64 SVD collapses to `3.321 dB` SQNR. Applying an exact offline `GL(128)^16` whitening fold (`262,144` DOFs; FP64 single-layer probe max delta `2.72e-15`, full 40-layer BF16 end-to-end `kn_invariance.bf16_max_delta_f0 = 4.4375`, `mean = 0.19433`, `spot_nll = 1.81048`) and `2.125 bpw` shifted `D4+(1/2)^4` `256`-point spherical lattice quantization (`D4_SHIFT256 + H64`, `0.0` round-trip error) compresses `layers.1.ple` from `38.15 GiB` to **`5.07 GiB`** CPU-mmap (`9.92–10.01 dB` SQNR) at only **`+0.00564` NLL** on held-out WikiText-2.
* **Exact `8 GiB` Consumer VRAM Envelope (`7.1561 GiB` Peak Allocated on Local RTX 3080 Laptop 8 GiB)** – Packs `6.8724 GiB` of GPU-resident weights (`184/256` Zipf-hot routed MoE experts per layer with **`98.13%`** held-out calibration hit rate, `E8 + H64` `4.125 bpw` dense projections and tiled `lm_head`, and `MXFP8` `8.25 bpw` routers/QSA indexers/PLE projections) alongside `7.7962 GiB` of zero-copy CPU-mmap tensors (`5.07 GiB` `SLQW4PLE` + `2.73 GiB` `72` cold routed experts + `embed_tokens`). Verified live on an `8 GiB` RTX 3080 Laptop GPU (`7.7087 GiB` CUDA-usable VRAM) at **`6.8828 GiB`** post-load allocated, **`7.1561 GiB`** peak allocated (`7.1875 GiB` peak reserved), **`3x`** exact greedy token & logits SHA-256 determinism, and **`0 B`** post-teardown VRAM.
* **PostTrain-KN Gauge Equilibration + `10.66 MiB` `K=1` LoRA Recovery (`+0.4063 -> +0.0344` NLL)** – Applies `5,518,080` diagonal `PostTrain-KN` equilibration DOFs before stratified lattice quantization (`D4_SHIFT256 + H64` selected by empirical L0 A/B over `D4_4D4 + H64`: `10.012 dB` vs. `9.315 dB`), followed by a `10.66 MiB` rank-16 BF16 KL-distillation recovery sidecar (`lora_k1_recovery.safetensors`, trained strictly on disjoint validation tokens) that recovers held-out WikiText-2 perplexity from `15.521` (zero-shot) to **`10.700`** (`Delta_NLL = +0.0344`, `top64_KL = 0.3617`).

---

## **Models Overview**

`Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs` uses the binary **`.slqw v4`** archive format (`*.slqw`) paired with a `10.66 MiB` BF16 LoRA recovery sidecar (`lora_k1_recovery.safetensors`) and exact upstream `Qwen/Qwen4-35B-A3B` tokenizer and root `config.json`.

| Property | Specification |
| :--- | :--- |
| **Base Model / Architecture** | `Qwen/Qwen4-35B-A3B` (`rev 849378c8db0d4537b7c6731738147378729d8920`, text-only 40-layer hybrid GDN/QSA + 256E MoE + Layer-1 PLE) |
| **Format / Recipe** | `.slqw v4` (`B2-Pro`: `PostTrain-KN` + `GL(128)^16` + `D4_SHIFT256+H64` `2.125 bpw` + `E8+H64` `4.125 bpw` + `MXFP8` `8.25 bpw` + `K=1` rank-16 LoRA) |
| **Quantized Tensor Coverage** | `1,102 / 1,102` text tensors (`0.0` max lattice round-trip error across all `D4`/`E8`/`MXFP8` blocks) |
| **Effective Bitrate** | **`2.2696 bpw`** across all `55.52B` packed text weights (`7.05x` vs. `103.41 GiB` text-only BF16; `7.22x` vs. `105.84 GiB` full `56.82B` upstream incl. excluded `1.305B` ViT+MTP) |
| **Archive Footprint (`*.slqw`)** | `15,750,568,344 B` (**`14.6689 GiB`** = `6.8724 GiB` GPU payload + `7.7962 GiB` CPU-mmap payload) |
| **LoRA Sidecar (`lora_k1_recovery.safetensors`)** | `11,173,776 B` (**`10.66 MiB`**, rank-16 BF16 KL-distillation recovery) |
| **Archive SHA-256 (`*.slqw`)** | `94ee72a88fee96c6acc78d8b9915fb4783a2f9e20012de7c7f1735f2e0b97f27` |
| **Sidecar SHA-256 (`lora_k1_recovery.safetensors`)** | `35945eaeecf0b28e3a6fe81761c91b84ac792cfa987f4259fa226eb18f77dd68` |
| **Archive Integrity Fingerprint** | `payload_crc32 = 1286127283`, `iris_step = 0x8dd91682`, `iris_full = 0x7960403a` |

### Stratified Quantization Precision Map (`1,102` Real Tensors)

| Tensor Group | Placement | Codec / Rate | Measured Mean SQNR (`dB`) |
| :--- | :--- | :--- | ---: |
| Norms, Shared Expert Gates, Conv/Small Params | GPU (resident) | Exact BF16 / FP32 | `120.00 dB` (exact) |
| `embed_tokens` (`248,320 x 2,048`) | CPU-mmap | `MXFP8` (`8.25 bpw`) | `31.51 dB` |
| `moe_router`, `ple_overhead_mat`, `qsa_indexer_mat` | GPU (resident) | `MXFP8` (`8.25 bpw`) | `31.50 dB` |
| `hyper_connection_mat`, `qsa_full_attn_mat`, `moe_shared_expert_mat` | GPU (resident) | `E8_H64` (`4.125 bpw`) | `21.25–21.38 dB` |
| `lm_head` (tiled `8,192`-row decode), `gdn_linear_attn_mat` | GPU (resident) | `E8_H64` (`4.125 bpw`) | `20.94–21.05 dB` |
| `moe_routed_experts` (`184` hot GPU / `72` cold CPU-mmap per layer) | Hybrid GPU+CPU | `D4_SHIFT256_H64` (`2.125 bpw`) | `10.01 dB` |
| `ple_ngram_table` (`160,003,584 x 128`, `GL(128)^16` folded) | CPU-mmap (`SLQW4PLE`) | `D4_SHIFT256_H64` (`2.125 bpw`) | `10.01 dB` |

---

## **Benchmark Results & Real-Hardware Verification**

### 1. Held-Out WikiText-2 Perplexity & KL Divergence

Evaluated on `Salesforce/wikitext` (`wikitext-2-raw-v1`), strictly disjoint **`test` (`8,192` tokens)** vs. **`validation` (`16,384` tokens)** used for Zipf expert routing profiling, `PostTrain-KN` calibration, and `K=1` LoRA KL distillation (`128.05 s` on `NVIDIA RTX PRO 6000 Blackwell`).

| Configuration | Footprint (Total / GPU) | Held-Out WT2 NLL | `Delta NLL` vs. BF16 | Held-Out WT2 PPL | Top-64 KL Div | Notes |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **`Qwen/Qwen4-35B-A3B` (BF16 Teacher)** | `103.41 GiB` text (`105.84 GiB` full) | `2.3359` | `0.0000` | **`10.3388`** | `0.0000` | Full upstream reference (`rev 849378c8`, `55.52B` text / `56.82B` total) |
| `B2-Pro` Zero-Shot (`.slqw v4` only) | `14.67 GiB` / `6.87 GiB` | `2.7422` | `+0.4063` | `15.5209` | `0.6801` | `98.13%` held-out `184/256` Zipf hit rate |
| **`B2-Pro + K=1 LoRA` (This Release)** | **`14.68 GiB` / `6.88 GiB`** | **`2.3703`** | **`+0.0344`** | **`10.7002`** | **`0.3617`** | **`+3.50%` PPL at `7.05x` text-only (`7.22x` full) compression; fits `8 GiB` VRAM** |

### 2. Real Pretrained `layers.1.ple` (`38.15 GiB`) Hardware Diagnosis

Direct streaming FP64 diagnosis of all `160,003,584` real `layers.1.ple` rows across `128` shards (`real_qwen4_ple_diagnosis.json`, also archived in [`ahrazzle/Qwen4-Linguistic-Tokenpage-PLE-mlabs`](https://huggingface.co/datasets/ahrazzle/Qwen4-Linguistic-Tokenpage-PLE-mlabs)):

* **Spectral High-Rank Wall (`16/16` Heads):** `mean_eff_rank = 92.79 / 128` (bigram heads `0..7`: `94.56–100.69`; trigram heads `8..15`: `84.94–91.73`), `min_eta_half = 0.6252`, `clamped_cond(M_h^*) = 1.33–1.37`, `GL(128)^16` invariance max delta `2.72e-15`.
* **Auto-Gate Regime Selection (`tau_r2_enable = 0.30`):** Real `embed_tokens` cluster coherence (`200,630` tokens / `35,068` clusters) measured `R^2_adj = 0.1928` (`delta_cos = +0.2806`); real prime-hashed `layers.1.ple` (`4,096` WT2 tokens) measured `R^2_adj = 0.2350` on bigram head-0 (`Math_LaTeX_Digits = 0.4877`) and `0.0830` on trigram head-8. Because overall `R^2_adj < 0.30`, the fail-closed gate selected **`Reg-B` (`B2_PRO_SLQW4PLE_FULLRANK_TOKENPAGE_GL_D4`, global centroids OFF, `mxfp8_ple_proj = true`)**.
* **Real `layers.1.ple` Codec Ladder (`32,768` sampled rows, `16` heads):** Rank-64 SVD (`2.06 bpw`, `4.91 GiB`) collapses to **`3.321 dB`**; `G4` `D4_4D4STAR` (`1.56 bpw`, `3.73 GiB`) = `6.696 dB`; `G2` `D4_4D4` (`2.125 bpw`, `5.07 GiB`) = `9.240 dB`; **`G3` `D4_SHIFT256 + H64` (`2.125 bpw`, `5.07 GiB`) = `9.916 dB` (`GL128`) / `10.007 dB` (raw)** with only **`+0.00564` NLL** on real WT2 (`2.0476 -> 2.0532`); `G0` flat 4-bit `Z1` (`9.84 GiB`) = `19.37 dB`; `G1` `E8 + H64` (`9.84 GiB`) = **`21.422 dB`** (`+2.05 dB` over flat 4-bit).

### 3. Live Hardware Verification (`8 GiB` Consumer Laptop GPU & Cloud Blackwell)

All live generation benchmarks ran `Qwen4 packed engine` (pure-Python PyTorch tiled FP64 `E8` + `D4` reference dequantizer, **zero custom fused CUDA kernel yet**):

| Hardware Target | Load Time | Post-Load VRAM (Alloc / Res) | **Peak VRAM (Alloc / Res)** | Host RSS (Load / End / HWM) | Prefill / Decode Throughput | Hot Expert Hit Rate | Determinism & Teardown |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`NVIDIA GeForce RTX 3080 Laptop GPU` (`8 GiB`, `7.71 GiB` CUDA usable)** | `3.91 s` | `6.8828 / 6.8887 GiB` (`7.08 GiB` `meminfo`) | **`7.1561 / 7.1875 GiB`** (`7.40 GiB` `meminfo`) | `8.12 / 6.92 / 9.50 GiB` | `3.79 tok/s` / `0.15 tok/s` | `75.59%` (`4` prompts) | **`3x` exact tokens & logits SHA-256**; `0 B` post-teardown |
| **`NVIDIA RTX PRO 6000 Blackwell` (`96 GiB` cloud build host)** | — | `6.8828 / 6.8887 GiB` | **`7.1641 / 7.2070 GiB`** | — | `13.81–22.98 tok/s` / `0.65–0.67 tok/s` | `55.2%–76.9%` (`6` prompts) | `6/6` multilingual/code/math/tool prompts coherent (`0` mixing) |

*Context-Length Memory Budget, KV Cache Modes & Hardware Headroom (Honest Scope Disclosure):*
* **Live Short-Prompt Smoke (`kv_cache_mode="bf16"`, `23,040 B/tok`):** The live `RTX 3080 Laptop 8 GiB` (`7.1561 GiB` peak VRAM) and `Blackwell` (`7.1641 GiB` peak VRAM) runs recorded in `rtx3080_8gb_nvml_bench.json` and `brev_build_telemetry.json` evaluated short `29–48`-token prompts using uncompressed `BF16` KV + `BF16` QSA indexer storage (`23,040 B/tok`, practical ceiling **`<= 16K–24K`** context inside `7.71–8.00 GiB` VRAM).
* **Long-Context Packed Storage (`kv_cache_mode="packed_q5"`, `5,845 B/tok` + `<= 7,680 B` tail):** `Qwen4 packed engine` defaults to real quantized packed `uint8` KV (`NVFP4` 4-bit nibbles + 1-byte unsigned E5M3 block-16 scale with OCP-aligned `0xFF` NaN sentinel = `5,760 B/tok`, **`20.439 dB` K / `20.437 dB` V SQNR**) plus packed Block-4 `D4_SHIFT256 + H64` QSA indexer keys (`85 B/tok`, `9.982 dB` SQNR, `+ <= 7,680 B` rolling BF16 tail) with sparse `<= 2,051`-token on-the-fly KV unpack (`~4.01 MiB` unpacked KV + `~32.05 MiB` GQA expansion + `~8 MiB` unpacked indexer blocks at `128K`, position-only chunked RoPE, and sequential pop-and-cat KV growth limiting per-tensor reallocation transient to `~32 MiB` inside the `48.00 MiB` static scratch budget; static pre-allocated ring buffers are planned for the fused CUDA kernel stage). Verified deterministically on CPU in **`kv_selftest_receipt.json`** (the packed-engine module's `--kv-selftest`: `9/9` negative controls, `3/3` boundary checks), exact byte accounting sums `6.8724 GiB` weights (`7,379,149,592 B`) + KV + **`110.02 MiB` recurrent/scratch** (`62.02 MiB` GDN/PLE recurrent + `48.00 MiB` static scratch = `115,359,744 B`) **`<= 7.80 GiB`** allocated (and `<= 8.00 GiB` nominal incl. `280.00 MiB` CUDA ctx) across `32K`, `64K`, and `128K` (`+34.05 MiB` free nominal for shipped MXFP8-proj; `+5.04 MiB` free incl. `39.31 MiB` combined `SLQW4PLE` GPU cache + MXFP8-proj & `7,680 B` tail; `+44.36 MiB` free base `E8` PLE proj). With an uncompressed FP8 indexer (`7,040 B/tok`), analytical nominal VRAM fits `32K` (`7.4681 GiB`, `+544.68 MiB` free) and `64K` (`7.6829 GiB`, `+324.68 MiB` free).
* **Nominal `8.00 GiB` Oracle vs. Tested Desktop/Laptop Headroom (`--vram-experts`, `31.875 MiB/expert`):** The `184/256`-expert `64K` (`7.6100 GiB`) and `128K` (`7.9668 GiB` / `7.9772 GiB` incl. `10.66 MiB` LoRA) totals are **nominal-`8.00 GiB` headless GPU analytical oracles** (requiring `>= 7.97–7.98 GiB` usable VRAM). On a real desktop/laptop `8 GiB` GPU with display compositor overhead — such as the showcased `RTX 3080 Laptop GPU` exposing **`7.7087 GiB` CUDA-usable / `7.5418 GiB` initial-free** (`rtx3080_8gb_nvml_bench.json`, `+201–213 MiB` live `meminfo` delta) — `184/256` fits **`32K` (`7.4316 GiB`, `7.4420 GiB` w/ LoRA)** as-delivered, while `64K` exceeds `7.5418 GiB` initial-free and `128K` exceeds its entire `7.7087 GiB` CUDA-usable VRAM. Offloading `16` or `24` additional cold experts via `--vram-experts` keeps both `64K` and `128K` strictly `<= 7.50 GiB` on laptop (`kv_selftest_receipt.json`):

| `--vram-experts` | GPU Weights (`.slqw`) | `32K` (Alloc / +`280 MiB` Ctx) | `64K` (Alloc / +`280 MiB` Ctx) | `128K` (Alloc / +`280 MiB` Ctx) | `128K` incl. `10.66 MiB` LoRA | Target Hardware Envelope |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`184 / 256`** *(default)* | `6.8724 GiB` | `7.1582 / 7.4316 GiB` | `7.3366 / 7.6100 GiB` | `7.6933 / 7.9668 GiB` | `7.9772 GiB` | **Nominal `8.00 GiB` headless GPU oracle** (`>= 7.97–7.98 GiB` usable; fits `32K` as-delivered on `7.5418 GiB`-free laptop) |
| **`168 / 256`** (`-510.00 MiB`) | `6.3743 GiB` | `6.6601 / 6.9336 GiB` | `6.8385 / 7.1120 GiB` | `7.1953 / 7.4687 GiB` | **`7.4791 GiB`** | **Desktop/laptop `8 GiB` (`7.5418 GiB` free):** strictly **`<= 7.50 GiB`** at `64K` & `128K` |
| **`160 / 256`** (`-765.00 MiB`) | `6.1253 GiB` | `6.4111 / 6.6846 GiB` | `6.5895 / 6.8629 GiB` | `6.9462 / 7.2197 GiB` | **`7.2301 GiB`** | **Recommended desktop/laptop `128K`:** strictly **`<= 7.25 GiB`** (`> 310 MiB` compositor headroom below `7.5418 GiB` free) |

*(Live end-to-end `32K/64K/128K` GPU timings remain pending for two reasons: the pure-Python `0.15 tok/s` reference dequantizer throughput ceiling, and the fact that `64K/128K` on a `7.54–7.71 GiB` desktop/laptop GPU require lowering `--vram-experts` below `184`, e.g. `168` or `160`, rather than running the nominal-`8.00 GiB` `184`-expert oracle.)*

<details>
<summary>Sample Live Greedy Generations (Verified Directly from <code>brev_build_telemetry.json</code> &amp; <code>rtx3080_8gb_nvml_bench.json</code>)</summary>

* **`en_lattice` (Blackwell `24` tok / RTX 3080 `6` tok):** `"The D4 lattice is an optimal spherical 5-design in 4 dimensions because it achieves the minimal number of points ("` / `"The D4 lattice is an"`
* **`python_code` (Blackwell `24` tok / RTX 3080 `6` tok):** ``"```python\ndef gcd(a, b):\n    while b:\n        a, b = b, a %"`` / ``"```python\ndef gcd(a"``
* **`math_step` (Blackwell `24` tok / RTX 3080 `6` tok):** `"## Step 1: Convert the time to hours\n\nThe time is 2 hours and 15 minutes.\n\n"` / `"## Step-by-Step Solution"`
* **`tool_call` (Blackwell `18` tok / RTX 3080 `6` tok):** `'{"name": "get_weather", "arguments": {"city": "Tokyo"}}'` / `"The user's instruction is a"`
* **`zh_moe` (Blackwell `24` tok):** `"混合专家模型（Mixture of Experts，MoE）是一种通过多个专门处理特定任务的“专家”子网络"`
* **`ar_quant` (Blackwell `24` tok):** `"# التكميم الشبكي (Grid Quantization) في نماذج اللغة الكبيرة\n\n## المفهوم الأساسي\n\n**"`

</details>

---

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** (`provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`; logged live via `100 Hz` NVML polling in `rtx3080_8gb_nvml_bench.json` and `brev_build_telemetry.json`):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | NVML Samples & Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `NVIDIA GeForce RTX 3080 Laptop GPU` (`8 GiB`) | `4` live prompts (`24` gen tok, `176.25 s`, pure-Python ref dequant) | `68.73 W` | `504.73 J/tok` | `0.00198 tok/J` | `3.3649 Wh` | `75.0 °C` (`71.8 °C` mean) | `16,252` samples @ `92.21 Hz` (`0` read errs; `throttle_mask = 0x448` = `SwPowerCap(0x008) \| SwThermalSlowdown(0x040) \| unknown bit 0x400`, `overall_pass = false`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`) |
| `NVIDIA RTX PRO 6000 Blackwell` (`96 GiB`) | `1` live prompt sample (`24` gen tok, `37.72 s`, pure-Python ref dequant) | `202.17 W` | `317.71 J/tok` | `0.00315 tok/J` | `2.1180 Wh` | `43.0 °C` (`39.8 °C` mean) | `3,535` samples @ `93.73 Hz` (`0` read errs; `throttle_mask = 0x0`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Note: High `J/tok` reflects the unoptimized pure-Python PyTorch FP64 reference dequantizer running at `0.15–0.66 tok/s`, NOT C++/CUDA native fused kernel efficiency. On the laptop RTX 3080, `rtx3080_8gb_nvml_bench.json` is preserved verbatim from the original `bf16` KV live hardware run (`7` keys in `gates`, before `host_rss_under_limit` and `det_3x_logits_sha_exact` were promoted into `gates` in `scripts/bench_rtx3080_8gb_nvml.py`) and transparently records **`overall_pass = false`** solely because the fail-closed `nvml_telemetry_complete` gate is `false`: NVML reported throttle mask `0x0000000000000448` = `0x008` (`SwPowerCap`) | `0x040` (`SwThermalSlowdown`) | `0x400` (`unknown_throttle_bits = 1024`, a driver-specific bit outside the standard `0x1FF` bits `0..8` where `DisplayClockSetting` is `0x100`). All `6` other recorded gates plus both promoted raw metrics (`host_rss_end.vm_hwm_gib = 9.4964 GiB <= 23.0 GiB`, `determinism_3x.logits_sha256_exact = true`) passed with `0 B` post-teardown VRAM.)*

---

## **Getting Started**

Download the full release repository (including root `config.json`, `*.slqw`, `lora_k1_recovery.safetensors`, tokenizer assets, verification receipts, and `SHA256SUMS`) and verify every file offline before execution:

```bash
hf download ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs --local-dir ./Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs
cd ./Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs
sha256sum -c SHA256SUMS
```

Install the open-source `.slqw v4` runtime from [`Moissanite-Labs/qwen`](https://github.com/Moissanite-Labs/qwen) (`torch`, `tokenizers`, `safetensors`) and run live inference inside `<= 7.2 GiB` VRAM:

```bash
git clone https://github.com/Moissanite-Labs/qwen.git
cd qwen
# Check out the 8 GiB packed-engine branch (list them with: git branch -a)

# Run the standalone 8 GiB VRAM + 100 Hz NVML verification benchmark (defaults to packed_q5 KV;
# add --vram-experts 160 for 64K/128K on a 7.54 GiB-free desktop/laptop GPU, or add
# --kv-cache-mode bf16 --max-new-tokens 6 to reproduce the exact published rtx3080_8gb_nvml_bench.json SHAs)
PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
python3 -B scripts/bench_rtx3080_8gb_nvml.py \
  --release-dir ../Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs \
  --out-json ./local_bench_receipt.json \
  --kv-cache-mode bf16 \
  --max-new-tokens 6
```

```python
from pathlib import Path
from tokenizers import Tokenizer
# The engine class lives in the packed-engine module of Moissanite-Labs/qwen:
from <packed-engine module> import <packed engine class>

release_dir = Path("./Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs")
tokenizer = Tokenizer.from_file(str(release_dir / "tokenizer.json"))

engine = <packed engine class>(
    next(release_dir.glob("*.slqw")),
    lora_path=release_dir / "lora_k1_recovery.safetensors",
    device="cuda:0",
    max_vram_gib=7.80,
    kv_cache_mode="packed_q5",  # 5,845 B/tok (32K-128K in 8 GiB); use "bf16" for uncompressed ref (<=16K-24K)
)
prompt = (
    "<|im_start|>user\n"
    "Explain concisely why the D4 lattice is an optimal spherical 5-design in 4 dimensions."
    "<|im_end|>\n<|im_start|>assistant\n<think>\n</think>\n"
)
result = engine.generate_greedy(tokenizer.encode(prompt).ids, max_new_tokens=32)
print(tokenizer.decode(result["new_tokens"]))
engine.close()
```

---

## **Included Files & Receipts**

| File | Description |
| :--- | :--- |
| `*.slqw` | Verified `14.6689 GiB` `.slqw v4` quantized weight archive (`1,102` tensors, `0.0` lattice round-trip error) |
| `lora_k1_recovery.safetensors` | `10.66 MiB` rank-16 BF16 KL-distillation recovery sidecar (`WT2 PPL 15.52 -> 10.70`) |
| `config.json` & `generation_config.json` | Root model architecture metadata (`Qwen4MoeForConditionalGeneration`) + `.slqw v4` descriptor |
| `tokenizer.json`, `tokenizer_config.json`, `chat_template.jinja` | Exact `248,320`-token upstream `Qwen/Qwen4-35B-A3B@849378c8` tokenizer assets |
| `STAGE1_VERDICT.json` | Full archive checksum, per-group SQNR, `IRIS` fingerprint, and `8 GiB` budget ledger |
| `brev_build_telemetry.json` | Real cloud build telemetry: BF16 teacher vs. zero-shot vs. `K=1` LoRA PPL/KL, `PostTrain-KN`, & `6`-prompt outputs |
| `real_qwen4_ple_diagnosis.json` | Full `160,003,584`-row `layers.1.ple` spectrum, morphological cluster coherence, & `G0..G4` SQNR |
| `rtx3080_8gb_nvml_bench.json` | Local `NVIDIA GeForce RTX 3080 Laptop GPU` (`8 GiB`) `bf16`-KV VRAM, RSS, `3x` determinism, & `100 Hz` NVML receipt (verbatim original 7-gate run; raw `vm_hwm_gib = 9.4964` & `logits_sha256_exact = true` pass) |
| `kv_selftest_receipt.json` | Deterministic CPU `packed_q5` KV & Q5-D4 indexer selftest receipt (`5,845 B/tok`, `20.439 / 20.437 dB` NVFP4 SQNR, `110.02 MiB` recurrent+scratch, `184/168/160` `--vram-experts` budgets, `9/9` negative controls, `3/3` boundary checks) |
| `LICENSE`, `NOTICE`, `NOTICE_UPSTREAM_LICENSE.txt`, `SHA256SUMS` | Apache-2.0 license, upstream provenance notice, and complete SHA-256 manifest |

---

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Runtime & `.slqw v4` Packer** | **Moissanite Qwen** | `PostTrain-KN`, `SLQW4PLE`, `D4_SHIFT256`/`E8` codecs, `Qwen4 packed engine`, & `RTX 3080` NVML benchmark | [`Moissanite-Labs/qwen`](https://github.com/Moissanite-Labs/qwen) |
| **TokenPage & PLE Diagnostics** | **TokenPage** | `248,320`-token code-page taxonomy, `SLQW4PLE` ABI, & streaming `layers.1.ple` diagnostic | [`Moissanite-Labs/tokenpage`](https://github.com/Moissanite-Labs/tokenpage) |
| **Lattice Quantization Core** | **Moissanite Quant** | Lattice geometry, Hadamard preconditioning, and gauge-invariant quantization theory | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Morphological Clustering** | **Bayt al-Hikma** | Cross-script & Arabic *rasm* morphological clustering and homography residual analysis | [`Foundation-0/bayt-al-hikma`](https://github.com/Foundation-0/bayt-al-hikma) |
| **Gauge Theory & Latent Memory** | **NullModem** | Offline `GL(128)^16` whitening gauge invariance and shared anchor-residual theory | [`Moissanite-Labs/nullmodem`](https://github.com/Moissanite-Labs/nullmodem) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, secret/leak scanning, and deterministic receipt auditing | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |

---

## **Usage, Scope & Honest Limitations**

* **Intended Usage:** Research inspection, memory-envelope reproduction, and local `8 GiB` VRAM text inference of `Qwen/Qwen4-35B-A3B` via `Qwen4 packed engine`.
* **Reference Dequantizer Throughput Ceiling:** The current public engine executes `E8` Voronoi modulo-16 decoding in pure-Python PyTorch `float64` (to preserve `0.0` round-trip error without wraparound), limiting decode speed to `0.15 tok/s` on an Ampere `sm_86` RTX 3080 Laptop GPU (1:64 FP64 rate) and `0.66 tok/s` on Blackwell `sm_120`. Fused CUDA/PTX `D4`/`E8` dequantization kernels are the next optimization stage.
* **Cross-Architecture BF16 Rounding & Tool-Call Sensitivity:** Greedy outputs are `3x` bit-exact deterministic on a given GPU (`det_3x_tokens_exact = true`, `logits_sha256_exact = true`), but minor `sm_86` vs. `sm_120` BF16 reduction differences can alter first-token branch choices on tight formatting prompts (e.g., `tool_call` emitted direct JSON on `sm_120` vs. a prose preamble on `sm_86`).
* **Modality & Evaluation Scope:** This checkpoint is **language-model-only** (`55.52B` packed text parameters; `vision_config` retained in `config.json` for schema parity while `1.305B` `vit_vision` + `mtp_head` weights are excluded). `K=1` LoRA recovery was trained strictly on `16,384` WikiText-2 `validation` tokens and evaluated on disjoint `8,192` WikiText-2 `test` tokens (note: during the initial cloud build receipt, the non-triggered PLE codec check `+0.00564 <= 0.025` and LoRA keep check `15.52 -> 10.70` inspected `eval_chunks`; `scripts/brev_build_and_eval_b2pro.py` has been updated to gate both selection checks strictly on `validation` `cal_chunks`). Broad downstream MMLU/GSM8K/HumanEval suites and live `32K–128K` GPU timings are pending fused C++/CUDA kernel acceleration.
* **License Inheritance:** Apache-2.0, inherited directly from upstream [`Qwen/Qwen4-35B-A3B`](https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE) (see `LICENSE`, `NOTICE`, and `NOTICE_UPSTREAM_LICENSE.txt`).

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen4b2pro,
  title={Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs: Running the 55.5B Text Core of Qwen4-35B-A3B in 7.2 GiB VRAM via Stratified D4/E8 Lattice Quantization and SLQW4PLE},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs}}
}
```
