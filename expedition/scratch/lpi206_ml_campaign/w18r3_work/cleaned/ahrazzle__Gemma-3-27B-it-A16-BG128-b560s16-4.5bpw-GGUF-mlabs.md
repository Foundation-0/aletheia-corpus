---
license: gemma
license_link: https://ai.google.dev/gemma/terms
library_name: gguf
pipeline_tag: text-generation
base_model:
  - google/gemma-3-27b-it
base_model_relation: quantized
language:
  - en
  - multilingual
tags:
  - gguf
  - moissanite-labs
  - aletheia
  - lattice-quantization
  - a16-lattice
  - extended-hamming
  - imatrix-preconditioned
  - quantization
  - text-generation
  - conversational
  - gemma3
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://ai.google.dev/gemma/terms">Gemma Terms of Use (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs

## In plain words

This is a quantized Gemma-3-27B-it, a text chat model, packaged as a GGUF file that runs in ordinary llama.cpp. It takes the 27B text backbone and stores each of its 434 linear weight matrices at a modeled 4.5018 bits per weight using a lattice codebook, then writes the reconstructed values as standard 16-bit floats so no custom kernel is needed. It is meant for people who want a smaller Gemma on consumer hardware, and it is not for images: the vision projector is absent even though the config still mentions it. Running it needs at least 64 GB of system or unified memory because the published file is 49.09 GiB on disk, and a bit-packed runtime archive of the same weights would be about 14.82 GiB. The honest trade-off is quality: WikiText KL against a Q8_0 reference is 0.017873 ± 0.000603, which is 42.40% lower than the matched dequantized Q4_K_M control but still not zero, and the Python KL is within noise of that control.

| Quick read | Result |
| :--- | :--- |
| Base model | `google/gemma-3-27b-it` (text backbone) |
| Format | GGUF v3, F16 evaluation file |
| On-disk size | 49.09 GiB (`52,706,436,192 B`) |
| Modeled bitrate | 4.5018 bpw |
| Quality (WikiText KL) | 0.017873 ± 0.000603 |
| Versus Q4_K_M control | 42.40% lower KL |
| Memory needed | >= 64 GB system or unified memory |
| Licence | Gemma Terms of Use |

### What is new here, in simple terms

- **Ball quantization:** instead of rounding each weight alone, a block of 128 weights is rounded together to the nearest point in a shared codebook. It is like snapping a whole constellation of stars to the nearest known cluster rather than moving each star separately.
- **`A_16` lattice:** the codebook lives on a 16-dimensional grid built from even integers plus a Hamming error-correcting code, so only certain well-spaced points are legal. A checkerboard is the 2D version: your piece may only stand on half the squares.
- **Extended Hamming code:** parity structure inside that grid keeps nearby legal points far apart, which limits how badly a whole block can round. The card reports that this avoided the MLP collapse seen with the E8 arm at 27B.
- **Importance preconditioning:** each column is scaled by a quarter-power of how much it matters, quantized, then scaled back. The heavy-tailed parts get more of the codebook's resolution, like giving more pixels to the busy part of a picture.
- **560 code bits per ball:** the codebook has 560 bits of choice for 128 weights, about 4.375 bits each, plus a 16-bit shared scale per group, which sums to 4.5018 bpw.
- **No Hadamard rotation:** unlike some arms, no random rotation is applied before rounding, so the comparison isolates the lattice and preconditioning choices.

Code and technical detail: [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant) for the quantizer and the public sweep record.


> **Format Notice:** This is a **dequantized FP16 evaluation GGUF (`52.71 GB` / `49.09 GiB` on disk)**, not a bit-packed 4.5-bpw binary. All 434 quantized linear weight matrices (25.60B parameters across attention and MLP layers) carry the exact reconstructed `hA16BG128:b560s16` (`4.5018` modeled bpw) codebook values stored as standard `F16` tensors so the checkpoint runs directly in vanilla upstream [`llama.cpp`](https://github.com/ggml-org/llama.cpp). A bit-packed runtime archive of these same quantized weights would occupy `~14.82 GiB` (`13.42 GiB` active payload plus `1.39 GiB` `Q8_0` embeddings and `5.17 MiB` `F32` norms).

Scaling lattice ball quantization to 27 billion parameters exposes a failure mode that stays mild at 4B and 12B: diagonal importance preconditioning couples with the half-integer coset of $E_8$ to amplify near-nullspace rounding error on Gemma's heavy-tailed MLP gates, whereas the Construction-A Extended Hamming lattice $A_{16} = 2\mathbb{Z}^{16} + C_{[16,11,4]}$ contains the zero codeword directly and avoids that collapse. This release publishes the winning arm (`hA16BG128:b560s16`) from a preregistered 26-row `Q8_0`-reference sweep of [`google/gemma-3-27b-it`](https://huggingface.co/google/gemma-3-27b-it) across all 62 text layers (`434` linear matrices, `25,598,361,600` quantized weights).

* **Best WikiText KL across all 13 arms tested.** Against the `Q8_0` reference, `hA16BG128:b560s16` reaches WikiText KL `0.017873 ± 0.000603` at `4.5018` modeled bpw — **`-42.40%` (`-9.47` combined SE)** below the precision- and offload-matched dequantized control `file:Q4_K_M-imat@16` (`0.031029 ± 0.001252` at `4.8060` bpw, `--ngl 4`), and **`-48.32%` (`-11.87` combined SE)** below raw `file:Q4_K_M-imat` (`0.034581 ± 0.001272`, `--ngl 20`).
* **$A_{16}$ scales cleanly to 25.60B weights without $E_8$'s MLP collapse.** On WikiText it beats both `hEBG128:b560s16` (`-10.63%`, `-2.21` combined SE) and `hZBG128:b560s16` (`-18.41%`, `-3.61` combined SE), holding `ffn_gate` / `ffn_up` weight error to `-23.09 / -23.36 dB` compared to `-17.51 / -17.74 dB` for unregularized `hEBG128:b560s16`. On held-out Python (`0.012369 ± 0.001602`), the three `b560` ball arms sit within statistical noise of one another (`-1.12` combined SE vs. `file:Q4_K_M-imat@16`).
* **Standard GGUF v3, reproducible sweep record.** Every tensor uses standard GGML types (`F16`, `F32`, `Q8_0`), and the full preregistration, amendments, and 26-row JSONL results (`47dfb1e3...`) are public in [Moissanite-Labs/quant#143](https://github.com/Moissanite-Labs/quant/pull/143).

## **Models Overview**

In `hA16BG128:b560s16`, each of the 434 linear matrices (`attn_q`, `attn_k`, `attn_v`, `attn_output`, `ffn_gate`, `ffn_up`, `ffn_down` across 62 layers) is column-preconditioned by diagonal quarter-power importance scales $s_j = \max((\mathrm{imp}_j / \bar{\mathrm{imp}})^{1/4}, 0.01)$ from a WikiText importance matrix (no Hadamard rotation is applied in `hA16BG128`, `hEBG128`, or `hZBG128`), partitioned into groups of **`n = 128` weights per ball** (`BG128`, eight 16D `A_16` sub-blocks), rounded onto the $A_{16}$ spherical ball codebook budgeted at **`560` code bits per 128-weight ball** (`b560`, `4.375` code bpw) with a **`16`-bit per-group log-scale** (`s16`, `0.125` scale bpw, plus `0.0018` bpw column/tensor scale overhead = `4.5018` modeled bpw), inverted back by $s_j^{-1}$, and cast once from `float64` to `float16` for GGUF evaluation.

| Property | Specification |
| :--- | :--- |
| **Base Model** | `google/gemma-3-27b-it` (text backbone: 62 layers, `hidden_size=5376`, `intermediate_size=21504`, `vocab_size=262208`; text-only GGUF, no vision encoder) |
| **Quantization Recipe** | `hA16BG128:b560s16`: quarter-power (`p = 0.25`) diagonal imatrix preconditioning + `A_16` (`2 Z^16 + C_{[16,11,4]}`) spherical ball rounding (`128` weights/ball, `560` code bits/ball, `16`-bit group scales; no Hadamard rotation) |
| **Modeled Active Bitrate** | **`4.5018 bpw`** across `434` linear matrices (`25,598,361,600` active weights; theoretical bit-packed checkpoint `~14.82 GiB`) |
| **On-Disk GGUF Layout** | Standard GGUF v3, `808` tensors (`27,009,346,304` total params): `434` `F16` quantized linear matrices (`248` attention = `7.63 GiB`, `186` FFN = `40.05 GiB`), `1` `Q8_0` `token_embd.weight` (`1.39 GiB`), `373` `F32` RMSNorm vectors (`5.17 MiB`) |
| **Primary Artifact** | `gemma-3-27b-it-hA16BG128-b560s16.gguf`, `52,706,436,192 B` (`49.09 GiB`), SHA-256 `1a20138f82a47dc1eeda8a7c113520050ae117df779f19e70007ba924f5121fb` |
| **Calibration I-Matrix** | WikiText calibration i-matrix (`100` chunks), SHA-256 `c8c8bdfa1215c3070ddb1d7dd8589351edaf5d4d42207f232cc13947ab2e8982` (`0` fallback tensors) |
| **Runner** | `Moissanite-Labs/quant` commit `7868b979`, streaming arm writer |

## **Benchmark Results**

KL divergence and perplexity measured against the `Q8_0` reference (`gemma-3-27b-it-Q8_0.gguf`, baseline WikiText PPL `7.2990`, Python PPL `3.8191`) using upstream `llama-perplexity --kl-divergence` (`llama.cpp` v0.5.0, build `11146`, commit `7fe450e19`, `--ctx 512 --batch 512 --chunks 40`, `10,200` scored WikiText positions) on an Apple M1 Max (`64 GB` unified memory).

Because partial GPU offload introduces CPU `vec_dot_q4_K_q8_K` activation rounding on packed `Q4_K` arms (accounting for `91.8%` of the `+0.003552` WikiText KL gap between `file:Q4_K_M-imat` at `--ngl 20` and `file:Q4_K_M-imat@16` at `--ngl 4`), the table reports **both** the matched-precision, matched-`ngl 4` dequantized control (`file:Q4_K_M-imat@16`) and the raw packed baseline (`file:Q4_K_M-imat`).

| Arm | Modeled bpw | `--ngl` | Mean W-err (`dB`) | WikiText KL (mean ± SE) | WikiText PPL | Python KL (mean ± SE) | Python PPL |
| :--- | :---: | :---: | :---: | :--- | :---: | :--- | :---: |
| `file:Q4_K_M-imat` (raw stock) | `4.8060` | `20` | `-24.03` | `0.034581 ± 0.001272` | `7.3766` | `0.015967 ± 0.001205` | `3.8885` |
| `file:Q4_K_M-imat@16` (de-biased F16 control) | `4.8060` | `4` | `-24.03` | `0.031029 ± 0.001252` | `7.3932` | `0.014543 ± 0.001100` | `3.8920` |
| `hZBG128:b560s16` | `4.5018` | `8` | `-22.96` | `0.021905 ± 0.000939` | `7.3823` | `0.012212 ± 0.001193` | `3.8681` |
| `hEBG128:b560s16` | `4.5019` | `8` | `-20.59` | `0.019999 ± 0.000748` | `7.3677` | `0.011089 ± 0.001023` | `3.8262` |
| **`hA16BG128:b560s16` (this release)** | **`4.5018`** | **`4`** | **`-23.45`** | **`0.017873 ± 0.000603`** | **`7.3964`** | **`0.012369 ± 0.001602`** | **`3.8432`** |

<details>
<summary>Per-layer-kind weight-reconstruction error (dB) across the 434 quantized matrices</summary>

| Arm | `attn_q` | `attn_k` | `attn_v` | `attn_output` | `ffn_gate` | `ffn_up` | `ffn_down` | Pooled (`dB`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `file:Q4_K_M-imat` | `-22.24` | `-22.22` | `-27.82` | `-22.72` | `-22.67` | `-22.67` | `-27.89` | `-22.83` |
| `hZBG128:b560s16` | `-22.92` | `-22.83` | `-23.29` | `-24.35` | `-22.87` | `-23.13` | `-21.37` | `-20.75` |
| `hEBG128:b560s16` | `-20.93` | `-20.85` | `-21.34` | `-24.99` | `-17.51` | `-17.74` | `-20.79` | `-15.97` |
| **`hA16BG128:b560s16`** | **`-23.50`** | **`-23.40`** | **`-23.90`** | **`-25.12`** | **`-23.09`** | **`-23.36`** | **`-21.78`** | **`-20.49`** |

</details>

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** (`provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| Apple M1 Max (`64 GB` unified memory) | `llama-perplexity --kl-divergence` (`--ngl 4`, WikiText `958.2 s` / Python `194.7 s`) | Not recorded | Not recorded | Not recorded | Not recorded | Not recorded | Not recorded (Apple M-series host; NVML telemetry absent) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Fetch the full repository so `config.json`, tokenizer assets, `SHA256SUMS`, and license notices stay together, then verify checksums offline:

```bash
hf download ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs --local-dir ./gemma3-27b-quant
cd ./gemma3-27b-quant
sha256sum -c SHA256SUMS
```

Because all 808 tensors use standard GGML types (`F16`, `F32`, `Q8_0`), run the file directly with vanilla upstream [`llama.cpp`](https://github.com/ggml-org/llama.cpp) (verified in the sweep with `llama.cpp` v0.5.0, build `11146`, commit `7fe450e19`):

```bash
llama-cli -m gemma-3-27b-it-hA16BG128-b560s16.gguf -ngl 4 -c 8192 -p "Hello"
```

Memory sizing: the `49.09 GiB` F16 file requires a host with `>= 64 GB` system/unified memory (on `64 GB` Apple M-series, keep `-ngl 4` to stay within Metal command-buffer limits; multi-GPU or `>= 64 GB` VRAM hosts can offload further).

## **Provenance, Scope & Limitations**

* **Quantized-reference stratum:** All KL numbers are measured against `unsloth/gemma-3-27b-it-GGUF` rev `7cd0121f2530b00e42c4df952d4cad4418c0b3c1` (`gemma-3-27b-it-Q8_0.gguf`, `28,707,972,192 B`, SHA-256 `4f8cb99283aa9ed7926280a372e0b04224d2be0b790a03b5ad85d25a18906499`), not against an uncompressed BF16 teacher, because a 27B BF16 teacher exceeds 64 GB unified memory. Do not pool these KL values with BF16-reference sweeps.
* **Rebuild & verification caveat:** The sweep runner deleted its temporary GGUF after scoring, and commit `7868b979` did not record `file_sha256` or `other_tensors_that_differ` on ball-arm JSONL rows (non-block tensors are copied verbatim by `write_copy_streaming`, while `12/26` `file:`/`@16` rows explicitly log `other_tensors_that_differ == []`). The published file (`1a20138f...`) was deterministically rebuilt from the identical runner commit (`7868b979`), source `Q8_0` GGUF (`4f8cb992...`), and WikiText i-matrix (`c8c8bdfa...`), and structurally validated (GGUF v3 header, `808` tensors, sorted in-bounds offsets). Re-scoring the rebuild hit the same 64 GB Metal command-buffer limit (`llama_decode ret = -3`), so the reported KL metrics come from the sweep run (`results.jsonl` SHA-256 `47dfb1e3b98dbeb3bc1a0e3d4a863355f1bdf2f626e9a4dd96b8ffe9a51f64`), and direct live generation on the rebuilt file has not yet been logged.
* **Inherited GGUF header KV metadata:** Because the streaming GGUF writer copies header KV pairs verbatim from the source `Q8_0` GGUF, the binary header still contains inherited metadata (`general.quantized_by = "Unsloth"`, `general.file_type = 7`, `quantize.imatrix.file = "gemma-3-27b-it-GGUF/imatrix_unsloth.dat"`). The actual 434 linear matrices in this file were quantized with the WikiText i-matrix (`c8c8bdfa...`) and stored as `F16`, not `Q8_0`.
* **Text-only checkpoint:** Root `config.json` is copied from `unsloth/gemma-3-27b-it-GGUF` (and therefore retains `vision_config`), but this GGUF contains only the 62-layer text backbone (`27,009,346,304` parameters) with no vision projector (`mmproj`) tensors.

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Quantization & Sweep Harness** | `quant` (`run.py`, `hamming.py`, `ggufedit.py`) | `hA16BG128:b560s16` lattice ball quantizer, streaming GGUF writer, preregistered sweep record (`#143`) | [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant) |
| **GGUF Inference & KL Scoring** | `llama.cpp` v0.5.0 (build `11146`, commit `7fe450e19`) | Standard `llama-cli` / `llama-perplexity --kl-divergence` evaluation and inference runtime | [ggml-org/llama.cpp](https://github.com/ggml-org/llama.cpp) |

## **License & Attribution**

This is a quantized derivative of `google/gemma-3-27b-it` distributed under the upstream **Gemma Terms of Use**. The full license text is bundled in `LICENSE`, and upstream provenance notices are in `NOTICE_UPSTREAM_LICENSE.txt`. Any use or redistribution must comply with the [Gemma Terms of Use](https://ai.google.dev/gemma/terms), including attribution and use restrictions.

Gemma is a trademark of Google LLC. This is an independent community quantization and is not affiliated with or endorsed by Google.
