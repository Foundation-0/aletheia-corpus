---
library_name: custom-cuda
license: apache-2.0
license_link: https://github.com/princeton-pli/Goedel-Prover-V3/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - PrincetonPLI/Goedel-Prover-V3
language:
  - en
tags:
  - moissanite-labs
  - goedel
  - goedel-prover
  - lean4
  - theorem-proving
  - lattice-quantization
  - d4-lattice
  - e8-lattice
  - custom-cuda
  - 8gb-vram
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008">Best in Class (Custom Stack)</a> |
  <a href="https://github.com/Moissanite-Labs/quant">Moissanite Quant</a> |
  <a href="https://github.com/princeton-pli/Goedel-Prover-V3/blob/main/LICENSE">Apache-2.0 License</a>
  <br>
  <b>Status</b>: <code>[BLINDED PASS]</code> |
  <b>License</b>: <a href="https://github.com/princeton-pli/Goedel-Prover-V3/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Goedel-Prover-V3-D4-E8-8GB-v3-mlabs

## In plain words

Goedel-Prover-V3-D4-E8-8GB-v3-mlabs is a Lean 4 theorem prover that runs on a single 8 GiB laptop GPU. You give it a theorem statement and it writes the proof: the same job as the 27B-parameter Goedel-Prover-V3, but with the weights compressed from 50.1 GiB to 7.9 GiB, so the model fits in the memory of a gaming laptop instead of a multi-GPU server. It is for local research, for checking proofs against a real Lean compiler, and for reproducing the full inference stack on hardware you already own, not for serving many users at once. You need an NVIDIA GPU with 8 GiB of VRAM (tested on an RTX 3080 Laptop), about 1.8 GiB of system RAM, and Python with torch, tokenizers and safetensors; checking the download offline needs only the Python standard library. The trade is small and measured: on held-out Lean proofs it stays within 2.4% of the original model's perplexity, and it proves 3 of 6 held-out test theorems where the original proves 4, at about 5.3 tokens per second. All of it builds on our lattice quantization work, and the GitHub links below go to the full derivations, code and receipts.

| Quick read | Result |
| :--- | :--- |
| Hardware | One 8 GiB NVIDIA GPU (RTX 3080 Laptop, Ampere, tested) |
| Download | 7.92 GiB of weights plus a 97 MiB correction layer |
| Memory in use | 6.70 GiB GPU plus 1.22 GiB system RAM for weights; 7.23 GiB peak GPU during generation |
| Compression | 6.4x smaller than the 50.96 GiB BF16 original; 2.53 bits per weight on average |
| Speed | 5.1 to 5.5 tokens/s decoding; 2.8 s cold load |
| Proof quality | Held-out Lean perplexity 2.8848 vs 2.8174 for the original (+2.4%) |
| Live Lean 4.36.0 | 3 of 6 held-out theorems proved, vs 4 of 6 for the original and 2 of 6 without the correction layer |
| Reconstruction | 0.0 round-trip error: every weight decodes exactly to its stored lattice point |
| Reproducibility | 3x greedy runs are bit-exact, cold, warm and thermally soaked |

### What is new here, in simple terms

- **Drop what a prover never uses.** The upstream model carries a vision encoder for images. Lean proving is text only, so those weights are removed before anything is compressed.
- **Balance paired layers first.** Some matrices are multiplied together, such as the up and down projections in a feed-forward block. Rescaling one up and the other down leaves the output unchanged, but makes both easier to store in few bits. We do this exactly, across four families of pairs, without touching the model's behaviour.
- **Rotate before rounding.** A Hadamard rotation mixes each vector so no single weight dominates. When the numbers are rounded afterwards, the error spreads evenly instead of piling onto a few large values.
- **Round to a lattice, not a fixed grid.** Ordinary low-bit formats round each number to evenly spaced levels. We round small groups of numbers to the nearest point of a dense sphere packing instead, D4 for the big matrices and E8 where accuracy matters more. A tighter packing leaves less empty space between points, so the same number of bits carries more of the original value.
- **Spend bits where they matter.** Small tensors such as norms and convolutions stay exact, the embedding table, decay gates and attention key/value projections get 8 or 4 bits, and the large dense matrices get about 2. That mix is why the average is 2.53 bits per weight.
- **Patch the damage with a small trained adapter.** Compression alone loses proof quality. A set of rank-16 corrections (97 MiB in total) is trained on 49,152 tokens of complete proofs to pull the outputs back toward the original model. It is one correction pass, not a fine-tune.
- **Keep the vocabulary table out of GPU memory.** The 248,320-token embedding is the largest single tensor. TokenPage keeps it in ordinary RAM and reads it zero-copy, so GPU memory goes to the layers that compute.
- **Write kernels for these formats.** Standard CUDA libraries do not know our lattice layouts, so Moissanite Kernels provides the Ampere and AVX2 code that unpacks and multiplies them without register spills.

Code and technical detail: [Moissanite Quant](https://github.com/Moissanite-Labs/quant) for lattice quantization, [Moissanite Qwen](https://github.com/Moissanite-Labs/qwen) for the container format and recovery pipeline, [Moissanite Kernels](https://github.com/Moissanite-Labs/kernels) for the GPU kernels, [TokenPage](https://github.com/Moissanite-Labs/tokenpage) for CPU-mapped embeddings, [Aletheia](https://github.com/Foundation-0/aletheia) for verification. Upstream: [Goedel-Prover-V3](https://github.com/princeton-pli/Goedel-Prover-V3).

---

> **[BLINDED PASS]:** Independent multi-architecture blinded audit completed (`0 P0 | 0 P1`). Archive integrity (`*.slqw` CRC-32 / SHA-256 / IRIS, `0.0` lattice round-trip error, `SHA256SUMS` parity, `hf download --local-dir` compatibility), `49/49` fail-closed CPU self-tests, hygiene scans (`0` secrets, user/home paths, or internal IDs), cloud BF16-vs-quantized Lean 4 perplexity and KL evaluations, and live 3-pass Cold / Warm / Thermally-Soaked `8 GiB` RTX 3080 Laptop + live Lean `4.36.0` compilation receipts (re-verified bit-exact via `audit-lean`) have all passed.

A 27.36-billion-parameter dense Lean 4 theorem prover does not need a four-GPU H100 node just to run locally, because three quarters of its layers are constant-state Gated DeltaNet recurrences and every linear matrix dimension in the text backbone is divisible by `1024`. **Goedel-Prover-V3-D4-E8-8GB-v3-mlabs** packs the full text core of [`PrincetonPLI/Goedel-Prover-V3`](https://huggingface.co/PrincetonPLI/Goedel-Prover-V3) (`rev a3c768ef80fa584bee63777bc68eecaf6c0858ca`, `26,895,998,464` text parameters after stripping `333` unused vision-encoder tensors totaling `878.77 MiB`) into a `7.9215 GiB` `.slqw v4` archive (`6.7002 GiB` GPU-resident payload plus `1.2211 GiB` zero-copy CPU-mmap `embed_tokens`) paired with a `97.07 MiB` rank-16 BF16 KL-distillation recovery sidecar (`lora_k1_recovery.safetensors`). On a single `NVIDIA GeForce RTX 3080 Laptop GPU` (`8 GiB`, `7.7087 GiB` CUDA-usable), it loads cold in `2.78 s`, stays inside `7.2335 GiB` peak allocated VRAM and `1.7420 GiB` peak host RAM (`VmHWM`), decodes at `5.11–5.45 tok/s` across Cold, Warm, and Thermally-Soaked passes with bit-exact `3x` greedy determinism, and holds held-out Lean 4 proof perplexity to `2.8848` (`+0.0237` NLL / `+2.39%` PPL vs. `2.8174` for the `50.96 GiB` BF16 teacher).

* **Dead-ViT Stripping & Exact 4-Family Diagonal Gauge Equilibration** – Upstream `PrincetonPLI/Goedel-Prover-V3` ships `language_model_only: false` and `333` unquantized BF16 vision tensors (`460,730,096` params, `878.77 MiB`) unused in Lean proving; removing them leaves `851` text tensors (`26.90B` params, `50.098 GiB` BF16). Applying an analytically zero-error diagonal equilibration across all `64` layers and `lm_head` (`1,774,592` DOFs: `input_layernorm` into GDN/attention, `post_attention_layernorm` into `gate`/`up`, `up_proj` vs. `down_proj`, and `final_norm` into `lm_head`, clamped to `[0.25, 4.0]`) checks out at `bf16_mean_logit_delta = 0.023541` (`max = 0.9375`) before a single weight is quantized.
* **Stratified `D4_SHIFT256` / `E8` / `MXFP8` Lattice Quantization (`0.0` Round-Trip Error)** – Quantizing all `368` large dense backbone matrices with Hadamard-preconditioned shifted `D4+(1/2)^4` 256-point spherical lattice coding (`D4_SHIFT256_H64`, `2.125 bpw`, `9.98–9.99 dB` SQNR) while keeping the `32` shared GQA `k_proj`/`v_proj` matrices (`+40 MiB`) and tiled `lm_head` in `E8_H64` (`4.125 bpw`, `20.96–20.99 dB` SQNR), the `96` GDN decay/beta projections `in_proj_a`/`in_proj_b` and CPU-mmap `embed_tokens` in `MXFP8_G32` (`8.25 bpw`, `31.51–31.52 dB` SQNR), and `353` norms/conv/GDN parameters in exact `FP32_RAW` (`10.09 MiB`) achieves `6.32x` text-only compression (`6.43x` vs. full upstream BF16) with exact `0.0` Voronoi round-trip error across all `851/851` tensors.
* **Pure Apache-2.0 `K=1` LoRA Recovery (`+0.3165 -> +0.0237` NLL)** – Dense `2.125 bpw` quantization alone degrades held-out Lean 4 NLL by `+0.3165` (`2.8174 -> 3.8662` PPL) and drops pure-`Init` Lean `4.36.0` compilation from `4/6` to `2/6`. Training `192` rank-16 BF16 KL-distillation adapters (`97.07 MiB`, `278.03 s` on Blackwell) strictly on `49,152` tokens of complete proofs from Apache-2.0 [`project-numina/NuminaMath-LEAN`](https://huggingface.co/datasets/project-numina/NuminaMath-LEAN) (zero overlap with held-out `eval` or `val`; CC BY-SA 4.0 `Goedel-Prover-V3-train` excluded) recovers held-out Lean 4 NLL to `1.0595` (`+0.0237` vs. teacher, `top64_KL = 0.1549`) and brings live Lean `4.36.0` pure-`Init` compilation back to `3/6` on both `96 GiB` Blackwell and local `8 GiB` RTX 3080.

---

## **Models Overview**

`Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` uses the checksummed **`.slqw v4`** binary container (`*.slqw`) paired with `lora_k1_recovery.safetensors`, upstream `PrincetonPLI/Goedel-Prover-V3` tokenizer assets, a language-only root `config.json`, and `*_verify.py`.

| Property | Specification |
| :--- | :--- |
| **Upstream Model & Revision** | `PrincetonPLI/Goedel-Prover-V3` (`rev a3c768ef80fa584bee63777bc68eecaf6c0858ca`, base `Qwen/Qwen3.8-27B`) |
| **Architecture** | `Qwen3_5ForConditionalGeneration` (text-only `language_model_only: true`: `48` Gated DeltaNet + `16` GQA full-attention layers, `H=5120`, `I=17408`, `V=248320`) |
| **Packed Text Parameters** | `26,895,998,464` across `851` text tensors (`333` dead ViT tensors / `460,730,096` params stripped) |
| **Effective Bitrate** | **`2.5299 bpw`** (`6.32x` vs. `50.098 GiB` text BF16; `6.43x` vs. `50.956 GiB` full upstream BF16) |
| **Archive Footprint (`*.slqw`)** | `8,505,647,488 B` (**`7.9215 GiB`** = `6.7002 GiB` GPU payload + `1.2211 GiB` CPU-mmap payload) |
| **LoRA Sidecar (`lora_k1_recovery.safetensors`)** | `101,788,256 B` (**`97.07 MiB`**, `192` rank-16 BF16 adapters on `in_proj_qkv`/`q_proj`, `out_proj`/`o_proj`, `mlp.down_proj`) |
| **Archive SHA-256 (`*.slqw`)** | `a993366057614ce8b18f8d6e96e9f73180bbed08ee0503041b0d927b66d73830` |
| **Sidecar SHA-256 (`lora_k1_recovery.safetensors`)** | `e70887e499b18054b92047ee6cbd2d275602e61b3a70f0a24adbf13c8e709a83` |
| **Archive Integrity Fingerprint** | `payload_crc32 = 2034414899`, `iris_step = 0xe8352ec3`, `iris_full = 0x3d12f40c`, `max_lattice_rt_err = 0.0` |

### Stratified Quantization Precision Map (`851` Real Text Tensors)

| Tensor Group | Count | Placement | Codec / Rate | Measured Mean SQNR (`dB`) |
| :--- | :---: | :--- | :--- | ---: |
| Norms, `conv1d`, `A_log`, `dt_bias` | `353` | GPU (resident) | `FP32_RAW` (`32.0 bpw`) | `120.0000 dB` (exact) |
| `embed_tokens` (`248,320 x 5,120`) | `1` | CPU-mmap (`TokenPage`) | `MXFP8_G32` (`8.25 bpw`) | `31.5098 dB` |
| GDN decay/beta gates (`in_proj_a`, `in_proj_b`) | `96` | GPU (resident) | `MXFP8_G32` (`8.25 bpw`) | `31.5171 dB` |
| Full-attention GQA `k_proj`, `v_proj` | `32` | GPU (resident) | `E8_H64` (`4.125 bpw`) | `20.9910 dB` |
| Tiled `lm_head` (`248,320 x 5,120`, `8192`-row tiles) | `1` | GPU (resident) | `E8_H64` (`4.125 bpw`) | `20.9555 dB` |
| Full-attention `q_proj`, `o_proj` | `32` | GPU (resident) | `D4_SHIFT256_H64` (`2.125 bpw`) | `9.9928 dB` |
| GDN `in_proj_qkv`, `in_proj_z`, `out_proj` | `144` | GPU (resident) | `D4_SHIFT256_H64` (`2.125 bpw`) | `9.9911 dB` |
| Dense SwiGLU MLPs (`gate`, `up`, `down`) | `192` | GPU (resident) | `D4_SHIFT256_H64` (`2.125 bpw`) | `9.9841 dB` |

---

## **Benchmark Results & Real-Hardware Verification**

### 1. Held-Out Lean 4 Perplexity, KL Divergence & Live Pure-`Init` Lean `4.36.0` Compilation

Perplexity and top-64 KL divergence were measured on `32` chunks (`16,384` tokens from `19` complete, `sorry`-free proofs) of Apache-2.0 `project-numina/NuminaMath-LEAN` (`rev 51fa67f1f647`), strictly disjoint (`0` overlapping UUIDs recorded in `cloud_build_telemetry.json`) from the `16`-chunk (`8,192`-token, `11`-row) validation gate split and the `96`-chunk (`49,152`-token, `48`-row) LoRA distillation split. Live theorem proving evaluated `6` held-out pure-`Init` Lean 4 theorems (greedy, zero thinking tokens, no Mathlib, verified by live `lean 4.36.0` exit code `0`, lexer-stripped header and Lean kernel type-equality checks, and `#print axioms` restricted to standard Lean axioms). `cloud_build_telemetry.json` stores the verbatim `18` Blackwell `output_text` generations across the teacher, zero-shot, and final arms (the cloud container did not bundle Lean); all `18` cloud outputs and all `6` local RTX 3080 outputs reproduce `4/6 -> 2/6 -> 3/6` locally on CPU via `python3 -I -B *_verify.py audit-lean .`, which records `lean --version` directly on live verification runs.

| Configuration / Arm | Footprint (Archive / GPU Weights) | Held-Out Lean 4 NLL | `Delta NLL` vs. BF16 | Held-Out Lean 4 PPL | Top-64 KL Div | Live Lean `4.36.0` Pure-`Init` (`6` thms) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **`PrincetonPLI/Goedel-Prover-V3` (BF16 Teacher)** | `50.96 GiB` full (`50.10 GiB` text) | `1.0358` | `0.0000` | **`2.8174`** | `0.0000` | `4 / 6` (`p2`, `p3`, `p4`, `p5`) |
| `Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` Zero-Shot (`.slqw v4` only) | `7.92 GiB` / `6.70 GiB` | `1.3523` | `+0.3165` | `3.8662` | `0.3876` | `2 / 6` (`p4`, `p5`) |
| **`Goedel-Prover-V3-D4-E8-8GB-v3-mlabs + K=1 LoRA` (This Release)** | **`8.02 GiB` / `6.80 GiB`** | **`1.0595`** | **`+0.0237`** | **`2.8848`** | **`0.1549`** | **`3 / 6`** (`p2`, `p3`, `p4`, identical on `96 GiB` Blackwell & `8 GiB` RTX 3080) |

On the `3` failing pure-`Init` prompts without thinking tokens: `p1_add_comm_assoc` missed the rewrite direction (`rw [Nat.add_assoc]` instead of `← Nat.add_assoc`, matching the BF16 teacher's exact error mode); `p6_exists_even_square` recovered the exact witness `n * n` (which zero-shot had lost as `use n`), but invoked Mathlib's `use`/`ring` tactics unavailable in pure `Init` (again matching the BF16 teacher); `p5_bool_demorgan` called non-existent lemma names `Bool.and_eq`/`Bool.or_eq` inside `simp` where the BF16 teacher used `rfl`.

### 2. Live 3-Pass Cold / Warm / Thermally-Soaked `8 GiB` RTX 3080 Laptop Verification

Executed directly on an `NVIDIA GeForce RTX 3080 Laptop GPU` (`8 GiB`, `7.7087 GiB` CUDA total, `7.5438 GiB` initial free) via `*_verify.py bench-3pass` over the compiled runtime library Ampere `sm_86` CUDA kernels (verified separately at kernel build time via `ptxas -v` and `cuobjdump --dump-sass` at `<= 48` registers with `LDL=0/STL=0`; those compiler counters are not logged inside the runtime JSON). Every runtime metric below—load time, VRAM, host RSS/HWM, throughput, `3x` determinism, live Lean 4 compilation results, teardown, and `100 Hz` NVML telemetry—is recorded verbatim in `rtx3080_8gb_3pass_nvml.json` (that historical JSON predates `lean_version` capture; exact Lean `4.36.0` compilation and axiom cleanliness are re-verified from its saved `output_text` fields via `*_verify.py audit-lean .`):

| Pass / Regime | Cold Load Time | Peak VRAM (Alloc / Res) | Host RAM (`VmRSS` / `VmHWM`) | `TTFT` / Prefill | Decode Throughput | Determinism & Live Lean Verification |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **Pass 1 — Cold** (`POSIX_FADV_DONTNEED` pre-load) | `2.7805 s` | `7.1961 / 7.2402 GiB` | `1.7405 / 1.7405 GiB` (`+225` `majflt`) | `11.04 s` / `7.79 tok/s` | **`5.348 tok/s`** | Exact first-step logits SHA-256 `d9b0e2fb...` |
| **Pass 2 — Warm** (`3x` det + `6` live Lean proofs) | — | **`7.2335 / 7.3008 GiB`** | `1.6963 / 1.7420 GiB` | `10.46–12.75 s` | **`5.11–5.45 tok/s`** (`5.32` mean `3x`) | **`3x` exact tokens & logits SHA-256**; **`3/6` live Lean 4 PASS** (`0` forbidden tokens, clean axioms; `Lean 4.36.0` re-verified via `audit-lean`) |
| **Pass 3 — Thermally Soaked** (`24,519` soak bursts, `2.36 s` kernel) | — | `7.1961 / 7.3008 GiB` | `1.6381 / 1.7420 GiB` | `10.83 s` / `7.94 tok/s` | **`5.300 tok/s`** | **Exact logits SHA-256 match** with Cold & Warm |

Post-load allocated VRAM is `6.7950 GiB` (`6.8086 GiB` reserved). During the original recorded benchmark run, `close()` released all weight, LoRA, and scratch allocations except a `512 B` CUDA allocation block for `inv_freq` (`post_teardown_vram_alloc_bytes = 512` in `rtx3080_8gb_3pass_nvml.json`), and the three failing proof entries in that historical JSON retain ephemeral `/tmp/tmp*` compiler stderr prefixes; `*_verify.py` has since been updated to clear `self.inv_freq = None` inside `close()`, propagate gate failures to a non-zero exit code, record `lean --version`, and normalize ephemeral tempdir prefixes to `<tmp>/CheckProof.lean` in newly generated receipts.

### 3. Exact `8 GiB` Context-Length Memory Budgets (Live `BF16` KV vs. Analytical Packed KV)

Because `48` of the `64` layers are Gated DeltaNet with a context-independent `151.50 MiB` (`158,859,264 B`) FP32 recurrent+conv state, only the `16` full-attention layers (`4` KV heads, `head_dim=256`) scale with context length `T`. Base GPU allocation with LoRA loaded is `6.7002 GiB` (`.slqw v4`) + `0.0948 GiB` (LoRA) + `0.1480 GiB` (GDN state) = **`6.9429 GiB`**. Live short-prompt runs in `rtx3080_8gb_3pass_nvml.json` use uncompressed `BF16` KV (`65,536 B/tok`); long-context `16K–64K` figures below are exact integer analytical budgets for `NVFP4` (`4.5 bpw`, `18,432 B/tok`) and `D4_SHIFT256_H64` (`2.125 bpw`, `8,704 B/tok`) packed KV storage (pending live long-context GPU integration):

| KV Cache Mode (`16` Full-Attn Layers) | `4K` Alloc (+`280 MiB` Ctx) | `8K` Alloc (+`280 MiB` Ctx) | `16K` Alloc (+`280 MiB` Ctx) | `32K` Alloc (+`280 MiB` Ctx) | `64K` Alloc (+`280 MiB` Ctx) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`BF16` (`65,536 B/tok`, live in harness)** | `7.19 / 7.47 GiB` (**fits `7.71 GiB`**) | `7.44 / 7.72 GiB` (headless `8 GiB`) | `7.94 / 8.22 GiB` (OOM) | `8.94 / 9.22 GiB` (OOM) | `10.94 / 11.22 GiB` (OOM) |
| **`NVFP4` (`18,432 B/tok`, analytical)** | `7.01 / 7.29 GiB` | `7.08 / 7.36 GiB` | `7.22 / 7.50 GiB` (**fits `7.71 GiB`**) | `7.51 / 7.78 GiB` (headless `8 GiB`) | `8.07 / 8.34 GiB` (OOM) |
| **`D4_SHIFT256_H64` (`8,704 B/tok`, analytical)** | `6.98 / 7.25 GiB` | `7.01 / 7.28 GiB` | `7.08 / 7.35 GiB` | **`7.21 / 7.48 GiB`** (**fits `7.71 GiB`**) | `7.47 / 7.75 GiB` (headless `8 GiB`) |

---

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** (the single-node Blackwell Server Edition cloud generation row shares the same uncontrolled telemetry schema, tagged `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED` across `rtx3080_8gb_3pass_nvml.json` and `cloud_build_telemetry.json`; logged live via `100 Hz` NVML polling):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | NVML Samples & Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `NVIDIA GeForce RTX 3080 Laptop GPU` (`8 GiB`) | Pass 1 Cold (`48` gen tok, `22.66 s` incl. `2.78 s` load) | `67.54 W` | `31.89 J/tok` | `0.0314 tok/J` | `0.4252 Wh` | `75.0 °C` (`69.9 °C` mean) | `2,229` @ `98.36 Hz`, `0` read errs, `mask=0x404` (`unknown_bits=1024`), `UNCONTROLLED_LAPTOP_NOT_CLAIMED` |
| `NVIDIA GeForce RTX 3080 Laptop GPU` (`8 GiB`) | Pass 2 Warm (`439` gen tok across `3x` det + `6` Lean proofs, `184.58 s`) | `77.19 W` | `32.45 J/tok` | `0.0308 tok/J` | `3.9576 Wh` | `80.0 °C` (`76.5 °C` mean) | `18,216` @ `98.69 Hz`, `0` read errs, `mask=0x404` (`unknown_bits=1024`), `UNCONTROLLED_LAPTOP_NOT_CLAIMED` |
| `NVIDIA GeForce RTX 3080 Laptop GPU` (`8 GiB`) | Pass 3 Soaked (`15 s` soak + `48` gen tok, `34.70 s` total window) | `66.73 W` | `48.24 J/tok` *(incl. soak)* | `0.0207 tok/J` | `0.6432 Wh` | `76.0 °C` (`73.8 °C` mean) | `3,426` @ `98.72 Hz`, `0` read errs, `mask=0x404` (`unknown_bits=1024`), `UNCONTROLLED_LAPTOP_NOT_CLAIMED` |
| `NVIDIA RTX PRO 6000 Blackwell Server Edition` (`96 GiB`) | Cloud post-LoRA generation (`343` gen tok across `6` Lean proofs, `24.34 s`, BF16 dequantized weights) | `257.70 W` | `18.29 J/tok` | `0.0547 tok/J` | `1.7424 Wh` | `53.0 °C` (`43.7 °C` mean) | `2,403` @ `98.72 Hz`, `0` read errs, `mask=0x400` (`unknown_bits=1024`), `UNCONTROLLED_LAPTOP_NOT_CLAIMED` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

---

## **Getting Started**

Download the full repository (including root `config.json`, `*.slqw`, `lora_k1_recovery.safetensors`, tokenizer assets, verification receipts, `*_verify.py`, and `SHA256SUMS`) and verify every checksum offline before executing:

```bash
hf download ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs --local-dir ./Goedel-Prover-V3-D4-E8-8GB-v3-mlabs
cd ./Goedel-Prover-V3-D4-E8-8GB-v3-mlabs
sha256sum -c SHA256SUMS
python3 -I -B *_verify.py verify .
python3 -I -B *_verify.py selftest
python3 -I -B *_verify.py audit-lean .
```

### Run it on an 8 GiB GPU

Live GPU inference uses `*_verify.py` from this repository plus the CUDA kernel library. The kernel source is public in [Moissanite-Labs/vertical](https://github.com/Moissanite-Labs/vertical). Build the library once:

```bash
git clone https://github.com/Moissanite-Labs/vertical
cd vertical
make lib
cd ..
```

`make lib` builds the shared runtime library under `build/` (C11 AVX2 plus CUDA `sm_86` when `nvcc` is available). Then generate a proof from the model folder, with `torch`, `tokenizers`, and `safetensors` installed:

```bash
cd ./Goedel-Prover-V3-D4-E8-8GB-v3-mlabs
PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
python3 -B *_verify.py generate . \
  --theorem "theorem add_zero_right (n : Nat) : n + 0 = n := by" \
  --max-new-tokens 128
```

The full 3-pass Cold / Warm / Thermally-Soaked benchmark with NVML telemetry and live Lean 4 checks runs the same way:

```bash
PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
python3 -B *_verify.py bench-3pass . \
  --out-json ./local_3pass_nvml.json
```


---

## **Included Files & Receipts**

| File | Description |
| :--- | :--- |
| `*.slqw` | Verified `7.9215 GiB` `.slqw v4` archive (`851` text tensors, `333` dead ViT tensors stripped, `0.0` lattice round-trip error) |
| `lora_k1_recovery.safetensors` | `97.07 MiB` rank-16 BF16 KL-distillation recovery sidecar trained on disjoint Apache-2.0 `NuminaMath-LEAN` proofs |
| `config.json`, `generation_config.json` | Root `Qwen3_5ForConditionalGeneration` metadata (`language_model_only: true`, unused ViT/MTP fields stripped) plus `.slqw v4` codec descriptor |
| `tokenizer.json`, `tokenizer_config.json`, `chat_template.jinja`, `vocab.json`, `merges.txt` | Exact `248,320`-token upstream `PrincetonPLI/Goedel-Prover-V3@a3c768ef` tokenizer assets |
| `*_verify.py` | Pure-stdlib `.slqw v4` / `SHA256SUMS` verifier, CPU fail-closed self-test & Lean 4 receipt replay auditor, `8 GiB` CUDA runtime wrapper, and 3-pass NVML harness |
| `STAGE1_VERDICT.json` | Archive checksums, per-group SQNR, IRIS fingerprints, and held-out teacher vs. zero-shot vs. LoRA NLL/PPL summary |
| `cloud_build_telemetry.json` | Complete Blackwell cloud build telemetry, 4-family gauge invariance metrics, disjoint split provenance, and all `18` generated Lean proofs |
| `rtx3080_8gb_3pass_nvml.json` | Verbatim live `8 GiB` RTX 3080 Laptop 3-pass Cold / Warm / Soaked VRAM, host RSS, `3x` determinism, `100 Hz` NVML, and live Lean 4 compilati

on receipt (`Lean 4.36.0` re-verified via `audit-lean`) |
| `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `SHA256SUMS` | Apache-2.0 license text, upstream attribution notice, and complete SHA-256 manifest |

---

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Lattice Quantization Core** | **Moissanite Quant** | `D4_SHIFT256_H64`, `E8_H64`, Hadamard preconditioning, and gauge-invariant quantization theory | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **`.slqw v4` Format & Codecs** | **Moissanite Qwen** | Reference `.slqw v4` container specification, gauge-invariant diagonal equilibration (`PostTrain-KN`, public algorithm in `Moissanite-Labs/qwen`), and `K=1` LoRA recovery pipeline | [`Moissanite-Labs/qwen`](https://github.com/Moissanite-Labs/qwen) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` CUDA/PTX and AVX2/AVX-512 quantized linear & reduction kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **CPU-mmap Embeddings** | **TokenPage** | Zero-copy CPU-mmap `embed_tokens` residency layout (`0 GiB` GPU VRAM for `248K` vocab) | [`Moissanite-Labs/tokenpage`](https://github.com/Moissanite-Labs/tokenpage) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, secret/leak scanning, and Lean 4 anti-bypass verification | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Upstream Prover & Harness** | **Goedel-Prover-V3** | Original `27.36B` BF16 checkpoint (`PrincetonPLI/Goedel-Prover-V3`) and `mini-Lean-agent` harness | [`princeton-pli/Goedel-Prover-V3`](https://github.com/princeton-pli/Goedel-Prover-V3) |

---

## **Usage, Scope & Honest Limitations**

* **Intended Usage:** Local `8 GiB` GPU research evaluation, memory-envelope reproduction, and standalone Lean 4 tactic/proof drafting verified against a real Lean 4 compiler (`lean` / `lake build`).
* **Evaluation Scope vs. Full Agent Benchmarks:** Upstream `PrincetonPLI/Goedel-Prover-V3` achieves its reported PutnamBench / FATE-H / ArXivLean results inside an interactive `bash` + Mathlib `v4.34.0` agent loop spending `2M–8M` tokens per problem with `180K` context compaction. This release has been verified on `16,384` held-out `NuminaMath-LEAN` tokens (`+0.0237` NLL vs. BF16) and `6` one-shot pure-`Init` Lean `4.36.0` proofs (`3/6` vs. `4/6` BF16 teacher, zero thinking, no Mathlib); full multi-turn PutnamBench / FATE-H agent parity has not been run yet and cannot fit native `180K` context on `8 GiB` without lowering compaction to `<= 32K–64K` with packed KV or host-paging KV.
* **Runtime Dependency for Fast `sm_86` Execution:** Offline integrity verification (`*_verify.py verify .`) requires only Python stdlib, whereas live `5.3 tok/s` `8 GiB` execution calls the compiled C11/CUDA `.slqw v4` kernel shared library (the runtime library, currently private pending audit sign-off before public release).
* **License Inheritance & Clean Provenance:** Licensed under **Apache License 2.0**, inherited from `PrincetonPLI/Goedel-Prover-V3` (base `Qwen/Qwen3.8-27B`). All `K=1` LoRA distillation and held-out perplexity data came strictly from Apache-2.0 `project-numina/NuminaMath-LEAN`; the CC BY-SA 4.0 `PrincetonPLI/Goedel-Prover-V3-train` dataset was not used. See `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`.

## **Citation**

```bibtex
@misc{moissanitelabs2026goedelv3,
  title={Goedel-Prover-V3-D4-E8-8GB-v3-mlabs: Running the 26.9B Text Core of Goedel-Prover-V3 on an 8 GiB Laptop GPU via Stratified D4/E8 Lattice Quantization and Apache-2.0 K=1 LoRA Recovery},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs}}
}
```
