# W18-HF-ROADMAP — 62-Model Download-Driver Forensics & Top-5 Drop-In Consumer HF Flagship Roadmap

**Date:** 2026-12-20 · **Operator:** `opencode/subq-savant-1.4-free` · **Campaign:** `LPI-224` (Consumer Value & Drop-In Compatibility Gate)
**Mode:** 100% read-only. Nothing was uploaded, moved, renamed, deleted or edited on the Hugging Face Hub or GitHub.
**Sources:** `HF_67_CARD_CLEANUP_AND_VALUE_AUDIT_W18R3.md`, `RENAME_EXECUTION_LOG_W18R2.json`, `REPORT_W18GAP1_UNCAPTURED_AND_HF_BLUEPRINT.md`, `W18R3_CARDS_SNAPSHOT.json`.

---

## 0. Method, exactness and conventions

- **Downloads** are the live cumulative Hub counters captured per repo in `RENAME_EXECUTION_LOG_W18R2.json` (`post_downloads`). The 62 model repos sum to **23,060** downloads. The 67-repo total quoted in the W18 brief is **23,504**; the difference (444) is the 4 datasets plus 1 space. Both numbers are correct for their scopes; this report uses **23,060** as the model denominator.
- **Sizes** are exact sums of the Hub sibling file listings in `W18R3_CARDS_SNAPSHOT.json` (fetched 2026-12-21T01:40:13Z), not the rounded card figures. The 62 models sum to **434,792,054,507 B = 434.792 GB**. The audit's rounded per-repo GB values agree with the exact sums to within **0.0005 GB**.
- **Classes** (`DROP_IN_STANDARD`, `CUSTOM_LOADER_WITH_GAIN`, `POINTLESS_CUSTOM_OR_OVERSIZED`) are the W18-R3B verdicts from the LPI-224 rubric.
- **Downloads-per-GB** = download counter ÷ download size in GB. It measures attention per byte shipped, not quality.
- The fleet count is 62 models; all 62 appear in all three sources with no missing or extra IDs.

---

## 1. Download-driver forensics

### 1.1 Fleet concentration

| Statistic | Value |
|---|---:|
| Models | 62 |
| Total downloads | 23,060 |
| Total bytes | 434.792 GB |
| Mean downloads/model | 371.9 |
| Median downloads/model | 160.5 |
| Top-5 share | 5,626 = **24.40%** |
| Top-10 share | 9,654 = **41.86%** |
| Top-20 share | 16,818 = **72.93%** |

Demand is concentrated but not winner-take-all: the top 20 of 62 models take 73% of downloads, and the remaining 42 share the other 27%.

### 1.2 Format groups

| Format group | Models | Downloads | Share | Bytes (GB) | DL/GB |
|---|---:|---:|---:|---:|---:|
| Custom loader / runtime (`.slqw`, `.slqi`, `.slgb`, custom safetensors, INT8, dyadic) | 47 | 17,483 | 75.82% | 377.413 | 46.3 |
| Stock transformers safetensors | 8 | 3,090 | 13.40% | 3.103 | 995.8 |
| Stock PyTorch (`.pt` / safetensors, no custom runtime) | 3 | 1,232 | 5.34% | 0.078 | 15,794.9 |
| GGUF | 1 | 1,128 | 4.89% | 52.741 | 21.4 |
| Stock PEFT LoRA | 3 | 127 | 0.55% | 1.456 | 87.2 |
| **vLLM / GPTQ / AWQ / compressed-tensors** | **0** | **0** | **0%** | **0** | **—** |
| **MLX** | **0** | **0** | **0%** | **0** | **—** |

Two empty rows are the point: the fleet has **zero** standard-format vLLM/GPTQ/AWQ/compressed-tensors releases and **zero** MLX releases. Every compressed artifact above the micro-model scale is custom-runtime, and the only GGUF is the oversized F16 evaluation file.

### 1.3 Class forensics (the LPI-224 question)

| Class | Models | Downloads | Share | Bytes (GB) | Byte share | DL/GB |
|---|---:|---:|---:|---:|---:|---:|
| `DROP_IN_STANDARD` | 14 | 4,449 | **19.29%** | 4.638 | **1.07%** | **959.3** |
| `CUSTOM_LOADER_WITH_GAIN` | 46 | 17,483 | **75.82%** | 360.659 | **82.95%** | **48.5** |
| `POINTLESS_CUSTOM_OR_OVERSIZED` | 2 | 1,128 | **4.89%** | 69.496 | **15.98%** | **16.2** |

**Exact ratios:** drop-in earns **19.8×** the downloads per GB of custom-with-gain, and **59.1×** the downloads per GB of pointless/oversized. Drop-in is 22.6% of the models but 1.07% of the bytes and 19.29% of the downloads; the two flagged repos alone are 15.98% of the bytes for 4.89% of the downloads. The 52.741 GB F16 GGUF is the third most downloaded artifact in the fleet, while the 16.755 GB Dynadic Glimmer has zero downloads.

### 1.4 Size-band forensics

| Size band | Models | Downloads | Bytes (GB) | DL/GB |
|---|---:|---:|---:|---:|
| < 1 GB | 26 | 7,212 | 7.85 | 918.7 |
| 1–5 GB | 14 | 8,297 | 32.70 | 253.7 |
| 5–10 GB | 10 | 3,073 | 79.77 | 38.5 |
| 10–20 GB | 8 | 3,134 | 113.94 | 27.5 |
| 20–100 GB | 4 | 1,344 | 200.54 | 6.7 |

- **41.9% of models are under 1 GB and earn 31.3% of downloads on 1.8% of bytes.**
- **4 repos over 20 GB hold 46.1% of all bytes for 5.8% of downloads.** They are `Qwen4-35B-A3B-Joint1b46-NVFP4` (69.9 GB, 66), `Gemma-3-27B-it F16 GGUF` (52.7 GB, 1,128), `Qwen4-35B-A3B-OnlineFWHT` (46.4 GB, 53) and `Goedel-Prover-V3-SelectiveGDN` (31.5 GB, 97).
- **Spearman rank correlation between size and downloads is +0.158** — essentially uncorrelated. Size neither attracts nor repels on its own; what matters is whether the artifact runs. The per-GB curve is the real signal: it falls by two orders of magnitude from the sub-GB models to the 20 GB+ models.

### 1.5 Full ranking of all 62 models by live downloads

Format: `G` = GGUF, `S` = stock transformers/PEFT/PyTorch, `C` = custom loader/runtime. Class: `D` = DROP_IN_STANDARD, `K` = CUSTOM_LOADER_WITH_GAIN, `P` = POINTLESS_CUSTOM_OR_OVERSIZED.

| # | Downloads | GB | Cls | Fmt | Repository |
|---:|---:|---:|:--:|:--:|---|
| 1 | 1379 | 8.631 | K | C | `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` |
| 2 | 1222 | 14.245 | K | C | `ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs` |
| 3 | 1128 | 52.741 | P | G | `ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` |
| 4 | 965 | 15.775 | K | C | `ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs` |
| 5 | 932 | 6.740 | K | C | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs` |
| 6 | 896 | 2.127 | K | C | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs` |
| 7 | 828 | 2.452 | K | C | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-p0375-4.5bpw-mlabs` |
| 8 | 788 | 1.371 | K | C | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs` |
| 9 | 768 | 1.000 | D | S | `ahrazzle/Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs` |
| 10 | 748 | 0.312 | K | C | `ahrazzle/SmolLM2-360M-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs` |
| 11 | 736 | 1.000 | D | S | `ahrazzle/Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs` |
| 12 | 734 | 1.000 | D | S | `ahrazzle/Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs` |
| 13 | 723 | 2.429 | K | C | `ahrazzle/Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs` |
| 14 | 722 | 0.311 | K | C | `ahrazzle/SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs` |
| 15 | 720 | 2.126 | K | C | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs` |
| 16 | 717 | 1.991 | K | C | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-3.0bpw-mlabs` |
| 17 | 716 | 1.329 | K | C | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs` |
| 18 | 703 | 0.519 | K | C | `ahrazzle/Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs` |
| 19 | 699 | 1.331 | K | C | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs` |
| 20 | 694 | 2.452 | K | C | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-4.5bpw-mlabs` |
| 21 | 686 | 2.451 | K | C | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-Sqrt-4.5bpw-mlabs` |
| 22 | 525 | 0.060 | D | S | `ahrazzle/Holosphere-v2-CayleySU2-15M-mlabs` |
| 23 | 441 | 2.127 | K | C | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs` |
| 24 | 409 | 12.094 | K | C | `ahrazzle/Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs` |
| 25 | 363 | 0.009 | D | S | `ahrazzle/Holosphere-v4-Monarch2-sm86-15M-mlabs` |
| 26 | 344 | 0.009 | D | S | `ahrazzle/Holosphere-v3-Unified-sm86-15M-mlabs` |
| 27 | 341 | 0.019 | D | S | `ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs` |
| 28 | 308 | 12.094 | K | C | `ahrazzle/Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs` |
| 29 | 253 | 0.019 | D | S | `ahrazzle/Holosphere-v6-Quaternion-Cayley-SECDED-mlabs` |
| 30 | 244 | 3.075 | K | C | `ahrazzle/Gemma-4-E4B-it-Hadamard-SECDED-KVCompression-v3-mlabs` |
| 31 | 187 | 0.924 | K | C | `ahrazzle/Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs` |
| 32 | 134 | 15.688 | K | C | `ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs` |
| 33 | 133 | 8.770 | K | C | `ahrazzle/Muse-Glimmer-30B-SLQW-v5-8GB-mlabs` |
| 34 | 132 | 0.001 | D | S | `ahrazzle/Caelis-v1-CayleyMenger-mlabs` |
| 35 | 122 | 7.775 | K | C | `ahrazzle/Gemma-4-31B-it-SLQW-v5-8GB-mlabs` |
| 36 | 122 | 8.828 | K | C | `ahrazzle/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs` |
| 37 | 108 | 7.469 | K | C | `ahrazzle/Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs` |
| 38 | 97 | 31.494 | K | C | `ahrazzle/Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs` |
| 39 | 93 | 3.752 | K | C | `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs` |
| 40 | 82 | 7.994 | K | C | `ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs` |
| 41 | 73 | 6.304 | K | C | `ahrazzle/gpt-oss-20b-SLQW-v5-8GB-mlabs` |
| 42 | 72 | 0.064 | D | S | `ahrazzle/Hone-0-v2-600Cell-Muon-125M-mlabs` |
| 43 | 71 | 0.213 | K | C | `ahrazzle/Hone-X-v3-50M-Byte-mlabs` |
| 44 | 66 | 69.908 | K | C | `ahrazzle/Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs` |
| 45 | 65 | 0.412 | D | S | `ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs` |
| 46 | 64 | 8.631 | K | C | `ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` |
| 47 | 58 | 8.631 | K | C | `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` |
| 48 | 57 | 0.522 | D | S | `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs` |
| 49 | 54 | 0.001 | D | S | `ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs` |
| 50 | 53 | 0.000 | K | C | `ahrazzle/Aletheia-LeanTriage-INT8-mlabs` |
| 51 | 53 | 46.394 | K | C | `ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs` |
| 52 | 52 | 0.000 | K | C | `ahrazzle/Aletheia-HarnessOracle-INT8-mlabs` |
| 53 | 52 | 3.687 | K | C | `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs` |
| 54 | 51 | 0.001 | K | C | `ahrazzle/Aletheia-VacuityRadar-INT8-mlabs` |
| 55 | 49 | 15.699 | K | C | `ahrazzle/Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs` |
| 56 | 47 | 0.001 | K | C | `ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs` |
| 57 | 47 | 11.588 | K | C | `ahrazzle/Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs` |
| 58 | 46 | 0.000 | K | C | `ahrazzle/Aletheia-HomingCX-INT8-mlabs` |
| 59 | 43 | 0.001 | K | C | `ahrazzle/Aletheia-SteelmanLens-INT8-mlabs` |
| 60 | 40 | 0.924 | K | C | `ahrazzle/Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs` |
| 61 | 5 | 0.522 | D | S | `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs` |
| 62 | 0 | 16.755 | P | C | `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` |

### 1.6 What the downloads actually say

1. **People download what runs, and they download small.** The top 21 are all ≤ 14.25 GB, 17 of 21 are ≤ 8.63 GB, and the sub-1 GB band alone is 31% of downloads. The 20 GB+ band earns 6.7 downloads per GB.
2. **The F16 GGUF is a live trap, not a dead artifact.** Rank 3 with 1,128 downloads at 52.741 GB. Replacing it with a real ~15–16 GB bit-packed file is the single highest-certainty fix in the fleet: the demand is already demonstrated, and the file currently costs each downloader 4× the bytes for no consumer capability.
3. **The Glimmer dyadic release has zero downloads.** 16.755 GB of custom, BF16-expanding checkpoint with an 80.37 GB measured runtime. This is the clearest download-driver evidence in the fleet: a consumer-sized download with a datacenter-sized runtime earns nothing.
4. **Custom-runtime downloads are not zero.** 75.8% of downloads go to the 46 custom-with-gain models, mostly the small Qwen2.5/SmolLM2/Gemma-4/Holosphere artifacts. The custom penalty is real but it is a per-GB penalty (48.5 vs 959.3), not a total rejection.
5. **The 30B+ flagship engines are in the tail.** Every `.slqw` 30–35B repo has ≤ 134 downloads. The 8 GB engine is impressive engineering with a small audience, which is exactly the case for also shipping a drop-in file.

---

## 2. The 46 `CUSTOM_LOADER_WITH_GAIN` models: KEEP / UPGRADE / CONSOLIDATE

### 2.1 Rubric (applied once per repo, no repo in two buckets)

- **`UPGRADE_TO_DROP_IN`** — the upstream base is a mainstream consumer model with a stock runtime path, the repo has real demand (≥ 100 downloads, or the base is explicitly named in the LPI-224 brief), and the verified Moissanite gain is quantization/gauge-level so it survives inside standard GGUF / compressed-tensors / MLX tensors.
- **`KEEP_RESEARCH_BENCHMARK`** — documented measured win and a realistic footprint, but not an upgrade: the custom runtime *is* the win (8 GB engine for a ≥ 20B model, bare-metal sm86 kernels, sub-MiB CPU INT8), or the repo is the definitive research checkpoint / highest-download artifact of its family, or it is an ablation record whose drop-in sibling is already being upgraded.
- **`CANDIDATE_ARCHIVE_OR_CONSOLIDATE`** — low demand (< 100) **and** redundant with a stronger sibling on the same base (vN / ablation / superseded intermediate), i.e. clutter for PI review. Nothing is archived here.

Result: **KEEP 28 · UPGRADE 12 · CONSOLIDATE 6** (46 total; downloads 10,298 / 6,875 / 310).

### 2.2 `UPGRADE_TO_DROP_IN` (12)

| Downloads | Current GB | Base / family | Standard target | Why upgrade |
|---:|---:|---|---|---|
| 1222 | 14.245 | Inkling-2-Mini | GGUF + transformers | Highest true-base demand in the fleet; 6.11 GiB peak with expert cache proves a 16 GB consumer envelope. Conditional on an upstream llama.cpp architecture port. |
| 965 | 15.775 | Qwen4-35B-A3B | GGUF + vLLM compressed-tensors | Flagship MoE at 7.16 GiB VRAM; a stock Q4 (~17.5 GB) fits 24 GB and reaches every Qwen user. |
| 932 | 6.740 | Gemma-4-E2B-it | GGUF + MLX | Highest-download Gemma-4 repo, already HF-transformers format; 4.38 GiB runtime fits 8 GB stock. |
| 828 | 2.452 | Qwen2.5-3B | GGUF + MLX | Best of the five Qwen2.5-3B ablations; 3B Q4 is an 8 GB no-brainer. |
| 788 | 1.371 | Qwen2.5-1.5B | GGUF + MLX | Best of the Qwen2.5-1.5B family; 8 GB tier. |
| 748 | 0.312 | SmolLM2-360M | GGUF | Cheapest build in the fleet; sub-GB Q4 runs on anything. |
| 703 | 0.519 | Qwen2.5-0.5B | GGUF | 0.5B Q4 is a phone/laptop artifact. |
| 244 | 3.075 | Gemma-4-E4B-it | GGUF + MLX | KV-compression variant with a real 8 GB runtime; stock GGUF reaches the whole Gemma-4 edge audience. |
| 133 | 8.770 | Muse-Glimmer-30B | GGUF | 8 GB engine variant; a stock 24 GB Q4 is the broad-audience complement to the Glimmer-1.5 fix. |
| 122 | 7.775 | Gemma-4-31B-it | GGUF | 31B at an aggressive ~1.9 bpw; the honest 24 GB Q4 path is what consumers can actually trust. |
| 108 | 7.469 | Devstral-Small-2-24B | GGUF + MLX | 24B coding agent at 16 GB with Q3/IQ4 is a high-value developer artifact. |
| 82 | 7.994 | Qwen3.5-9B | GGUF + MLX | 9B at 8 GB; mainstream Qwen architecture guarantees stock support. |

### 2.3 `KEEP_RESEARCH_BENCHMARK` (28)

| Downloads | Current GB | Repo | Why keep |
|---:|---:|---|---|
| 1379 | 8.631 | Goedel-Prover-V3-D4-E8-8GB-v3 | Highest-download artifact; 8 GB engine for a prover model; the runtime is the win. |
| 896 | 2.127 | Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native | Bare-metal sm86 engine research; the stock E2B path is handled by the upgrade above. |
| 723 | 2.429 | Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw | Ablation record; drop-in sibling is the p0375 upgrade. |
| 722 | 0.311 | SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw | Ablation record; QuadSnake sibling is the upgrade. |
| 720 | 2.126 | Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2 | Definitive v2 bare-metal engine. |
| 717 | 1.991 | Qwen2.5-3B-A16-BlockH4-QuadSnake-3.0bpw | 3-bit ablation record. |
| 716 | 1.329 | Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw | Down-projection ablation record. |
| 699 | 1.331 | Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw | Shared-norm ablation record. |
| 694 | 2.452 | Qwen2.5-3B-A16-BlockH4-QuadSnake-4.5bpw | QuadSnake vs QuadLPT comparison. |
| 686 | 2.451 | Qwen2.5-3B-A16-BlockH4-QuadLPT-Sqrt-4.5bpw | Sqrt-scaling ablation record. |
| 441 | 2.127 | Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1 | v1 engine kept for reproducibility (not near-zero). |
| 409 | 12.094 | Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1 | 6.18 GiB runtime AVX-512 engine; kernel-only win. |
| 308 | 12.094 | Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2 | 6.12 GiB runtime KVQuant engine; twin of the AVX512 repo. |
| 187 | 0.924 | Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED | Distinct instruct/SECDED variant. |
| 134 | 15.688 | Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro | 8 GB engine v5; the 4PLE sibling is the upgrade. |
| 122 | 8.828 | NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB | 8 GB engine; upstream already distributes standard GGUFs, ours is the memory trick. |
| 97 | 31.494 | Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4 | 32 GB-class research checkpoint with documented backbone win. |
| 93 | 3.752 | Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit | Refined variant; 3.47 GiB vs 7.83 GiB BF16. |
| 73 | 6.304 | gpt-oss-20b-SLQW-v5-8GB | 8 GB engine; official GGUF already exists upstream. |
| 71 | 0.213 | Hone-X-v3-50M-Byte | 50M byte-model architecture research. |
| 66 | 69.908 | Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard | 32 GB-class NVFP4 research; 26.95 GiB GPU + 41 GB CPU PLE. |
| 53 | 0.000 | Aletheia-LeanTriage-INT8 | Sub-MiB CPU specialist; distinct function. |
| 53 | 46.394 | Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit | 23.53 GiB fits a 24 GB card; already a usable research artifact. |
| 52 | 0.000 | Aletheia-HarnessOracle-INT8 | Sub-MiB CPU specialist. |
| 51 | 0.001 | Aletheia-VacuityRadar-INT8 | Sub-MiB CPU specialist. |
| 47 | 0.001 | Aletheia-OperatorFingerprint-INT8 | Sub-MiB CPU specialist. |
| 46 | 0.000 | Aletheia-HomingCX-INT8 | Sub-MiB CPU specialist. |
| 43 | 0.001 | Aletheia-SteelmanLens-INT8 | Sub-MiB CPU specialist. |

### 2.4 `CANDIDATE_ARCHIVE_OR_CONSOLIDATE` (6, for PI decision only)

| Downloads | Current GB | Repo | Redundancy |
|---:|---:|---|---|
| 64 | 8.631 | Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2 | Superseded by the 1,379-download v3 flagship; v3.2 is a 4.6% tail. |
| 58 | 8.631 | Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1 | Superseded by v3; same 8.631 GB archive class. |
| 52 | 3.687 | Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit | Un-refined sibling of the 93-download REMProjection-SchmittGuard variant. |
| 49 | 15.699 | Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit | Lowest-demand Gemma-4 artifact; the family's drop-in roadmap covers the base. |
| 47 | 11.588 | Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw | Superseded on the same base by the 244-download KVCompression-v3. |
| 40 | 0.924 | Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard | Lowest in its family; the 187-download SloaneHadamard-MXFP8-SECDED covers the instruct slot. |

No repo is deleted or moved. This is a list for PI sign-off.

### 2.5 Canonical split (full repo IDs, 12 / 28 / 6)

The tables above abbreviate the owner (`ahrazzle/`) and the `-mlabs` suffix. This block is the canonical machine-readable partition, sorted by downloads within each bucket: `UPGRADE_TO_DROP_IN` 6,875 downloads, `KEEP_RESEARCH_BENCHMARK` 10,298, `CANDIDATE_ARCHIVE_OR_CONSOLIDATE` 310.

```json
{
  "UPGRADE_TO_DROP_IN": [
    "ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs",
    "ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs",
    "ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs",
    "ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-p0375-4.5bpw-mlabs",
    "ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs",
    "ahrazzle/SmolLM2-360M-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs",
    "ahrazzle/Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs",
    "ahrazzle/Gemma-4-E4B-it-Hadamard-SECDED-KVCompression-v3-mlabs",
    "ahrazzle/Muse-Glimmer-30B-SLQW-v5-8GB-mlabs",
    "ahrazzle/Gemma-4-31B-it-SLQW-v5-8GB-mlabs",
    "ahrazzle/Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs",
    "ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs"
  ],
  "KEEP_RESEARCH_BENCHMARK": [
    "ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs",
    "ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs",
    "ahrazzle/Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs",
    "ahrazzle/SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs",
    "ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs",
    "ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-3.0bpw-mlabs",
    "ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs",
    "ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs",
    "ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-4.5bpw-mlabs",
    "ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-Sqrt-4.5bpw-mlabs",
    "ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs",
    "ahrazzle/Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs",
    "ahrazzle/Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs",
    "ahrazzle/Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs",
    "ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs",
    "ahrazzle/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs",
    "ahrazzle/Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs",
    "ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs",
    "ahrazzle/gpt-oss-20b-SLQW-v5-8GB-mlabs",
    "ahrazzle/Hone-X-v3-50M-Byte-mlabs",
    "ahrazzle/Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs",
    "ahrazzle/Aletheia-LeanTriage-INT8-mlabs",
    "ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs",
    "ahrazzle/Aletheia-HarnessOracle-INT8-mlabs",
    "ahrazzle/Aletheia-VacuityRadar-INT8-mlabs",
    "ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs",
    "ahrazzle/Aletheia-HomingCX-INT8-mlabs",
    "ahrazzle/Aletheia-SteelmanLens-INT8-mlabs"
  ],
  "CANDIDATE_ARCHIVE_OR_CONSOLIDATE": [
    "ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs",
    "ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs",
    "ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs",
    "ahrazzle/Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs",
    "ahrazzle/Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs",
    "ahrazzle/Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs"
  ]
}
```

### 2.6 What the split means

- **UPGRADE is where the verified science can meet the consumer.** The 12 upgrade repos carry 6,875 downloads today; a stock-format release on the same bases reaches an audience orders of magnitude larger than the custom runtime can.
- **KEEP is not a demotion.** It contains the highest-download repo (Goedel v3, 1,379), the only truly irreplaceable 8 GB engines, the bare-metal kernel line, the ablation records, and the sub-MiB CPU specialists. Their custom runtime is the product.
- **CONSOLIDATE is small and reversible.** Six repos, 310 downloads total, 0.5% of the fleet's downloads, listed for a PI decision. Nothing is mutated.

---

## 3. Top-5 drop-in consumer HF flagship roadmap

### 3.0 Ranking method

Candidates are ranked on four explicit factors, each scored 1–5 and weighted: **demand** (live downloads of the best repo on the base, 40%), **reach** (how many of the 8/16/24 GB tiers the base can serve in a stock format, 30%), **transfer** (how much of the Moissanite win survives without custom kernels, 20%), **cost** (build+eval H200-hours, 10%). Two slots are mandated by LPI-224 (`Muse-Glimmer-1.5-30B`, `Gemma-3-27B-it`) regardless of score. Ties break toward the cheaper build.

| Rank | Flagship | Demand | Reach | Transfer | Cost | Score |
|---:|---|---:|---:|---:|---:|---:|
| 1 | Gemma-3-27B-it real GGUF *(mandated)* | 5 | 3 | 5 | 3 | 4.4 |
| 2 | Muse-Glimmer-1.5-30B GGUF/MLX *(mandated)* | 1 | 5 | 5 | 3 | 3.6 |
| 3 | Qwen4-35B-A3B GGUF/vLLM | 5 | 3 | 4 | 2 | 3.9 |
| 4 | Gemma-4-E2B-it GGUF/MLX | 5 | 3 | 5 | 5 | 4.5 |
| 5 | Devstral-Small-2-24B GGUF/MLX | 2 | 3 | 5 | 3 | 3.0 |

Next wave (outside Top-5): `Qwen3.5-9B` (8 GB, cheapest mainstream tier), `Inkling-2-Mini` (highest demand but needs an upstream architecture port), `Qwen2.5-3B/1.5B/0.5B` and `SmolLM2-360M` (micro-model volume).

> **Ranking note.** Gemma-4-E2B scores highest on the formula but is placed 4th because the two mandated fixes and the 35B MoE flagship carry more strategic value per release; the formula is a guide, not an oracle. If the PI wants pure ROI, swap #4 and #5.

### 3.1 Flagship 1 — `Gemma-3-27B-it` real bit-packed GGUF (replace the 52.741 GB F16)

**Problem being fixed.** `ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` is a single F16 GGUF: 52.741 GB on disk for a 4.5018-bpw *modelled* codebook, 27.0B total params (25.6B quantized linears, 808 tensors), requiring ≥ 64 GB RAM. The card itself says the bit-packed equivalent is ~14.82 GiB. Its measured quality is real: WikiText KL `0.017873 ± 0.000603` vs `0.031029 ± 0.001252` for the matched `Q4_K_M` control (42.4% lower, ratio 0.576).

- **Exact stock runtimes:** `llama.cpp` (`llama-cli`/`llama-server`), Ollama, LM Studio. No Moissanite code.
- **Consumer tiers and weight targets:**
  - **24 GB (primary):** Q4_K_M-class ≈ 16.4 GB weights (4.85 bpw) + KV/activations. The tier gate is measured peak ≤ 21.6 GB (90%) at 8k context.
  - **16 GB:** Q3_K_M/IQ3-class ≈ 13.2 GB weights (3.9 bpw) + KV. Peak ≤ 14.4 GB at 4k context.
  - **8 GB:** not offered. Q2_K-class is ≈ 9.9 GB before KV, which cannot fit; do not claim it.
- **Moissanite optimization inside standard GGUF:** the same A16/BG128 codebook packed into stock K-quant/IQ blocks; `imatrix` from PC-WSC Hessian importance with Wilkinson `a=0.01` damping; pure-`Fraction` Pareto-Lagrangian per-tensor allocation; extended 0.35–1.00 clipping grid on the last-layer `W_down`; exact `G1`/`G2`/`D_v` gauge folds baked into ordinary tensors; `k_proj`/`v_proj` pinned BF16.
- **Falsifiable gate (matched bytes, ±0.5%, SHA-256 recorded):** baseline is stock `llama-quantize` Q4_K_M at the same size. Mean KL ratio `ours/Q4_K_M ≤ 0.80` with 95% paired-bootstrap upper bound < 0.90 — the prior codebook measured **0.576**, so the target is ≤ 0.60. No more than 1 pp loss on GSM8K-200, MATH-500, HumanEval+ 164 vs baseline; decode tok/s ≥ 0.95× baseline; peak VRAM/RAM reported. Held-out panel: WikiText-2 32,768 tokens, 8,192 Python tokens, 12 reasoning prompts.
- **Compute/time:** calibration 1M tokens on 1× H200 1–1.5 h ($5–8) or M1 Max 8–14 h ($0); CPU quantize 30–60 min; eval 2 h H200 ($10) or one overnight on the local 3080. **≈ 4 H200-hours, ≤ $20 cloud, $0–10 local.**

### 3.2 Flagship 2 — `Muse-Glimmer-1.5-30B` GGUF (+ MLX)

**Problem being fixed.** `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs`: 16.755 GB packed, 29,776,626,688 params, 4.4928 bpw including metadata, custom `cathedral.py`/`load_cathedral.py` that expands to BF16 before inference; the card asks for ≥ 60 GB for parameters and the measured peak is 80,366,088,704 B (80.37 GB). Zero downloads. It fits no consumer tier and no stock runtime.

- **Exact stock runtimes:** `llama.cpp` (the pinned revision already builds `src/models/muse-glimmer.cpp` and `dflash.cpp`), Ollama, LM Studio; MLX (`mlx-vlm`/`mlx-lm`) for Apple Silicon.
- **Consumer tiers (LM-only, KV Q8, 0.6 GiB runtime overhead; exact from the verified geometry):**
  - **24 GB:** 5.5 bpw average (MLP 5–6-bit, attn q/gate/o 6-bit, embed/head 6-bit, K/V BF16) → weights **17.83 GiB (19.15 GB)**, KV 0.29 GiB @32k, **peak ≈ 18.7 GiB**. With 8-bit vision mmproj (+1.79 GiB) and 8k KV → 20.5 GiB; with the 1.8 GiB drafter at 8k → 22.3 GiB.
  - **16 GB:** 4.0 bpw average → weights **12.97 GiB (13.93 GB)**, KV 0.12 GiB @8k, **peak ≈ 13.7 GiB** (14.6 GiB with vision).
  - **8 GB:** 2.0 bpw average, text-only, vision on CPU → weights **6.48 GiB (6.96 GB)**, KV 0.09 GiB @4k, **peak ≈ 7.0 GiB** (edge; no vision, no drafter).
- **Moissanite optimization inside standard GGUF/MLX:** exact `G1` (zero-centered RMSNorm), `G2` (global-NoPE `H₈ ⊗ Had.16.3`) and `D_v` (gated attention) folds; PC-WSC Hessian `imatrix`; pure-`Fraction` Pareto allocation; 0.35–1.00 clipping on `W_down`; DRQ integer codes written into ordinary K-quant blocks; K/V BF16. For MLX: standard affine group-64 `weight/scales/biases`, folds + DRQ only, **Online-FWHT deliberately excluded** (it is the one technique that needs a custom kernel).
- **Falsifiable gate:** baseline stock `llama-quantize` at matched bytes (`Q5_K_M` for 24 GB, `Q4_K_M` for 16 GB, `Q2_K` for 8 GB), within 0.5% bytes and SHA-256 recorded. Mean KL ratio ≤ 0.80 (95% UB < 0.90); ≤ 1 pp on GSM8K-200/MATH-500/HumanEval+ 164; decode tok/s ≥ 0.95× baseline; prefill and peak VRAM reported. Prediction from W18-A5C at 2 bits: KL 0.6176 → 0.1269 (4.87×) base and 0.6362 → 0.1254 (5.07×) instruct; at 4 bits the expected gain is ≥ 20%. A failed gate publishes the negative (SOP-25).
- **Compute/time:** shared 1M-token calibration on H200 60–90 min ($5–8) or M1 Max 8–14 h ($0); GGUF CPU build 0.5–1 h; eval 2 h H200 ($10) for tiers A+B, tier C local. **≈ 5 H200-hours, ≤ $18 for GGUF A+B, $0 for C**, MLX entirely local on the M1 Max.

### 3.3 Flagship 3 — `Qwen4-35B-A3B` GGUF + vLLM `compressed-tensors`

**Why.** The Qwen4 35B-A3B family is the most downloaded custom flagship cluster (965 + 134 + 66 + 53 = 1,218 downloads) and already proves a 7.16 GiB VRAM / 8 GB target with a custom engine. A stock Q4 reaches the entire Qwen ecosystem at 24 GB.

- **Exact stock runtimes:** `llama.cpp`/Ollama/LM Studio for GGUF; stock `vLLM` with `--quantization compressed-tensors` (W4A16 GPTQ-style, group 128, symmetric, `desc_act=false`) for the datacenter/consumer-GPU path.
- **Consumer tiers (35B total, 3B active MoE; arithmetic from parameter count):**
  - **24 GB (primary):** 4.0 bpw ≈ 17.5 GB weights + ~3 GB KV/activations → peak ≈ 20.5–21 GB, within the 21.6 GB gate at 8k.
  - **16 GB:** 2.5 bpw ≈ 10.9 GB weights + ~2.5 GB → peak ≈ 13.4 GB at 4k.
  - **8 GB:** not offered. 2.0 bpw alone is 8.75 GB before KV.
- **Moissanite optimization inside the standard format:** PC-WSC Hessian calibration; Pareto per-tensor bit allocation; DRQ codes in stock K-quant blocks (GGUF) or GPTQ integer weights (vLLM); exact gauge folds; `k_proj`/`v_proj` BF16.
- **Falsifiable gate:** baseline stock `llama-quantize` Q4_K_M (GGUF) and uniform GPTQ W4A16 g128 (vLLM), matched bytes ±0.5%, SHA-256 recorded. KL ratio ≤ 0.80 (95% UB < 0.90); ≤ 1 pp on math/code; GGUF tok/s ≥ 0.95×, vLLM output tok/s and TTFT ≥ 0.98× (identical format, so any slowdown is a bug). Same held-out panel as §3.1.
- **Compute/time:** calibration 1.5–2 h H200 ($8–10); GGUF CPU build 1 h; GPTQ build 1–2 h H200 ($5–10); eval 2 h ($10). **≈ 5 H200-hours, ≤ $28.**

### 3.4 Flagship 4 — `Gemma-4-E2B-it` GGUF + MLX

**Why.** The Gemma-4 E2B family is the highest-download Gemma group (932 + 896 + 720 + 441 = 2,989 downloads) and the verified artifact already runs in 4.38 GiB on an 8 GiB card. A stock Q4 GGUF/MLX makes it a default laptop artifact.

- **Exact stock runtimes:** `llama.cpp`/Ollama/LM Studio; MLX (`mlx-lm`/`mlx-vlm`) with standard group-64 affine quantization.
- **Consumer tier:** **8 GB** (primary). The release requirement, not an estimate: measured peak ≤ 7.2 GiB (90% of 8 GB) at 4k context with Q4-class weights. If stock Q4 exceeds it, ship Q3 or MLX 4-bit instead of claiming the tier. 16 GB is optional for Q6/vision.
- **Moissanite optimization inside standard format:** gauge folds; PC-WSC Hessian calibration; Pareto allocation; DRQ codes; 0.35–1.00 `W_down` clipping. MLX excludes Online-FWHT.
- **Falsifiable gate:** baseline stock Q4_K_M (GGUF) / `mlx_lm.convert -q --q-bits 4 --q-group-size 64` (MLX), matched bytes ±0.5%. KL ratio ≤ 0.80 (95% UB < 0.90); ≤ 1 pp on GSM8K/MATH-500; tok/s ≥ 0.95×; peak RSS/VRAM ≤ 7.2 GiB.
- **Compute/time:** calibration 0.5–1 h H200 ($3–5); build 15–30 min CPU; eval 1 h ($5). **≈ 2 H200-hours, ≤ $10**, MLX local.

### 3.5 Flagship 5 — `Devstral-Small-2-24B-Instruct-2512` GGUF + MLX

**Why.** A 24B coding agent is the highest-value developer artifact in the fleet, and the existing SLQW engine already proves a 6.96 GiB / 8 GB target. A stock Q3/IQ4 at 16 GB and Q4 at 24 GB serves every laptop GPU and every Apple Silicon machine.

- **Exact stock runtimes:** `llama.cpp`/Ollama/LM Studio; MLX.
- **Consumer tiers (24B; arithmetic):**
  - **16 GB (primary):** Q3_K_M/IQ4_XS ≈ 11.2–12.5 GB weights + ~2 GB KV → peak ≈ 13.2–14.5 GB at 4k–8k. The Q4 variant is for 24 GB only.
  - **24 GB:** Q4_K_M ≈ 14.5 GB weights + ~4 GB KV → peak ≈ 18.5 GB at 32k.
  - **8 GB:** not offered (Q2_K alone ≈ 8.1 GB).
- **Moissanite optimization inside standard format:** gauge folds; PC-WSC calibration; Pareto allocation; DRQ codes; pinned K/V. MLX affine g64 without Online-FWHT.
- **Falsifiable gate:** baseline stock Q3_K_M at 16 GB and Q4_K_M at 24 GB, matched bytes ±0.5%, SHA-256. KL ratio ≤ 0.80 (95% UB < 0.90); ≤ 1 pp on HumanEval+ 164 and SWE-bench-style task prompts; tok/s ≥ 0.95×.
- **Compute/time:** calibration 1–1.5 h H200 ($5–8); build 30–60 min; eval 2 h ($10). **≈ 4 H200-hours, ≤ $20.**

### 3.6 Shared protocol, kill gates and dollars

- **Byte matching:** every comparison file within 0.5% of the reference bytes; record exact bytes and SHA-256 in the card.
- **Zero-custom-loader test:** each release runs its own card commands with stock binaries in a clean container (`llama-cli -m model.gguf …`, `ollama run …`, `vllm serve … --quantization compressed-tensors`, `mlx_lm.generate …`). Any Moissanite import in the instructions fails the release.
- **Kill gates:** (1) KL gate fails → do not claim a win; publish the negative. (2) > 1 pp math/code drop vs naive → re-run allocation with a higher arithmetic floor. (3) Any tier needing a custom loader → reject. (4) Any 8 GB tier that cannot hold weights + KV + runtime → label "text-only, vision offloaded", never "fits". (5) Any below-FP32 PPL claim at positive KL → label it logit-norm/temperature damping, not a free win.
- **Dollars:** Top-5 total ≈ 20 H200-hours ≈ **$80–100 cloud** at $5/h; **$0–30** if calibration and packing run locally on the M1 Max / 3080 and only final evals are rented. All costs are estimates derived from the W18-GAP1 measured Glimmer blueprint, not re-measured here.

---

## 4. HF Consumer-Value Release Gate Spec (10 rules, fail-closed)

Proposed mode: `python scripts/verify_hf_cards_clean.py --value-gate --expect 67`. Inputs per repo: live `README.md` + Hub sibling metadata (`rfilename`, `size`, dtypes where available) + optional `model.safetensors.index.json` / GGUF header. **Fail-closed semantics:** any missing, unparsable or unreadable field is a `FAIL`, never a skip; a fetch error is a `FAIL`. Exit 0 only on `PASS (10/10 × N)`.

| # | Rule | Machine check | Fail example |
|---:|---|---|---|
| **R1** | Effective-bpw truth | `bpw_eff = 8 × Σ weight bytes / Σ params`; if the name/card claims `N bpw`, require `0.95 ≤ bpw_eff/N ≤ 1.05` | Gemma-3 F16: 52.741 GB at 27.0B = **15.6 bpw_eff** vs claimed 4.5 → FAIL |
| **R2** | No sub-16-bit label on ≥16-bit storage | If ≥ 50% of weight bytes are F16/BF16/F32, forbid `bpw < 16` tokens; require `F16-eval` or `unquantized` in the name/card | Gemma-3 single F16 GGUF → FAIL |
| **R3** | Runtime memory is measured and separate from download | Card must state peak inference memory with hardware, batch, context, runtime version, and the components (weights, KV, activations, runtime). No sentence may equate download size with VRAM | A card that only quotes "16.75 GB download" for an 80 GB runtime → FAIL |
| **R4** | Consumer-tier claim requires a measured fit | For every `8/16/24 GB` claim: `peak_measured ≤ 0.90 × tier` at the stated context on the stated hardware; otherwise remove the tier or tag `[RESEARCH-ONLY]` | Glimmer: 80.37 GB measured → FAIL all three |
| **R5** | Research-only tag outside the consumer envelope | If peak > 24 GB, or the loader expands to BF16, the title must begin `[RESEARCH-ONLY]` and state the minimum hardware | Glimmer dyadic → FAIL as titled |
| **R6** | Zero-custom-loader recipe | A `DROP_IN` claim requires a copy-paste stock-only command; CI runs it in a clean container; any Moissanite import or local patch fails | `.slqw`/`cathedral.py` recipe claiming drop-in → FAIL |
| **R7** | Upstream runtime support evidence | The named stock runtime must have merged architecture support (link to the upstream file/PR); otherwise the first line must say `CUSTOM RUNTIME` | Custom architecture without a llama.cpp/vLLM file → FAIL |
| **R8** | Matched-byte baseline with hash | Any comparative claim must name the baseline repo/file, its exact bytes (±0.5%) and SHA-256; otherwise the comparison is removed | "Beats Q4_K_M" with no file/hash → FAIL |
| **R9** | Falsifiable quality protocol | Every quality claim carries metric, dataset, n, seed and CI. House gate: mean KL ratio ≤ 0.80 with 95% paired-bootstrap UB < 0.90 and ≤ 1 pp task loss. PPL-only claims at positive KL are banned | "Better quality" with no metric → FAIL |
| **R10** | Manifest/claim consistency | Card file list, sizes, dtypes and `library_name` must match the live sibling API; declared params must match the safetensors/GGUF header; declared licence/base_model must match the upstream | Card says 4.5 bpw / 15 GB; siblings show one 52.741 GB F16 → FAIL |

**Worked examples.**

| Repo | R1 | R2 | R3 | R4 | R5 | R6 | R7 | R8 | R9 | R10 | Verdict |
|---|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|:--:|---|
| `Gemma-3-27B-it-…-4.5bpw-GGUF-mlabs` | FAIL | FAIL | n/a | n/a | n/a | PASS (GGUF) | PASS | FAIL | FAIL | FAIL | **BLOCKED** |
| `Muse-Glimmer-1.5-…-4.49bpw-mlabs` | PASS | PASS | PASS | FAIL | FAIL | FAIL | FAIL | n/a | PASS | PASS | **BLOCKED until `[RESEARCH-ONLY]` + no tier claim** |
| A Blueprint-1 Glimmer GGUF (24 GB tier) | PASS | PASS | required | PASS (18.7 ≤ 21.6) | PASS | PASS | PASS | required | required | required | **releaseable when the required fields are filled** |

**Integration.** (1) Add `--value-gate` to `verify_hf_cards_clean.py` alongside the existing brand/ID/path gate; it reuses the same live-fetch and `--expect N` machinery. (2) In `aletheia-hf-publish`, run the value gate on the staged directory + card **before** `hf upload`, and refuse to upload on any FAIL. (3) Store the gate output in the repo card as a `value_gate:` YAML block so the claim and the check travel together.

---

## 5. Honest limits

- **Downloads are cumulative Hub counters, not unique users.** They include bots, mirrors, CI and repeated pulls; they are the only live demand signal in the W18 log and are used as such.
- **Sizes are exact for the snapshot** (2026-12-21T01:40Z), but repos change. The audit's rounded GB and the exact sums agree to 0.0005 GB.
- **The 46-way split is a judgment** from metadata, documented footprints and downloads. I did not load and benchmark all 46; "documented win" is the cards' claim, not an independent re-measurement here.
- **Runtime figures are quoted from the cards.** The 80.37 GB Glimmer peak, the 4.38 GiB Gemma-4-E2B runtime and the 6.11 GiB Inkling peak are the authors' measurements.
- **Top-5 sizes for non-Glimmer models are arithmetic** from parameter counts × bpw; KV/activation reserves are ranges to be measured, and R4 makes the measured peak, not the estimate, the gate.
- **Compute/dollar figures are estimates** derived from the W18-GAP1 Glimmer blueprint; only the blueprint's Glimmer numbers were ever measured.
- **The gate spec is a draft.** It has not yet been wired into `verify_hf_cards_clean.py` or `aletheia-hf-publish`; the worked examples are hand-evaluated against the current repo metadata.
- **Nothing was mutated.** Every recommendation in §2.4 and §3 is for PI sign-off.
