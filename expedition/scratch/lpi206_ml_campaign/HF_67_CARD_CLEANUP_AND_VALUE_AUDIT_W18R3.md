# W18-R3 — 67 HF Card Content Cleanup and Consumer-Value Audit

**Date:** 2026-12-20 · **Operator:** `opencode/subq-savant-1.4-free` · **Campaign:** `LPI-223` (card cleanup) / `LPI-224` (consumer-value gate)
**Scope:** all 67 `ahrazzle/*` Hugging Face repos (62 models + 4 datasets + 1 space), as moved in W18-R2.
**Sources:** `W18R3_CARDS_SNAPSHOT.json`, `w18r3_work/clean_summary.json`, and a live re-fetch of every card after pushing.

## 1. Outcome

- **67/67** live cards fetched, cleaned where needed, pushed, and re-fetched afterwards.
- **66** cards rewritten and pushed (`README.md` only); **1** was already clean (`ahrazzle/Aletheia-Specialists-Dataset-mlabs`). One card was re-pushed after a second review pass (see §2).
- **Post-push live gate: `PASS (0/67)`** for unintended `sili*`, `transverse-interp`, internal IDs and `/home/` paths.
- Heritage `Silicon Concordat` / `siliconcordat` kept: **203** occurrences across the cleaned cards.
- The review gate confirmed **name-only edits on 67/67**: no numeric token, URL (apart from renamed slugs) or code fence was lost.
- 4,691 unified-diff lines across the 67 cards.

## 2. Gate, exemptions and method

The gate is applied per card with exactly the specified patterns:

| Check | Pattern |
|---|---|
| retired brand | `(?i)\bsili(?!con\s*cordat)` |
| retired GitHub repo | `(?i)transverse-interp` |
| internal IDs | `\b(LPI\|SOP\|CS\|EXP-Q\|KG\|AUDIT)-\d+\|\bW1[0-9]-[A-Z]` |
| local paths | `/home/` |

The `Silicon Concordat` / `siliconcordat` heritage names are exempted at token level (`(?i)silicon[\s_-]*concordat`), because they name a distinct organisation, not the retired `Sili*` brand.

The pipeline was:

1. **Clean** (`scripts/clean_w18r3_cards.py`): prose, headings, YAML tags, badges, links and local-directory names lose the retired brand; real in-repo artifact names are described or globbed instead of quoted; every number, licence, upstream `base_model`, benchmark and file-content claim is preserved verbatim.
2. **Review** (`scripts/review_w18r3_edits.py`): symmetric multiset check of numeric tokens and URLs, fence balance, surviving gate tokens, and `hf download` targets against the 67 new IDs. Result: `PASS ... on 67/67 cards`.
3. **Push** (`scripts/push_w18r3_cards.py`): fetches the live README first, skips identical content, refuses to overwrite a card that changed since the snapshot, retries rate limits with exponential backoff, and records resumable state. Result: `66 pushed, 1 skipped, 0 conflicts, 0 failed`.
4. **Verify** (`scripts/verify_hf_cards_clean.py --live --expect 67`): re-fetches all 67 live cards and re-runs the gate. Result: `PASS (0/67)`.

**Extra sweep beyond the gate.** The `\b` in the brand regex means a stale token embedded after `_` or a digit would not match. I scanned every `sili` substring in all cleaned cards, not just word-boundary matches. That found one card (`Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs`) quoting `cold_verify_silinanbeige_v2.py`, a file that is **not** shipped in the repository. Both mentions were rewritten as plain prose, and the card was re-pushed. After that the only remaining `sili` substrings in the fleet are `siliconcordat` / `Siliconcordat`.

## 3. Per-card updates (67 repos)

`README` is the post-push state; `Diff lines` counts unified-diff lines from the cleaning pass. `Cleaning notes` lists artifact filenames that were replaced by a descriptor or glob (the underlying files themselves were not touched).

| # | Repository | Type | Download | README | Diff lines | Cleaning notes |
|---:|---|---|---:|---|---:|---|
| 1 | `ahrazzle/Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs` | model | 69.908 GB | updated | 92 | artifact elided: siliquant_joint1b46_loader.py -> *_loader.py |
| 2 | `ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` | model | 52.741 GB | updated | 67 | - |
| 3 | `ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs` | model | 46.394 GB | updated | 130 | - |
| 4 | `ahrazzle/Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs` | model | 31.494 GB | updated | 48 | - |
| 5 | `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` | model | 16.755 GB | updated | 41 | - |
| 6 | `ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs` | model | 15.775 GB | updated | 180 | artifact elided: siliqwen4_b2.slqw -> *.slqw |
| 7 | `ahrazzle/Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs` | model | 15.699 GB | updated | 85 | - |
| 8 | `ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs` | model | 15.688 GB | updated | 37 | artifact elided: siliqwen4_v2_b2pro.slqw -> *.slqw |
| 9 | `ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs` | model | 14.245 GB | updated | 113 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json |
| 10 | `ahrazzle/Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs` | model | 12.094 GB | updated | 164 | - |
| 11 | `ahrazzle/Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs` | model | 12.094 GB | updated | 107 | - |
| 12 | `ahrazzle/Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs` | model | 11.588 GB | updated | 74 | artifact elided: siliquant_e8y_manifest.json -> *_e8y_manifest.json; artifact elided: siliquant_e8y_runtime.py -> *_e8y_runtime.py |
| 13 | `ahrazzle/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs` | model | 8.828 GB | updated | 37 | artifact elided: silinemotron35_30b_v2.slqw -> *.slqw |
| 14 | `ahrazzle/Muse-Glimmer-30B-SLQW-v5-8GB-mlabs` | model | 8.770 GB | updated | 37 | artifact elided: silimuse_30b_v2.slqw -> *.slqw |
| 15 | `ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` | model | 8.631 GB | updated | 138 | artifact elided: verify_siligoedel_v3_2.py -> *_verify.py; artifact elided: siligoedel_v3_2.slqw -> *.slqw |
| 16 | `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` | model | 8.631 GB | updated | 116 | artifact elided: verify_siligoedel_v3_1.py -> *_verify.py; artifact elided: siligoedel_v3.slqw -> *.slqw |
| 17 | `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` | model | 8.631 GB | updated | 200 | artifact elided: verify_siligoedel_v3.py -> *_verify.py; artifact elided: siligoedel_v3.slqw -> *.slqw |
| 18 | `ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs` | model | 7.994 GB | updated | 109 | artifact elided: siliquant_e8y_runtime.py -> *_e8y_runtime.py |
| 19 | `ahrazzle/Gemma-4-31B-it-SLQW-v5-8GB-mlabs` | model | 7.775 GB | updated | 37 | artifact elided: siligemma4_31b_v2.slqw -> *.slqw |
| 20 | `ahrazzle/Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs` | model | 7.469 GB | updated | 37 | artifact elided: silimistral_24b_v2.slqw -> *.slqw |
| 21 | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs` | model | 6.740 GB | updated | 117 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siligemma_forma_loader.py -> *_loader.py |
| 22 | `ahrazzle/gpt-oss-20b-SLQW-v5-8GB-mlabs` | model | 6.304 GB | updated | 37 | artifact elided: siligptoss_20b_v2.slqw -> *.slqw |
| 23 | `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs` | model | 3.752 GB | updated | 58 | - |
| 24 | `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs` | model | 3.687 GB | updated | 51 | - |
| 25 | `ahrazzle/Gemma-4-E4B-it-Hadamard-SECDED-KVCompression-v3-mlabs` | model | 3.075 GB | updated | 83 | - |
| 26 | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-4.5bpw-mlabs` | model | 2.452 GB | updated | 90 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 27 | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-p0375-4.5bpw-mlabs` | model | 2.452 GB | updated | 90 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 28 | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-Sqrt-4.5bpw-mlabs` | model | 2.451 GB | updated | 97 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 29 | `ahrazzle/Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs` | model | 2.429 GB | updated | 100 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 30 | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs` | model | 2.127 GB | updated | 104 | artifact elided: tools/pack_siligemma_formb.py -> tools/pack_*.py |
| 31 | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs` | model | 2.127 GB | updated | 107 | artifact elided: tools/pack_siligemma_formb.py -> tools/pack_*.py |
| 32 | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs` | model | 2.126 GB | updated | 123 | artifact elided: siligemma_v2_verification_receipt.json -> *_verification_receipt.json |
| 33 | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-3.0bpw-mlabs` | model | 1.991 GB | updated | 87 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 34 | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs` | model | 1.371 GB | updated | 119 | 3 artifact names elided |
| 35 | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs` | model | 1.331 GB | updated | 87 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 36 | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs` | model | 1.329 GB | updated | 90 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 37 | `ahrazzle/Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs` | model | 1.000 GB | updated | 11 | - |
| 38 | `ahrazzle/Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs` | model | 1.000 GB | updated | 11 | - |
| 39 | `ahrazzle/Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs` | model | 1.000 GB | updated | 11 | - |
| 40 | `ahrazzle/Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs` | model | 0.924 GB | updated | 167 | artifact elided: siliqwen_2.0_u1_mxfp8.slqw -> *.slqw; artifact elided: run_siliqwen2_inference.py -> *_inference.py |
| 41 | `ahrazzle/Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs` | model | 0.924 GB | updated | 78 | artifact elided: siliqwen_2.0_u1_mxfp8.slqw -> *.slqw; artifact elided: run_siliqwen3_inference.py -> *_inference.py |
| 42 | `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs` | model | 0.522 GB | updated | 18 | - |
| 43 | `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs` | model | 0.522 GB | updated | 11 | - |
| 44 | `ahrazzle/Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs` | model | 0.519 GB | updated | 90 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 45 | `ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs` | model | 0.412 GB | updated | 18 | - |
| 46 | `ahrazzle/SmolLM2-360M-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs` | model | 0.312 GB | updated | 90 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 47 | `ahrazzle/SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs` | model | 0.311 GB | updated | 87 | artifact elided: siliquant_verification_receipt.json -> *_verification_receipt.json; artifact elided: siliquant_dequant.py -> *_dequant.py |
| 48 | `ahrazzle/Hone-X-v3-50M-Byte-mlabs` | model | 0.213 GB | updated | 9 | - |
| 49 | `ahrazzle/Hone-0-v2-600Cell-Muon-125M-mlabs` | model | 0.064 GB | updated | 9 | - |
| 50 | `ahrazzle/Holosphere-v2-CayleySU2-15M-mlabs` | model | 0.060 GB | updated | 14 | - |
| 51 | `ahrazzle/Holosphere-v6-Quaternion-Cayley-SECDED-mlabs` | model | 0.019 GB | updated | 64 | artifact elided: run_silisphere2_inference.py -> *_inference.py; artifact elided: silisphere_v2_15m.slhs -> *.slhs |
| 52 | `ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs` | model | 0.019 GB | updated | 140 | artifact elided: modeling_silisphere_v5.py -> modeling_*.py; artifact elided: silisphere_v5_15m.slhs -> *.slhs |
| 53 | `ahrazzle/Holosphere-v3-Unified-sm86-15M-mlabs` | model | 0.009 GB | updated | 46 | - |
| 54 | `ahrazzle/Holosphere-v4-Monarch2-sm86-15M-mlabs` | model | 0.009 GB | updated | 21 | - |
| 55 | `ahrazzle/Qwen4-Linguistic-Tokenpage-PLE-mlabs` | dataset | 0.006 GB | updated | 69 | - |
| 56 | `ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs` | dataset | 0.002 GB | updated | 11 | - |
| 57 | `ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs` | model | 0.001 GB | updated | 18 | - |
| 58 | `ahrazzle/Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs` | dataset | 0.001 GB | updated | 11 | - |
| 59 | `ahrazzle/Aletheia-VacuityRadar-INT8-mlabs` | model | 0.001 GB | updated | 63 | - |
| 60 | `ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs` | model | 0.001 GB | updated | 68 | - |
| 61 | `ahrazzle/Aletheia-SteelmanLens-INT8-mlabs` | model | 0.001 GB | updated | 60 | - |
| 62 | `ahrazzle/Caelis-v1-CayleyMenger-mlabs` | model | 0.001 GB | updated | 18 | - |
| 63 | `ahrazzle/Halo-OrthTriad-Writeup-mlabs` | space | 0.001 GB | updated | 16 | - |
| 64 | `ahrazzle/Aletheia-Specialists-Dataset-mlabs` | dataset | 0.001 GB | already clean | 0 | - |
| 65 | `ahrazzle/Aletheia-LeanTriage-INT8-mlabs` | model | 0.000 GB | updated | 53 | - |
| 66 | `ahrazzle/Aletheia-HarnessOracle-INT8-mlabs` | model | 0.000 GB | updated | 53 | - |
| 67 | `ahrazzle/Aletheia-HomingCX-INT8-mlabs` | model | 0.000 GB | updated | 67 | - |

## 4. Consumer-value and drop-in compatibility audit (62 models)

### 4.1 Rubric

Every model repo is classified on what a consumer actually gets, not on how clever the format is:

- **`DROP_IN_STANDARD`** — loads with stock `transformers` / PEFT / llama.cpp / plain PyTorch, with no repo-specific loader, and the artifact is appropriately sized for its declared purpose.
- **`CUSTOM_LOADER_WITH_GAIN`** — needs repo-specific code (custom modelling/loader `.py`, `.slqw`/`.slqi`/`.slgb` runtime, or CUDA kernels), but buys a real, documented win: a large model inside a stated consumer VRAM envelope, a 2x+ size reduction, or a sub-MiB CPU micro-model.
- **`POINTLESS_CUSTOM_OR_OVERSIZED`** — custom ingredients and/or a download that cannot deliver a consumer win: the runtime far exceeds the card class it claims, or the file is several times the bit-packed equivalent with no added capability.

The distinction is about the artifact a person downloads, not the research value of the format. A repo can hold excellent research (the Gemma GGUF's KL result is real) and still be a pointless consumer artifact.

### 4.2 Totals

| Class | Models | Download |
|---|---:|---:|
| `DROP_IN_STANDARD` | 14 | 4.64 GB |
| `CUSTOM_LOADER_WITH_GAIN` | 46 | 360.66 GB |
| `POINTLESS_CUSTOM_OR_OVERSIZED` | 2 | 69.50 GB |
| **Total** | **62** | **434.79 GB** |

The fleet is overwhelmingly custom-runtime: only 14 models, 1.1% of the bytes, are drop-in. That is a property of the quantization work, not a defect by itself; the defect is when the custom runtime buys nothing, which is what the two `POINTLESS` rows are.

### 4.3 Per-model table

`Documented footprint` quotes the card where it states a measured or target memory figure; `-` means the card gives no such figure. `Format / stack` is the `library_name` plus the file inventory from the live repo listing.

| # | Model repo | Download | Format / stack | Documented footprint | Class | Why |
|---:|---|---:|---|---|---|---|
| 1 | `ahrazzle/Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs` | 69.908 GB | transformers (safetensorsx17, pyx4, jsonx9, .model, otherx5) | 26.95 GiB GPU + 41 GB CPU PLE; 32 GB-class card, 48 GB host RAM | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 2 | `ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` | 52.741 GB | gguf (GGUF, jsonx8, jinja, otherx5) | - | **POINTLESS_CUSTOM_OR_OVERSIZED** | F16 evaluation GGUF: 52.71 GB on disk for a 4.5018-bpw *modelled* codebook; needs >= 64 GB RAM. The bit-packed equivalent is ~14.82 GiB. |
| 3 | `ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs` | 46.394 GB | transformers (safetensorsx12, pyx6, jsonx8, .model, otherx5) | 23.53 GiB GPU + 19.67 GB CPU PLE; fits a 24 GB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 4 | `ahrazzle/Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs` | 31.494 GB | transformers (safetensorsx8, pyx3, jsonx9, jinja, otherx6) | 26.33 GiB backbone (1.71x vs 53.8 GB BF16); 32 GB-class | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 5 | `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` | 16.755 GB | custom (safetensorsx17, pyx2, jsonx11, jinja, .jsonl, otherx6) | - | **POINTLESS_CUSTOM_OR_OVERSIZED** | 16.75 GB packed download but the loader expands to BF16: >= 60 GB for weights, 80.37 GB measured peak CUDA. Custom loader, no 16/24/32 GB fit. |
| 6 | `ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs` | 15.775 GB | custom-cuda (safetensors, .slqw, jsonx9, jinja, otherx6) | 7.16 GiB VRAM + 7.80 GB CPU mmap; 15.78 GB download is ~2.2x the VRAM target | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 7 | `ahrazzle/Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs` | 15.699 GB | transformers (safetensorsx4, pyx2, jsonx7, jinja, otherx5) | 14.59 GiB resident / 15.05 GiB peak; 16 GB-class | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 8 | `ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs` | 15.688 GB | custom-cuda (.slqw, jsonx3, otherx5) | 14.61 GiB archive, 8 GB VRAM target | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 9 | `ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs` | 14.245 GB | transformers (safetensorsx25, pyx2, jsonx7, jinja, otherx5) | 14.22 GB payload, 6.11 GiB peak on an 8 GiB card (HYST_2 expert cache) | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 10 | `ahrazzle/Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs` | 12.094 GB | custom-cuda (.slqi, jsonx5, otherx5) | 6.18 GiB runtime; twin of the KVQuant repo (same 12.068 GB archive name/size) | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 11 | `ahrazzle/Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs` | 12.094 GB | custom-cuda (.slqi, jsonx5, otherx5) | 6.12 GiB runtime; twin of the AVX512 repo (same 12.068 GB archive name/size) | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 12 | `ahrazzle/Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs` | 11.588 GB | transformers (safetensorsx3, pyx2, cuda/Cx2, jsonx12, jinja, .jsonl, otherx5) | 10.76 GiB vs 16.04 GiB BF16; 10.17 GiB peak, fits 16 GB | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 13 | `ahrazzle/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs` | 8.828 GB | custom-cuda (.slqw, jsonx3, otherx5) | 8.22 GiB archive for a 30B-A3B model; 8 GiB target | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 14 | `ahrazzle/Muse-Glimmer-30B-SLQW-v5-8GB-mlabs` | 8.770 GB | custom-cuda (.slqw, jsonx3, otherx5) | 8.17 GiB archive for 30B; 8 GiB VRAM target; quality NOT_RUN_IN_STAGE2 | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 15 | `ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` | 8.631 GB | custom-cuda (safetensors, .slqw, py, jsonx10, jinja, otherx6) | - | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 16 | `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` | 8.631 GB | custom-cuda (safetensors, .slqw, py, jsonx10, jinja, otherx6) | - | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 17 | `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` | 8.631 GB | custom-cuda (safetensors, .slqw, py, jsonx8, jinja, otherx6) | - | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 18 | `ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs` | 7.994 GB | transformers (safetensorsx2, pyx2, cuda/Cx2, jsonx10, jinja, .jsonl, otherx5) | 7.43 GiB vs 16.68 GiB BF16; 8.11 GiB peak | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 19 | `ahrazzle/Gemma-4-31B-it-SLQW-v5-8GB-mlabs` | 7.775 GB | custom-cuda (.slqw, jsonx3, otherx5) | 7.24 GiB archive for 31B; 8 GiB target (aggressive ~1.9 bpw) | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 20 | `ahrazzle/Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs` | 7.469 GB | custom-cuda (.slqw, jsonx3, otherx5) | 6.96 GiB archive for 24B; 8 GiB target | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 21 | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs` | 6.740 GB | transformers (safetensors, py, jsonx5, jinja, otherx5) | 4.38 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 22 | `ahrazzle/gpt-oss-20b-SLQW-v5-8GB-mlabs` | 6.304 GB | custom-cuda (.slqw, jsonx3, otherx5) | 5.87 GiB archive for 20B; 8 GiB target | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 23 | `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs` | 3.752 GB | transformers (safetensors, pyx3, jsonx7, .model, otherx5) | 3.47 GiB resident vs 7.83 GiB BF16 | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 24 | `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs` | 3.687 GB | transformers (safetensors, pyx3, jsonx7, .model, otherx5) | 3.44 GiB resident vs 7.83 GiB BF16 | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 25 | `ahrazzle/Gemma-4-E4B-it-Hadamard-SECDED-KVCompression-v3-mlabs` | 3.075 GB | custom-cuda (.slgb, jsonx5, jinja, otherx5) | 3.04 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 26 | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-4.5bpw-mlabs` | 2.452 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx5, otherx4) | 2.27 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 27 | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-p0375-4.5bpw-mlabs` | 2.452 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx5, otherx4) | 2.27 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 28 | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-Sqrt-4.5bpw-mlabs` | 2.451 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx5, otherx4) | 2.27 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 29 | `ahrazzle/Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs` | 2.429 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx5, otherx4) | 2.25 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 30 | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs` | 2.127 GB | custom-cuda (.slgb, py, cuda/Cx4, jsonx7, jinja, otherx8) | 2.68 GiB runtime; bare-metal sm_86 engine | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 31 | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs` | 2.127 GB | custom-cuda (.slgb, py, cuda/Cx4, jsonx5, jinja, otherx6) | 2.33 GiB runtime; bare-metal sm_86 engine | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 32 | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs` | 2.126 GB | custom-cuda (.slgb, jsonx5, jinja, otherx5) | 2.10 GiB runtime; bare-metal sm_86 engine | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 33 | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-3.0bpw-mlabs` | 1.991 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx5, otherx4) | 1.84 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 34 | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs` | 1.371 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx5, otherx6) | 1.27 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 35 | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs` | 1.331 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx5, otherx4) | 1.23 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 36 | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs` | 1.329 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx5, otherx4) | 1.23 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 37 | `ahrazzle/Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs` | 1.000 GB | transformers (safetensors, jsonx5, jinja, otherx2) | - | **DROP_IN_STANDARD** | stock transformers safetensors; light fine-tune |
| 38 | `ahrazzle/Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs` | 1.000 GB | transformers (safetensors, jsonx5, jinja, otherx2) | - | **DROP_IN_STANDARD** | stock transformers safetensors; merged fine-tune |
| 39 | `ahrazzle/Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs` | 1.000 GB | transformers (safetensors, jsonx5, jinja, otherx2) | - | **DROP_IN_STANDARD** | stock transformers safetensors; merged rank-16 LoRA |
| 40 | `ahrazzle/Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs` | 0.924 GB | custom-cuda (.slqw, py, jsonx6, otherx6) | 0.91 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 41 | `ahrazzle/Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs` | 0.924 GB | custom (.slqw, py, jsonx6, otherx6) | 0.91 GiB archive; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 42 | `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs` | 0.522 GB | peft (safetensors, jsonx5, jinja, otherx5) | - | **DROP_IN_STANDARD** | PEFT LoRA adapter (0.52 GB); stock peft |
| 43 | `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs` | 0.522 GB | peft (safetensors, jsonx5, jinja, otherx5) | - | **DROP_IN_STANDARD** | PEFT LoRA adapter (0.52 GB); stock peft |
| 44 | `ahrazzle/Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs` | 0.519 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx6, otherx4) | 0.5 GiB runtime; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 45 | `ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs` | 0.412 GB | peft (safetensors, jsonx5, jinja, otherx5) | - | **DROP_IN_STANDARD** | PEFT LoRA adapter (0.41 GB); stock peft |
| 46 | `ahrazzle/SmolLM2-360M-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs` | 0.312 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx6, otherx4) | 0.3 GiB; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 47 | `ahrazzle/SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs` | 0.311 GB | transformers (safetensors, pyx3, cuda/Cx2, jsonx6, otherx4) | 0.3 GiB; 8 GiB card | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 48 | `ahrazzle/Hone-X-v3-50M-Byte-mlabs` | 0.213 GB | safetensors (safetensors, pyx10, jsonx2, .bin, .jsonlx2, otherx4) | custom byte-model code, 50M params, 0.21 GB | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 49 | `ahrazzle/Hone-0-v2-600Cell-Muon-125M-mlabs` | 0.064 GB | transformers (safetensors, pyx2, jsonx5, otherx4) | - | **DROP_IN_STANDARD** | stock transformers, 0.06 GB |
| 50 | `ahrazzle/Holosphere-v2-CayleySU2-15M-mlabs` | 0.060 GB | pytorch (jsonx2, .pt, otherx3) | - | **DROP_IN_STANDARD** | plain PyTorch .pt, 0.06 GB |
| 51 | `ahrazzle/Holosphere-v6-Quaternion-Cayley-SECDED-mlabs` | 0.019 GB | transformers (safetensors, .slhs, pyx2, jsonx4, otherx4) | - | **DROP_IN_STANDARD** | transformers micro-model, 19 MB |
| 52 | `ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs` | 0.019 GB | transformers (safetensors, .slhs, pyx2, jsonx4, otherx4) | - | **DROP_IN_STANDARD** | transformers micro-model, 19 MB |
| 53 | `ahrazzle/Holosphere-v3-Unified-sm86-15M-mlabs` | 0.009 GB | pytorch (safetensors, pyx2, cuda/Cx5, jsonx5, otherx2) | - | **DROP_IN_STANDARD** | PyTorch micro-model, 9 MB |
| 54 | `ahrazzle/Holosphere-v4-Monarch2-sm86-15M-mlabs` | 0.009 GB | pytorch (safetensors, pyx2, cuda/Cx4, jsonx3, otherx2) | - | **DROP_IN_STANDARD** | PyTorch micro-model, 9 MB |
| 55 | `ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs` | 0.001 GB | transformers (safetensors, pyx3, jsonx4, otherx5) | - | **DROP_IN_STANDARD** | transformers micro-model, 1 MB |
| 56 | `ahrazzle/Aletheia-VacuityRadar-INT8-mlabs` | 0.001 GB | custom (py, jsonx2, otherx4) | CPU INT8 micro-model, 0.66 MiB payload | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 57 | `ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs` | 0.001 GB | custom (py, jsonx2, otherx4) | CPU INT8 micro-model, 0.64 MiB payload | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 58 | `ahrazzle/Aletheia-SteelmanLens-INT8-mlabs` | 0.001 GB | custom (py, jsonx2, otherx4) | CPU INT8 micro-model, 0.63 MiB payload | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 59 | `ahrazzle/Caelis-v1-CayleyMenger-mlabs` | 0.001 GB | transformers (safetensors, pyx3, jsonx4, otherx4) | - | **DROP_IN_STANDARD** | transformers micro-model, 1 MB |
| 60 | `ahrazzle/Aletheia-LeanTriage-INT8-mlabs` | 0.000 GB | custom (py, jsonx2, otherx3) | CPU INT8 micro-model, 0.35 MiB, stdlib only | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 61 | `ahrazzle/Aletheia-HarnessOracle-INT8-mlabs` | 0.000 GB | custom (py, jsonx2, otherx3) | CPU INT8 micro-model, 0.11 MiB, stdlib only | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |
| 62 | `ahrazzle/Aletheia-HomingCX-INT8-mlabs` | 0.000 GB | custom (py, cuda/C, jsonx2, otherx4) | CPU INT8 micro-model, 86.6 KiB, stdlib only | **CUSTOM_LOADER_WITH_GAIN** | custom format/runtime with a documented size win |

### 4.4 Glimmer deep dive — `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs`

**Verdict: `POINTLESS_CUSTOM_OR_OVERSIZED`.** This is the clearest case in the fleet of a download that looks consumer-sized while the runtime is not.

| Fact | Value |
|---|---|
| Download | `16,754,644,965 B` = **16.7546 GB** (38 files) |
| Parameters | `29,776,626,688` |
| Packed bit rate | `4.4928 bpw` including packing metadata |
| Format | `Dyadic-Cathedral-v1`, group size 64; `25,273,630,720` weights at 4 bits, `4,250,664,960` at 5 bits, `252,331,008` at 16 bits |
| Loader | custom `cathedral.py` + `load_cathedral.py`; **expands the checkpoint to BF16 before inference** |
| Runtime memory | card: “allow at least **60 GB** for parameters alone”; measured **peak PyTorch CUDA allocated `80,366,088,704 B` (80.37 GB)** on one H200 |
| Compatibility | no `AutoModel` path, no vLLM / llama.cpp / MLX path; you run the bundled loader |
| Measured quality | mean BF16-to-quantised forward KL `0.05377` nats/token on a 16,384-token held-out panel; `reload_exact: true` |

So the 16.75 GB download buys a model that needs an **80 GB** GPU. The compression ratio on disk is real (29.78B BF16 would be 59.55 GB), but it is undone at load time. Against the three card classes: it does not fit 16 GB, 24 GB or 32 GB, and it does not run in any standard runtime either. The only machine it fits is the one it was measured on.

**Why it sacrifices compatibility for nothing.** The dyadic gauges and Schur feedback are an interesting packing experiment, and the KL is measured, but a consumer gets neither a VRAM reduction (the loader materialises BF16) nor a framework win (custom code only). The card itself is honest about this: “the packed size is not the runtime memory requirement.” That honesty is why the artifact, not the card prose, is the problem.

**What drop-in target would actually fit.** Arithmetic from `29,776,626,688` parameters (`GB ≈ 3.722 × bpw`), reserving headroom for KV cache and activations:

| Card | Weight budget (after KV/activations) | Max average bpw | Realistic drop-in target |
|---|---:|---:|---|
| 16 GB | ~13.5 GB | ~3.6 | 3-bit AWQ/GPTQ or a GGUF Q3-class file, ~13–14 GB |
| 24 GB | ~21 GB | ~5.6 | 4–4.5-bit AWQ/GPTQ, GGUF Q4_K_M, or MLX 4-bit, ~16–19 GB |
| 32 GB | ~28 GB | ~7.5 | 6-bit AWQ/GPTQ or GGUF Q6_K, ~22–25 GB |

The packed weights at 4.49 bpw are already 16.75 GB, so the 24 GB row is achievable with the *same bit budget* if the model ran packed instead of expanding to BF16. For 16 GB, a ~3.5 bpw export (~13 GB) is needed. These are ceilings from parameter count, not tested configurations.

<details>
<summary>Exact file list (38 files)</summary>

| File | Bytes |
|---|---:|
| `.gitattributes` | 1,570 |
| `LICENSE` | 11,358 |
| `NOTICE_UPSTREAM_LICENSE.txt` | 135 |
| `README.md` | 8,408 |
| `SHA256SUMS` | 3,129 |
| `USAGE_POLICY.md` | 5,238 |
| `cathedral.py` | 13,209 |
| `cathedral_manifest.json` | 2,226 |
| `chat_template.jinja` | 17,034 |
| `config.json` | 5,179 |
| `generation_config.json` | 178 |
| `layer_stats.json` | 59,944 |
| `load_cathedral.py` | 5,939 |
| `model-00001.safetensors` | 1,026,933,456 |
| `model-00002.safetensors` | 1,054,421,664 |
| `model-00003.safetensors` | 1,021,194,672 |
| `model-00004.safetensors` | 1,021,194,712 |
| `model-00005.safetensors` | 1,021,194,712 |
| `model-00006.safetensors` | 1,021,194,712 |
| `model-00007.safetensors` | 1,021,194,712 |
| `model-00008.safetensors` | 1,021,194,712 |
| `model-00009.safetensors` | 1,021,194,712 |
| `model-00010.safetensors` | 1,021,194,712 |
| `model-00011.safetensors` | 1,021,194,712 |
| `model-00012.safetensors` | 1,021,194,712 |
| `model-00013.safetensors` | 1,020,872,712 |
| `model-00014.safetensors` | 976,120,856 |
| `model-00015.safetensors` | 1,071,683,928 |
| `model-00016.safetensors` | 1,068,246,672 |
| `model-00017.safetensors` | 292,211,040 |
| `model.safetensors.index.json` | 224,300 |
| `power.jsonl` | 2,787,279 |
| `processor_config.json` | 1,119 |
| `quantization_config.json` | 272 |
| `receipt.json` | 425,588 |
| `tokenizer.json` | 28,129,897 |
| `tokenizer_config.json` | 79,967 |
| `verification.json` | 425,588 |

</details>

### 4.5 The other `POINTLESS_CUSTOM_OR_OVERSIZED` repo

`ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` — **52.741 GB**, a single F16 GGUF.

The card is explicit: this is a “dequantized FP16 evaluation GGUF, not a bit-packed 4.5-bpw binary.” The `4.5018 bpw` figure describes the *modelled* codebook, while the file stores the reconstructed values as ordinary F16 tensors (808 tensors, 27.0B total params, 25.6B quantized linears). The bit-packed equivalent is stated on the card as **~14.82 GiB**. The file needs **>= 64 GB** of system or unified memory.

The research result is genuine: WikiText KL `0.017873 ± 0.000603` versus `0.031029 ± 0.001252` for the matched `Q4_K_M` control, i.e. 42.4% lower KL at a comparable modelled bitrate. But as a downloadable artifact it is strictly worse for a consumer than the Q4_K_M it beats: four times the size, no GPU fit, and it only runs where 64 GB of memory exists. The useful artifact would be the actual bit-packed GGUF (~14.8 GiB) plus its kernel; the F16 file is an evaluation vehicle.

### 4.6 Cross-cutting observations

- **Download is not runtime.** Several repos ship 2x the memory they need on disk: the two Inkling `.slqi` repos are 12.07 GB downloads for `6.12–6.18 GiB` runtime, and the two Qwen4 `.slqw` repos are 15.7–15.8 GB downloads for an 8 GB VRAM target (the extra is the CPU-mmap half). The cards mostly say so; the numbers are easy to misread in a repo listing.
- **Twin archives.** `Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs` and `...-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs` each contain one `inkling2_formb.slqi` of exactly `12,068,... B` with the same filename. I did not download 12 GB to compare hashes, so I cannot claim they are byte-identical, but if they are, one shared weights repo plus thin variant repos would halve that storage.
- **The abliteration fleet is the value.** 46 of 62 models need custom code, but most of those put a 20–31B model into an 8–24 GB envelope, which is the actual point of the work. `CUSTOM_LOADER_WITH_GAIN` is a compliment, not a criticism.
- **Drop-in is rare.** The 14 `DROP_IN_STANDARD` models are mostly LoRA adapters, micro-models and small fine-tunes (4.64 GB total). If drop-in compatibility matters to users, it is currently the exception rather than the default.

## 5. Systemic fix — `scripts/verify_hf_cards_clean.py`

A reusable, fail-closed linter now lives at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_cards_clean.py` (zero bare `assert`s).

- `--live` (default): reads the 67 repo IDs from `RENAME_EXECUTION_LOG_W18R2.json`, downloads each live `README.md` with retry/backoff, and checks every card. A fetch error is a failed card, never a skip.
- `--local DIR`: checks a staged directory of `*.md` cards (used here on `w18r3_work/cleaned`).
- `--expect N`: fails unless exactly N cards were checked (used with `67`).
- Checks: the four gate patterns, with the `Silicon Concordat` / `siliconcordat` heritage exemption applied at token level.
- Exit status is 0 only on `PASS (0/N)`; any hit, unreadable card or fetch failure exits non-zero.

Verified runs:

```
PASS (0/67) from scratch/lpi206_ml_campaign/w18r3_work/cleaned
PASS (0/67) from live Hugging Face
```

## 6. Honest limits

- The value classifications are judgements from repo metadata, file inventories and the cards' own documented footprints. I did not load and benchmark all 62 models; “gain” means documented, not independently re-measured here.
- Runtime figures (GiB, tok/s, VRAM) are quoted from the cards, which are the model authors' measurements, not re-run in this pass.
- The twin `.slqi` archives were compared by filename and byte size only, not hash.
- The 16/24/32 GB fit targets are arithmetic ceilings from parameter count with assumed KV headroom, not tested configurations.
- The gate is only as good as its regexes. The extra substring sweep covered the known blind spot (`sili` after `_` or a digit); other embedded spellings could still evade a pattern-based gate.
