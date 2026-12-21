# HF Diffusion Models scout | 21 December 2026

## Collection and naming

- Live Hub audit: 61 public models, all ending in `-mlabs`. Examples: Goedel-Prover-V3-D4-E8-8GB-v3-mlabs, Holosphere-v6-Quaternion-Cayley-SECDED-mlabs and Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs.

- Existing public collections: Previous Iterations, Best in Class (Custom Stack), Frontier Architecture POCs, Specialist Micro-Models, Best in Class (Standard Stack), Archival Data. See [live namespace](https://huggingface.co/ahrazzle/collections).

- Created **Diffusion Models**, public and empty when read back. Slug `ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f`. [Collection](https://huggingface.co/collections/ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f)

- Description: "Diffusion and flow-based models for text, images and audio, including research prototypes and versions for local hardware." Local and live description both passed apros with zero failures/warnings.

## Local artifact inventory

| Artifact | Evidence and status |
|---|---|
| Stage 1 source | Stage 1, `dssc_stage1_cpp20/`: `dssc_stage1.cpp`, compiled ELF, `dssc_stage1_pyref.py`, `run_dssc_stage1.py`, `verify_dssc_stage1.py`, benchmark, science, audit and repeatability JSONs, audit seal, build log and three R4 outputs. Makefile/build tests in [foundation PR](https://github.com/Moissanite-Labs/diffusion/pull/2), open at eb00706e3e6ee6adf651777a80c66a25f2715794. |
| Trace files | Stage 1 binary pairs `{cpp20,pyref}_{A,B1,B2}.bin` are trace sidecars (106,173,440 / 4,600 / 675,594,240 bytes per engine). Stage 1 uses analytical fixtures and has zero learned checkpoints. |
| Stage 1 verification | Stage 1 receipt `RECEIPT_W19_CPP20_DSSC_STAGE1.md`: 100/100 gates, 66/66 engine mutant checks, exact parity, median 676x/757x/447x over the Python reference (A/B1/B2, eight cores). Three read-back stdout hashes match `3892a9ec160fd2b670e0f452bd8965393677b3aadf310eaa6f8790d71ae6a81f`. |
| Stage 2 source | Stage 2, `dssc_stage2_neural_cpp20/`: `dssc_stage2_neural.cpp`, compiled ELF, `verify_stage2_neural.py`, `run{1,2}.{json,splits,timing.json,log}`, `stage2_audit_results.json`, three R4 outputs/build log. Makefile and shell runner in [neural PR](https://github.com/Moissanite-Labs/diffusion/pull/3), open at 93f18b3f12c65aa3ecee1bb669e2d35b5361a7a8. |
| Neural models | N1 is a masked discrete bidirectional MLP, 73,312 FP32 parameters (293,248 bytes per seed). N2 is a residual velocity MLP, 61,392 FP32 parameters (245,568 bytes per seed/variant). Source confirms 16 state dimensions and four time features, with a 2D target ring embedded in 16D. |
| Weight export | **Checkpoint blocker:** training creates five N1 and ten N2 networks (vanilla and laminar across five seeds) in memory. Only weight fingerprints are serialized. No standalone weight files or loading/inference-only API found in the campaign, PRs or release staging. All 15 raw payloads would total 3,921,920 bytes. |
| Portability | Native Stage 2 uses explicit AVX-512 intrinsics and OpenMP. Stage 1 has a Python reference. Stage 2 has an audit driver. A scalar/ARM64 fallback and a standard-library Python inference wrapper remain to be built. |
| N1 verification | Stage 2 receipt `RECEIPT_W19_CPP20_DSSC_STAGE2_NEURAL.md`: 6/7 gates, two CPU reruns (12.13/13.56 s), zero split overlap. N1 cut constraint violations 51.80%, skipped 40.94% of eligible heads, but committed flips rose 15,775 vs 3,009 and exact recovery was 0/2,560. |
| N2 verification | N2: 29.84% lower endpoint MSE at 8 network evaluations, but equal-arc turn rose 0.003124 to 0.012242 and curl rose. Scope is synthetic modular constraints and annular transport. No claim about natural-language quality, image quality, or general smoothness. |
| Science and split hashes | Verified SHA-256: both science JSONs `bc13eb1c1d1c53a39f287db863d442d44cca78a1469541d0a9f6bd43eabea82f` and both split manifests `5333b5e1c1c2ccf1daf37e0f04af24f197603a58ac53c479b7d347cb2fd133d9`. |
| Audit hashes and replay | Audit JSON `bb7be30ae617e52ad1452ba0a5c349de4e99a23892b2234495a2c2b8ad921094`, three identical R4 outputs `a5e8c2f3fec8b101c61edcdff8a28dee2036bd1937992bb1a8c7bac0dfee1a6a`. Surprise replay: `scripts/verify_stage2_surprise_peel.py`, 537,983 exact checks per mode, see `RECEIPT_W20_STAGE2_SURPRISE_PEEL.md`. |
| Paper and source | Paper 3 v1, [Every Denoiser Is a Scan Cycle](https://github.com/Moissanite-Labs/diffusion/blob/3b6086b3dfe29c2a64e813e7b52dbafb6b9320e3/paper/v1/paper.pdf), open [preprint PR](https://github.com/Moissanite-Labs/diffusion/pull/4). Local checkout passed all nine SHA256SUMS entries. AlphaXiv held for v2. [Public MIT source repository](https://github.com/Moissanite-Labs/diffusion). |
| Release staging | Existing release root `~/hf-releases/` contains custom and compatible stacks. No DSSC directory or same-family diffusion ancestor in the live inventory or HF_MODEL_CATALOG. Publishing helper: `~/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh`. |

## Ranked open-weight targets
Live HfApi counts (downloads/likes), cards, architecture, safetensors metadata and quantization file listings, 21 Dec 2026. Rank weighs near-term feasibility, consumer demand and a measurable research gap. GB is decimal. Image/audio counts cover denoisers, with text encoders/VAEs additional.

| Rank / upstream | Downloads / likes | Exact params / license / tensor bytes | Consumer gap and proposed mlabs contribution |
|---|---:|---|---|
| 1. [dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1](https://huggingface.co/dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1) | 11,656 / 19 | 751,632,384, Apache-2.0, 1.503 GB BF16, A2DQwen3LMHeadModel | Stock masked diffusion at 256 steps. No exact-name 4-bit/GGUF/MLX found. DSSC synchronous remasking, bounded churn and PC-WSC 4-bit with CPU-compatible reference. |
| 2. [black-forest-labs/FLUX.2-klein-base-4B](https://huggingface.co/black-forest-labs/FLUX.2-klein-base-4B) | 629,160 / 214 | 3,875,544,576, Apache-2.0, 7.751 GB BF16, rectified-flow transformer | Encoder adds 8.045 GB, VAE 0.168 GB. Existing [GGUF Q4_K_M](https://huggingface.co/unsloth/FLUX.2-klein-base-4B-GGUF) 2.422 GB and [MLX 4-bit](https://huggingface.co/AITRADER/FLUX2-klein-base-4B-mlx-4bit). Test relaminarisation at matched quality against base and distilled 4-step variant, plus PC-WSC. |
| 3. [GSAI-ML/LLaDA-8B-Instruct](https://huggingface.co/GSAI-ML/LLaDA-8B-Instruct) | 73,668 / 364 | 8,015,581,184, MIT, 16.031 GB BF16, LLaDAModelLM | Full precision exceeds 8 GiB. Existing [diffuse-cpp Q4_K_M](https://huggingface.co/diffuse-cpp/LLaDA-8B-Instruct-GGUF) 5.466 GB supports a custom-runtime baseline. Compare DSSC against remasking at matched NFE/quality and quantify commit churn and memory. |
| 4. [Efficient-Large-Model/Fast_dLLM_v2_1.5B](https://huggingface.co/Efficient-Large-Model/Fast_dLLM_v2_1.5B) | 2,056 / 15 | 1,543,714,304, Apache-2.0, 3.087 GB BF16, Fast_dLLM_QwenForCausalLM | Block diffusion and KV caching already reduce work. Exact-name 4-bit/GGUF/MLX absent in search. Test DSSC within blocks, cache correctness, compatible PC-WSC. |
| 5. [Tongyi-MAI/Z-Image-Turbo](https://huggingface.co/Tongyi-MAI/Z-Image-Turbo) | 843,097 / 5,435 | 6,154,908,736, Apache-2.0, 24.620 GB FP32, ZImagePipeline DiT | Already distilled to 8 NFE, 16 GB vendor VRAM target. Existing [GGUF Q4_K_M](https://huggingface.co/unsloth/Z-Image-Turbo-GGUF) 3.850 GB and [MLX Q4](https://huggingface.co/deepsweet/Z-Image-Turbo-6B-MLX-Q4). Test 8/6/4 NFE and encoder offload, with quantization quality controls. |
| 6. [ACE-Music/acestep-v15-base](https://huggingface.co/ACE-Music/acestep-v15-base) | 9,483 / 75 | 2,393,872,518, MIT, 4.788 GB BF16, AceStepConditionGenerationModel | 50-step audio DiT with planner/VAE. [GGUF base Q4_K_M](https://huggingface.co/Serveurperso/ACE-Step-1.5-GGUF) 1.446 GB and [family MLX 4-bit](https://huggingface.co/mlx-community/ACE-Step1.5-MLX-4bit) exist. Test velocity solver at 50/25/12/8 NFE vs turbo with audio quality and duration controls. |

| Other targets | Evidence |
|---|---|
| [Dream-org/Dream-v0-Instruct-7B](https://huggingface.co/Dream-org/Dream-v0-Instruct-7B) | 33,308/166, Apache-2.0, 7,615,616,512 params, 15.231 GB, DreamModel, existing [GGUF](https://huggingface.co/bartowski/Dream-org_Dream-v0-Instruct-7B-GGUF). |
| [JetLM/SDAR-1.7B-Chat](https://huggingface.co/JetLM/SDAR-1.7B-Chat) | 2,370/8, Apache-2.0, 2,031,739,904 params, 4.064 GB BF16, SDARForCausalLM, no exact-name quant found. |
| [kuleshov-group/mdlm-owt](https://huggingface.co/kuleshov-group/mdlm-owt) | CPU fallback, 6,703/23, Apache-2.0, 169,627,250 params, 0.679 GB FP32, masked LM, no exact-name quant found. |
| Other searches | DiffuCoder uses Apple AMLR, Mercury search yielded unrelated models, SEDD main repos lack explicit licence tags. LLaDA2.0/2.1 mini total 16.26B. No DSSC scan-cycle release identified in sampled Hub results. Quant listings establish availability. End-to-end 8 GiB execution remains unverified. GGUF requires a diffusion-aware runtime for text. MLX requires validated bidirectional masking or appropriate image/audio pipeline. Peak memory includes activations, encoders, caches and runtime buffers. |

## Launch sequence and compute

| Release or resource | Evidence and status |
|---|---|
| Wave 1A | `dssc-baremetal-diffusion-poc-mlabs`, MIT subject to provenance review. Stage at `~/hf-releases/diffusion/dssc-baremetal-diffusion-poc-mlabs/`. Export all 15 FP32 tensors with deterministic seed/variant metadata, match stored fingerprints, reload and reproduce frozen-weight metrics. Add portable C++20 Makefile, inference-only CLI and Python wrapper. |
| Wave 1B | `Qwen3-0.6B-diffusion-mdlm-DSSC-mlabs`, Apache-2.0. Download the 1.503 GB checkpoint during staging, pin revision c8d24a3f4adaeef46881b450e1bf7d1005203bd7, inspect upstream custom code and compare original remasking with DSSC on fixed prompts and held-out text. CPU BF16/FP32 feasible, then local CUDA. Real-model transfer remains unverified. |
| Wave 2 text | `Qwen3-0.6B-diffusion-mdlm-DSSC-PCWSC-4bit-mlabs`, then LLaDA DSSC GGUF and Fast-dLLM compatible versions. Measure exactness, quality, per-token churn, NFE, latency and peak RAM/VRAM against upstream and available quant baselines. |
| Wave 2 continuous | FLUX.2-klein-base-4B, Z-Image-Turbo and ACE-Step v1.5. Test M3 minimum-jerk clock plus hyperviscosity, Reynolds-Orr damping, Helmholtz-Hodge curl removal and transverse damping as separate ablations. Compare fixed seeds and quality at equal NFE before reducing steps. Training-clock changes may require retraining. |
| Free/local | 31 GiB system RAM, RTX 3080 Laptop 8,192 MiB verified locally. CPU Stage 1/2 and small dLLM baselines now, quantized CUDA after validation. M1 Max for native ARM64/MLX parity and larger unified-memory pipelines. No M1 Max run performed. HF Spaces CPU-basic and quota-gated ZeroGPU listed in compute ledger. |
| Paid GPU | Reserve (ledger, read-only, last reconciled Dec 16): HF ~$26.98, Brev $8.0627, Daytona ~$299.60, Baseten ~$99.99, Nebius $25 cloud + ~$117.96 TF, Modal frozen. Anthropic $1,490.08 is non-ML only. Model repositories published: 0. Paid jobs submitted: 0. No credits spent. Cloud GPU only if full precision, retraining or controlled telemetry exceeds local capacity. |
| Release gates | root config, exact weight SHA-256, complete SHA256SUMS, licensed source and upstream notice for derivatives, research card with scope, energy telemetry status and disclosure, full-repo fetch, clean receipts and apros gate. Run the publishing helper in dry-run mode, then upload only after confirmation. Existing trace sidecars predate this audit and remain local. |
