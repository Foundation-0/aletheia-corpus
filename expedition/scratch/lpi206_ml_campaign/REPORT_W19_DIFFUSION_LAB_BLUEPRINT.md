# W19-DIFFUSION-PORTAL — Open-Weight Diffusion Landscape, Law-5 Operator Unification & From-Scratch Architecture Lab Blueprint

**Task `LPI-230`** · campaign `lpi206_ml_campaign` · probe date **2026-12-20** · local host `31 GiB RAM`, `16` cores, `NVIDIA GeForce RTX 3080 Laptop GPU 8192 MiB` (live probe; the diffusion experiments themselves are not run here).
**Status:** Stage-0/Stage-1 blueprint complete. **Zero weight downloads. Zero paid spend. Zero bare `assert`s.** Every HF number below comes from metadata (card data, safetensors index metadata, repo file sizes) plus tiny text files (`config.json`, `README.md`); no `.safetensors`/`.bin`/`.pt` payload was fetched.

---

## 0. Verdict in one paragraph

Open-weight diffusion is now a **three-family landscape**: (i) masked/block discrete diffusion LLMs from `0.17B` study models up to `103B` MoE flagships, with a genuine `7–8B` local tier (`Dream-7B`, `LLaDA-8B`, `SDAR-8B`, `DiffuCoder-7B`); (ii) continuous flow-matching image/video transformers from `600M` to `32B`; (iii) scientific diffusion transformers for molecules and PDEs (`chai-1`, `BoltzGen`, `OpenFold3`, `Poseidon`, `aion`). The PI's intuition is **half theorem, half aesthetic**: the Gaussian-channel denoiser is *exactly* our Woodbury–Tikhonov spectral resolvent (`λ = σ²/α²`), the time marginalization is *exactly* a Schur complement, and the softmax–Hellinger curvature is *exactly* `¼` Fisher while a continuous velocity readout has *zero* curvature. But "closer to reality" is not a predicate: the exact obstructions are non-Gaussian score nonlinearity, the factorized-marginal error of parallel unmasking (`χ² = 1` on the XOR coupling), and the step-vs-token compute trade. The best from-scratch laboratory is a matched `25M–124M` AR vs MDLM vs BD3LM sweep (`$12.13` on H200 at base assumptions, `53.4 h` on the 3080, `356 h` on M1 Max) plus a `15M–100M` flow-matching DiT suite on CIFAR-10 / Navier–Stokes / `S²` (`$13.07` core H200 sweep, `$18.15` with the 100M scale-up).

---

## 1. Method, provenance and hygiene

- **Metadata only.** `huggingface_hub` `HfApi.model_info` (card data, license, tags, safetensors index metadata), `HfApi.list_repo_tree` (exact file sizes), `HfApi.list_models` (discovery). Tiny text files (`config.json`, `README.md`) fetched over raw HTTPS. GitHub REST metadata (`stars`, `pushed_at`, `license`, `description`).
- **Census script:** `scripts/w19_hf_census.py` → `w19_hf_census.json` (44 model records, 12 config digests, 5 README probes, repo sizes).
- **GitHub metadata:** `w19_github_census.json`.
- **Compute arithmetic:** `scripts/w19_training_feasibility.py` → `w19/w19_training_feasibility.json` (exact integer FLOPs; wall-clock from stated effective TFLOP/s).
- **Operator verification:** `scripts/verify_diffusion_operators.py` → `w19/verify_run{1,2,3}.json`.
- **Portal interposition:** `w19/w19_portal_interpose.json` (SOP-19, 7 pillars, RAG over `cartography/epistemic_rag.sqlite`).
- **Hygiene:** no model weights were downloaded; no GPU/cloud job was launched; no money spent.

---

## 2. Live open-weight diffusion census (late 2026)

### 2.1 Discrete / masked diffusion language models (dLLMs) — study grade and mid tier

Parameter counts are from the safetensors index metadata unless marked `*`. `*` = HF metadata carries no parameter count; the figure is checkpoint bytes ÷ 4 (weight slots at fp32) and the dtype is **not** certified without opening the checkpoint.

| HF repo | Params | Weights | License | Architecture (from config metadata) | Stock runtime | 3080 8 GB | M1 32 GB |
|---|---:|---:|---|---|---|---|---|
| `louaaron/sedd-small` | `169.6M*` | 0.679 GB | undeclared | dDiT `12 blocks × 768`, 12 heads, vocab 50,257, OWT | SEDD repo (MIT) | yes | yes |
| `louaaron/sedd-medium` | `424.5M*` | 1.698 GB | undeclared | dDiT `24 × 1024`, 16 heads | SEDD repo | yes | yes |
| `kuleshov-group/mdlm-owt` | `169,627,250` | 0.679 GB | Apache-2.0 | MDLM DiT, vocab 50,258 | HF `fill-mask` / `dllm` | yes | yes |
| `kuleshov-group/bd3lm-owt-block_size4/8/16` | `169,627,250` each | 0.679 GB | Apache-2.0 | BD3LM block diffusion | `dllm` | yes | yes |
| `dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1` | `751,632,384` | 1.519 GB | Apache-2.0 | Qwen3-0.6B geometry `28 × 1024`, 16 heads / 8 KV, `a2d-qwen3` MDLM | `dllm` | yes | yes |
| `dllm-hub/Qwen3-0.6B-diffusion-bd3lm-v0.1` | `751,632,384` | 1.519 GB | Apache-2.0 | same geometry, BD3LM | `dllm` | yes | yes |
| `Efficient-Large-Model/Fast_dLLM_v2_1.5B` | `1,543,714,304` | 3.105 GB | Apache-2.0 | Qwen2.5-1.5B geometry `28 × 1536`, 12 heads / 2 KV, 32k ctx | Fast-dLLM kernels | yes | yes |
| `JetLM/SDAR-1.7B-Chat` | `2,031,739,904` | 4.075 GB | Apache-2.0 | Qwen3-1.7B geometry `28 × 2048`, 16 / 8 KV, SDAR (AR + block diffusion) | transformers `trust_remote_code`, vLLM/LMDeploy | yes | yes |

**Newer 2025–2026 `0.5B–3B` open dLLMs found:** `dllm-hub` 0.6B family, `Fast_dLLM_v2_1.5B`, `SDAR-1.7B`. `LLaDA2.x-mini` is *not* in this tier by total parameters (`16.26B` MoE, `1B` active) but is the cheapest way to run a modern MoE dLLM in 4-bit (`9.17 GB` MLX). `Mercury` (Inception Labs) has **no open weights** on HF in this pass — API-only; it is not a local candidate.

### 2.2 Flagship dLLMs (`7–8B+`)

| HF repo | Params | Weights | License | Architecture | Stock runtime | 3080 8 GB | M1 32/64 GB |
|---|---:|---:|---|---|---|---|---|
| `Dream-org/Dream-v0-Base-7B` | `7,615,616,512` | 15.236 GB | Apache-2.0 | `DreamModel`, `28 × 3584`, 28 heads / 4 KV, MLP 18,944, vocab 152,064, 131k ctx, mask 151,666 | transformers | 4-bit only | yes / yes |
| `Dream-org/Dream-v0-Instruct-7B` | `7,615,616,512` | 15.236 GB | Apache-2.0 | same | transformers | 4-bit only | yes / yes |
| `Dream-org/Dream-Coder-v0-{Base,Instruct}-7B` | `7,615,616,512` | 15.236 GB | Apache-2.0 | same | transformers | 4-bit only | yes / yes |
| `Dream-org/DreamOn-v0-7B` | `7,615,616,512` | 15.236 GB | Apache-2.0 | same | transformers | 4-bit only | yes / yes |
| `Dream-org/DreamReasoner-8B` | `8,190,735,360` | 16.398 GB | Apache-2.0 | Qwen3-8B geometry `36 × 4096`, 32 / 8 KV, 151,936 vocab | transformers | 4-bit only | yes / yes |
| `GSAI-ML/LLaDA-8B-Base` | `8,015,581,184` | 16.037 GB | MIT | LLaDA `32 × 4096`, MHA 32/32, MLP 12,288, vocab 126,464, 4k ctx, RoPE θ 500k | transformers `trust_remote_code` | 4-bit only | yes / yes |
| `GSAI-ML/LLaDA-8B-Instruct` | `8,015,581,184` | 16.037 GB | MIT | same | transformers | 4-bit only | yes / yes |
| `GSAI-ML/LLaDA-1.5` | `8,015,581,184` | 16.037 GB | MIT | same family | transformers | 4-bit only | yes / yes |
| `GSAI-ML/iLLaDA-8B-Instruct` | `8,250,462,208` | 16.513 GB | Apache-2.0 | LLaDA family | transformers | 4-bit only | yes / yes |
| `GSAI-ML/LLaDA-MoE-v2-30B-A3B-Instruct` | `31,781,497,856` | 63.573 GB | Apache-2.0 | 30B-A3B MoE dLLM | transformers | no | no / marginal |
| `inclusionAI/LLaDA2.0-mini` | `16,255,643,392` | 32.522 GB | Apache-2.0 | 16BA1B MoE, 256 experts top-8, `20 × 2048`, 16 / 4 KV, vocab 157,184 | transformers `trust_remote_code` | no | no / yes |
| `inclusionAI/LLaDA2.1-mini` | `16,255,643,392` | 32.522 GB (9.17 GB 4-bit MLX) | Apache-2.0 | same | transformers | no (4-bit 9.17 GB) | yes (4-bit) / yes |
| `inclusionAI/LLaDA2.2-mini` | `16,255,643,392` | 32.522 GB | Apache-2.0 | same | transformers | no | no / yes |
| `inclusionAI/LLaDA2.0-Uni` | `16,322,752,256` | 60.28 GB repo | Apache-2.0 | any-to-any MoE | transformers | no | no / marginal |
| `inclusionAI/LLaDA2.0-flash` / `2.2-flash` | `102,889,705,216` | 205.79 GB repo | Apache-2.0 | ~103B MoE dLLM | transformers | no | no / no |
| `JetLM/SDAR-8B-Chat` | `8,190,735,360` | 16.393 GB | Apache-2.0 | Qwen3-8B geometry `36 × 4096`, 32 / 8 KV | vLLM/LMDeploy | 4-bit only | yes / yes |
| `JetLM/SDAR-30B-A3B-Chat` | `30,532,122,624` | 61.085 GB | Apache-2.0 | 30B-A3B | vLLM/LMDeploy | no | no / marginal |
| `Efficient-Large-Model/Fast_dLLM_v2_7B` | `≈7.6B` (bf16 size; safetensors index reports only 333,312 — partial index, flagged) | 15.249 GB | Apache-2.0 | Qwen2.5-7B geometry, 32k ctx | Fast-dLLM | 4-bit only | yes / yes |
| `apple/DiffuCoder-7B-Base` | `7,615,616,512` | 15.236 GB | apple-amlr | `DreamModel`, card declares `base_model: Qwen/Qwen2.5-Coder-7B` | transformers | 4-bit only | yes / yes |
| `apple/DiffuCoder-7B-Instruct` / `-cpGRPO` | `7,615,616,512` | 15.236 GB | apple-amlr | same | transformers | 4-bit only | yes / yes |
| `rp-yu/Dimple-7B` | `8,317,863,936` | 16.641 GB | Apache-2.0 | 8.3B discrete-diffusion model | transformers | 4-bit only | yes / yes |

**Local-tier verdict:** the `0.17B–2B` dLLMs genuinely run on the RTX 3080 8 GB *unquantized*. The `7–8B` flagships do **not** fit in 8 GB at bf16 (`15–16.6 GB`); they fit at 4-bit (`≈3.8–4.2 GB` weights + overhead) and fit comfortably on M1 Max 32 GB. `LLaDA2.x-mini` (32.5 GB bf16) does not fit M1 Max 32 GB; its 4-bit MLX build (9.17 GB) does. The `103B` flash models need fp8 or multiple H200s; they are census entries, not local candidates.

### 2.3 Dream-vs-Qwen2.5: the controlled natural experiment against Paper 2 v2

The metadata-identical geometry is exact:

| Config field | `Dream-org/Dream-v0-7B` | `Qwen/Qwen2.5-7B` | identical |
|---|---:|---:|---|
| `hidden_size` | 3584 | 3584 | **yes** |
| `num_hidden_layers` | 28 | 28 | **yes** |
| `num_attention_heads` | 28 | 28 | **yes** |
| `num_key_value_heads` | 4 | 4 | **yes** |
| `intermediate_size` | 18944 | 18944 | **yes** |
| `vocab_size` | 152064 | 152064 | **yes** |
| `max_position_embeddings` | 131072 | 131072 | **yes** |
| `model_type` / `architectures` | `Dream` / `DreamModel` | `qwen2` / `Qwen2ForCausalLM` | no |
| `mask_token_id` | 151666 | absent | Dream-only |

**7/7 geometry fields identical.** The same holds for `DiffuCoder-7B` (card-declared `Qwen2.5-Coder-7B` base) and, separately, `SDAR-8B` vs `Qwen3-8B` (`4096/36/32/8/12288/151936`) and `Fast_dLLM_1.5B` vs `Qwen2.5-1.5B` (`1536/28/12/2/8960/151936`). **Honest boundary:** identical configs do not prove weight ancestry. The zero-download constraint forbids opening the checkpoints, so Stage-1 must run a weight-level ancestor test (embedding permutation/CKA, layer-wise alignment) before declaring Dream a "controlled natural experiment". It is currently a **metadata-certified architecture twin**, not a weight-certified finetune.

### 2.4 Continuous diffusion transformers and flow matching (image / video)

| HF repo | Params | Repo size | License | Family | 3080 8 GB | M1 32 / 64 GB | H200 141 GiB |
|---|---:|---:|---|---|---|---|---|
| `facebook/DiT-XL-2-256` | 675M (paper; HF metadata carries none) | 3.334 GB (`transformer` 3.0 GB fp32 + VAE 0.335) | CC-BY-NC-4.0 | DiT-XL/2, 28 layers, 1152 hidden, 16 heads, patch 2, 256px | yes (transformer) | yes / yes | yes |
| `danielgilo/fwdit-sit-xl-2-256` (third-party mirror) | `836,402,720` | 3.346 GB | MIT | SiT-XL/2, `fwdit` | yes | yes / yes | yes |
| `Efficient-Large-Model/Sana_600M_512px` | 600M class | 2.371 GB | Apache-2.0 | linear-attention DiT, `sana` runtime | yes | yes / yes | yes |
| `PixArt-alpha/PixArt-Sigma-XL-2-1024-MS` | `610,856,096` (transformer) | 21.832 GB (full pipeline incl. T5) | openrail++ | DiT + T5-XXL, diffusers | transformer yes; full pipeline no | yes / yes | yes |
| `stabilityai/stable-diffusion-3.5-medium` | `2,469,663,936` | 48.862 GB | Stability community ("other") | MMDiT + rectified flow | no (offload) | no / yes | yes |
| `black-forest-labs/FLUX.1-schnell` | `11,891,178,560` | 57.845 GB | Apache-2.0 | 12B rectified-flow transformer + T5/CLIP | no | no / marginal | yes |
| `black-forest-labs/FLUX.1-dev` | `11,901,408,320` | 57.886 GB | non-commercial | same | no | no / marginal | yes |
| `black-forest-labs/FLUX.2-klein-4B` | `3,875,544,576` | 23.740 GB | Apache-2.0 | 4B flow transformer | fp8 only | yes / yes | yes |
| `black-forest-labs/FLUX.2-dev` | `32,223,281,152` | 177.640 GB | non-commercial | 32B flow transformer | no | no / no | transformer yes (repo no) |
| `Efficient-Large-Model/SANA-Video_2.0_5B_720p` | ~5B | 17.872 GB | Apache-2.0 | video DiT | 4-bit only | yes / yes | yes |

### 2.5 Scientific / physics / molecular diffusion

| HF repo / GitHub | Params | Size | License | What it actually is | Local fit |
|---|---:|---:|---|---|---|
| `chaidiscovery/chai-1` / `chaidiscovery/chai-lab` (2.0k★) | not in metadata | 1.176 GB (`trunk` 633 MB + `diffusion_module` 477 MB) | Apache-2.0 | biomolecular structure prediction with a diffusion module | 3080 yes; M1 yes |
| `boltzgen/boltzgen-1` / `jwohlwend/boltz` (4.4k★) | not in metadata | 10.234 GB | MIT | Boltz biomolecular interaction / design diffusion | 3080 no; M1 32 yes |
| `OpenFold/OpenFold3` / `aqlaboratory/openfold-3` (951★) | not in metadata | 12.613 GB | Apache-2.0 | fully open AF3-based structure prediction with diffusion module | 3080 no; M1 32 yes |
| `camlab-ethz/Poseidon-B` | `157,729,988` | 1.263 GB | CC-BY-NC-4.0 | **SwinV2 PDE foundation model, not a diffusion transformer** | 3080 yes |
| `camlab-ethz/Poseidon-L` | `628,575,524` | 5.029 GB | CC-BY-NC-4.0 | same | 3080 yes |
| `polymathic-ai/aion-base` | `318,150,912` | 1.866 GB | MIT | any-to-any foundation model from Polymathic AI (physics-focused org) | 3080 yes |
| `polymathic-ai/aion-large` | `864,920,576` | 4.053 GB | MIT | same | 3080 yes |
| `gcorso/DiffDock` (1.6k★) | not in metadata | code | MIT | molecular docking diffusion | CPU/M1; 3080 |
| `jasonkyuyim/se3_diffusion` (428★) | not in metadata | code | MIT | SE(3) protein-backbone diffusion (FrameDiff) | 3080 yes |

**Candidate-list corrections (honest):** `Well` is a *dataset*, not a model, and did not surface as a model repo. `Poseidon` is a SwinV2 PDE foundation model, not a diffusion transformer. `Mercury` has no open weights. `SiT` has no official HF checkpoint surfaced; only a third-party mirror. `Boltz`/`Chai`/`OpenFold3`/`DiffDock`/`FrameDiff` are structure-prediction diffusion systems, not image generators.

### 2.6 Exact local-fit matrix (repo size vs device capacity)

Capacities: CPU `31 GiB = 33.29 GB`; RTX 3080 `8 GiB = 8.59 GB`; M1 Max `32 GB = 34.36 GB`, `64 GB = 68.72 GB`; H200 `141 GiB = 151.4 GB`. Fit thresholds used: 90% (discrete GPU/CPU), 80% (unified 32 GB), 85% (unified 64 GB), 90% (H200). `✓` fits, `◐` marginal/quantized/partial pipeline, `✗` does not fit.

| Model class | CPU 31 GiB | 3080 8 GB | M1 32 GB | M1 64 GB | H200 141 GiB |
|---|---|---|---|---|---|
| SEDD/MDLM/BD3LM 0.17B (0.68 GB) | ✓ | ✓ | ✓ | ✓ | ✓ |
| dllm-hub Qwen3-0.6B (1.52 GB) | ✓ | ✓ | ✓ | ✓ | ✓ |
| Fast-dLLM 1.5B (3.11 GB) | ✓ | ✓ | ✓ | ✓ | ✓ |
| SDAR-1.7B (4.08 GB) | ✓ | ✓ | ✓ | ✓ | ✓ |
| DiT-XL transformer (3.0 GB) | ✓ | ✓ | ✓ | ✓ | ✓ |
| Sana 600M (2.37 GB) | ✓ | ✓ | ✓ | ✓ | ✓ |
| Dream/LLaDA/SDAR/DiffuCoder/Dimple 7–8B (15.2–16.6 GB) | ✓ (slow) | ◐ 4-bit | ✓ | ✓ | ✓ |
| LLaDA2.x-mini 16B MoE (32.5 GB; 9.17 GB 4-bit) | ◐ no headroom (bf16) | ✗ (even 4-bit is 9.17 GB) | ✗ bf16 / ✓ 4-bit | ✓ | ✓ |
| SDAR-30B-A3B (61.1 GB) | ✗ | ✗ | ✗ | ◐ | ✓ |
| LLaDA-MoE 30B-A3B (63.6 GB) | ✗ | ✗ | ✗ | ◐ | ✓ |
| LLaDA2.0-flash 103B (205.8 GB bf16) | ✗ | ✗ | ✗ | ✗ | ◐ fp8 / multi-GPU |
| FLUX.1 (57.8 GB) | ✗ | ✗ | ✗ | ◐ | ✓ |
| SD3.5-medium full pipeline (48.9 GB) | ✗ | ✗ | ✗ | ✓ | ✓ |
| FLUX.2-klein-4B (23.7 GB) | ✓ | ◐ fp8 | ✓ | ✓ | ✓ |
| FLUX.2-dev full repo (177.6 GB) | ✗ | ✗ | ✗ | ✗ | ◐ (32B transformer alone ✓) |

**Worked inference estimate** (compute lower bound, `Dream-7B`, 256 tokens × 32 denoising steps): `2 × 7.616e9 × 256 × 32 = 1.248e14` FLOPs → H200 @400 TFLOP/s `0.31 s`; 3080 4-bit @15 TFLOP/s `8.3 s`; M1 Max @2 TFLOP/s `62 s`; CPU @0.05 TFLOP/s `≈42 min`. Real wall time is memory-bandwidth-bound and will be slower.

---

## 3. From-scratch training feasibility (15M–150M)

Exact FLOPs model: `C = 6ND + 12LdsD` (parameter term + attention term, forward+backward). Effective throughput assumptions are **explicit and not measured here**: RTX 3080 `20 TFLOP/s` base (10–35), M1 Max `3 TFLOP/s` (2–6, PyTorch MPS), H200 `400 TFLOP/s` (300–500, ≈40% MFU of 989 bf16). H200 price `$4.54/h` (task-stated).

### 3.1 Track D1 — matched AR vs MDLM vs BD3LM

Testbed: `25M` (`L6 d384`), `50M` (`L8 d512`), `124M` (`L12 d768`), all `s = 1024`. Token budgets `D = 10N` (lean) and `D = 20N` (standard).

| Size | Budget | Tokens | FLOPs | RTX 3080 h | M1 Max h | H200 h | H200 $ |
|---|---|---:|---:|---:|---:|---:|---:|
| 25M | D=10N | 250M | `4.458e16` | 0.619 | 4.128 | 0.031 | 0.141 |
| 25M | D=20N | 500M | `8.916e16` | 1.238 | 8.255 | 0.062 | 0.281 |
| 50M | D=10N | 500M | `1.752e17` | 2.433 | 16.219 | 0.122 | 0.552 |
| 50M | D=20N | 1.0B | `3.503e17` | 4.866 | 32.438 | 0.243 | 1.105 |
| 124M | D=10N | 1.24B | `1.063e18` | 14.764 | 98.425 | 0.738 | 3.351 |
| 124M | D=20N | 2.48B | `2.126e18` | 29.527 | 196.849 | 1.476 | 6.703 |

**Full lean sweep** (3 objectives AR/MDLM/BD3LM × 3 sizes × 1 seed): `3.848e18` FLOPs → **2.672 h / $12.13 on H200**, **53.4 h on the 3080**, **356.3 h on M1 Max**. At the pessimistic H200 throughput (300 TFLOP/s) the sweep is `$16.18`; at 500 TFLOP/s it is `$9.71`. The `$2–$15` envelope holds at base assumptions; the standard `D=20N` sweep is `$24.26` and should be trimmed to one size or one seed if the budget cap is hard.

### 3.2 Track D2 — continuous flow-matching DiT/SiT

| Run | Spec | Tokens | FLOPs | RTX 3080 h | M1 Max h | H200 h | H200 $ |
|---|---|---:|---:|---:|---:|---:|---:|
| D2a CIFAR-10 32px | 20M, L8 d384, 100 epochs | 2.56B | `3.314e17` | 4.602 | 30.681 | 0.230 | 1.045 |
| D2b Navier–Stokes 64² | 25M, L8 d512, 100 epochs | 16.384B | `3.282e18` | 45.587 | 303.911 | 2.279 | 10.348 |
| D2c `S²` point-config flow | 15M, L6 d384, 100 epochs | 5.12B | `5.333e17` | 7.407 | 49.378 | 0.370 | 1.681 |
| D2d CIFAR-10 32px scale-up | 100M, L12 d768, 200 epochs | 2.56B | `1.609e18` | 22.340 | 148.933 | 1.117 | 5.071 |
| **core sweep (a+b+c)** | | | `4.147e18` | 57.595 | 383.969 | 2.880 | **13.074** |

Adding the `100M` scale-up (D2d) costs `$5.07` more on H200 (`$18.15` for all four), still cheap; it is the only D2 run that tests the `100M` end of the requested `20M–100M` range.

**Practical read:** the 3080 is the zero-spend workhorse for `≤124M` training (one 124M run is ~15 h at `D=10N`) but a full D1 sweep is ~2.2 days. M1 Max is fine for inference and `≤25M` toy runs, not for sweeps (~15 days). H200 is the only sane place for the full sweeps, and both fit under `$15` at base assumptions.

---

## 4. Exact mathematical operator bridge (SOP-19 + Law 5 + SOP-27)

### 4.1 Theorem D1 — Tweedie–Tikhonov resolvent equivalence

**Statement.** Let `x₀ ~ N(0, Σ)`, `x_t = α_t x₀ + σ_t ε`, `ε ~ N(0, I)`, `Σ ≻ 0`. Then
`E[x₀|x_t] = α Σ (α²Σ + σ²I)⁻¹ x_t = α⁻¹(Σ + λI)⁻¹ Σ x_t`, with `λ = σ²/α²`,
and the posterior covariance is `Σ_post = Σ − α²Σ(α²Σ+σ²I)⁻¹Σ = (Σ⁻¹ + α²/σ² I)⁻¹`.

**Proof.** The joint covariance is `Cov(x₀,x_t) = αΣ`, `Var(x_t) = α²Σ+σ²I`; Gaussian conditioning gives the first form. For the second, divide the channel by `α`: `x_t/α = x₀ + (σ/α)ε`, so the posterior is the ridge/Tikhonov estimator with regularization `λ = σ²/α²`: `(Σ+λI)⁻¹Σ(x_t/α)`. The posterior covariance is the Woodbury identity `(Σ⁻¹ + λ⁻¹I)⁻¹ = Σ − Σ(Σ+λI)⁻¹Σ`. ∎

**In the eigenbasis** `Σ = Q diag(s) Qᵀ`: `R(λ) = Q diag(s_i/(s_i+λ)) Qᵀ`. Each mode is a first-order low-pass filter: `f_i(0) = 1`, `f_i` strictly decreasing in `λ`, order-preserving (`s_i > s_j ⇒ f_i > f_j`), and the half-power set is exactly `{s_i ≥ λ}`. So `λ(t) = σ_t²/α_t²` is a continuous Tikhonov path: at large `t` (large `λ`) only the dominant eigenspace survives (coarse); as `t→0` (`λ→0`) the fine modes switch on. **This is the exact sense in which the diffusion denoiser *is* our spectral resolvent** (Paper 1 / Paper 2 v2 RMSNorm Jacobian), not an analogy.

**Exact-Q verification (D1, 109 checks):** three SPD priors (2×2 full, 4×4 non-diagonal, 4×4 diagonal with distinct spectrum), rational `α, σ`; direct gain ≡ resolvent gain; direct posterior ≡ Woodbury posterior; `gain = (α/σ²)Σ_post`; filter identities, strict monotonicity in `λ`, spectral order preservation, half-power cutoff identity.

**RMSNorm as the rank-one instance (D2, exact):** `J_RMS = ρ⁻¹(I + xxᵀ/(dε))⁻¹ = ρ⁻¹(I − xxᵀ/(dρ²))`, `ρ² = ‖x‖²/d + ε`. This is the Sherman–Morrison resolvent with `A = I`, `u = x/√(dε)`. With `ε = 0` it is an exact projector with `Px = 0` (radial annihilation); with `ε > 0` the exact radial eigenvalue is `ε/ρ²` (shrinkage, not annihilation) and `P² = P − (ε/(dρ⁴))xxᵀ`. The adaLN-Zero residual `x + g(γx/ρ + β)` has radial eigenvalue `1 + gγε/ρ³` and tangential eigenvalue `1 + gγ/ρ`; at `g = 0` it is exactly the identity.

### 4.2 Theorem D2 — continuous vs discrete readout geometry discriminator

| Family | Attention | Norm | Readout | Exact curvature | Radial structure |
|---|---|---|---|---|---|
| AR LLM | causal | RMSNorm | softmax | **`¼` Fisher–Hellinger**, rank `d−1`, kernel `span{1}` | `P` rank-one resolvent; radial shrinks `ε/ρ²`, tangential fixed |
| Masked dLLM (`Dream`/`LLaDA`/`MDLM`) | bidirectional | iterative RMSNorm | softmax per step | `¼` Fisher at **each** of `T` steps | same `P` per block, then a remask projection resets coordinates |
| Continuous DiT/SiT | bidirectional | adaLN-Zero | **linear velocity** | **exactly `0` Hessian** | adaLN-Zero gate `g=0` ⇒ `J = I` exactly |

**Exact-Q verification (D6, 11 checks):** for `p = (1/2,1/3,1/6)` and three tangent vectors, `g_H = ¼ g_F` exactly (`g_F = Σv_i²/p_i`), `g_F > 0`; the Fisher pushforward identity `Σ v_i²/p_i = wᵀFw` for `v = Fw`; `F·1 = 0`; rank ≥ 2; the softmax readout Hessian `uᵀFw` equals `Σ p_i(u_i−ū)(w_i−w̄)` and is **nonzero**, while the linear velocity readout Hessian is **exactly zero**.

**Discriminator (falsifiable):** probe the readout Hessian on held-out logits. Zero ⇒ continuous velocity head. `¼` of the Fisher metric ⇒ softmax–Hellinger head. This separates RMSNorm geometry from Softmax–Fisher geometry with no architecture labels.

**Error propagation across denoising steps (structural, not proved).** Linearize one step: `J_step = M_{t+1} ∏_ℓ (I + c_ℓ P_ℓ)`, where `M` is the remask projection. Radial directions are in `ker P` (ideal `ε=0`) and are re-injected by the residual and by remasking; tangential directions are amplified by `∏(1+c_ℓ)`. The `¼` Fisher factor multiplies at every step, so curvature accumulates `T` times. Whether that helps or hurts is exactly what Track D1 must measure.

### 4.3 Fokker–Planck, probability-flow ODE, and Schur time marginalization

- **D5 (exact-Q):** VP process `f = −a/2`, `g² = a`; the probability-flow drift `A = fI + (g²/2)C⁻¹` satisfies `AC + CAᵀ = 2fC + g²I` exactly (the Gaussian Fokker–Planck/Lyapunov equation); `C = I` is stationary; the score-form drift `fI − (g²/2)∇log p` is identical.
- **D4 (exact-Q):** for the 3-step Markov chain `x₀ → x₁ → x₂` with rational `(α,σ)` on the unit circle, the joint `6×6` covariance has a precision matrix whose `(x₀,x₂)` block is **exactly zero** (Markov structure). The Schur complement for `x₀|x₂` equals the direct Tweedie posterior. The composed kernel `p(x₀|x₁)p(x₁|x₂)` has exactly the same mean map and covariance as the direct kernel `p(x₀|x₂)`.

### 4.4 Honest obstructions (Law 4 / Law 5)

1. **Non-Gaussian data breaks the global resolvent.** For multi-modal `p₀` the true score is nonlinear. The resolvent is exact only locally (score Jacobian / Laplace). Exact witness (D8): `V(x) = x⁴/4` gives Laplace slope `−3σ²x² = −3/4` at `x=1, σ=1/2`, but the exact Tweedie identity is `m′ = Var_post/σ² > 0`. A negative slope is impossible for a true posterior mean, so the Laplace resolvent is provably invalid off the mode.
2. **Parallel unmasking introduces factorized-marginal error.** Exact witness (D7): the XOR coupling has `Cov = 1/4`, `χ² = 1`, `TV = 1/2` against the product of its marginals. This is precisely why the AR chain rule exists: it is exact by construction, while parallel conditional independence is not.
3. **Continuous flow matching must bridge discrete symbols.** There is no continuous score on token sequences; you need a simplex/latent embedding or a discrete diffusion (SDAR is explicitly a hybrid AR+diffusion; BD3LM interpolates AR↔diffusion by block size).
4. **Compute, not ontology.** Diffusion spends `T` full-sequence forwards per sequence; AR spends `T` cached forwards. Revision is bought with compute.

### 4.5 SOP-19 portal interposition (7 pillars, live `epistemic_rag.sqlite`)

Command: `python3 -I -B tools/portal_ingest_interpose.py --title "Iterative stochastic reconstruction: Gaussian-channel resolvent, Fokker-Planck time marginalization, bidirectional factor graphs, adaptive normalization" --text "$(cat scratch/lpi206_ml_campaign/w19/w19_portal_input.txt)" --top-k 8 --json` → `w19/w19_portal_interpose.json` (byte-identical on rerun; exact input text pinned in `w19/w19_portal_input.txt`).
Result: **5/7 pillars hit**, `rag_available = true`, 8 RAG hits.

| Pillar | Score | Matched primitive (exact terms) | Archive nodes surfaced |
|---|---:|---|---|
| `pure_math_formal` | 3 | Schur complement; differential equation; lower bound | `track-s204-gemma4-farkas`, `astra:...b30_split_reflection_unlock` |
| `architecture_silicon` | 1 | spectral | `track-s164-fourier-mux-holosphere-v5`, `track-s126-holoemit...` |
| `bio_connectome` | 1 | continuous-time | `track-s162-malecns-wave22`, `track-s102-drosophila-malecns` |
| `optimization_quantization` | 1 | masked | `track-s77-mellin-glu-wsp`, `track-s31-aletheia-v22-society...` |
| `physical_engineering` | 1 | Fokker–Planck | `track-s21h-point-charges-lean`, `track-s37-entropy-smoothing` |
| `verification_swarm` | 0 | — | none → confirm N/A or check deeper primitive |
| `historical_heritage` | 0 | — | none → confirm N/A |

The two misses are honest: the diffusion-operator text has no governance/agent primitive and no classical-heritage primitive. Per the Law-5 guard these are **candidates only** until promoted by an exact operator or obstruction.

### 4.6 Verification receipt

- Script: `scripts/verify_diffusion_operators.py`, **159 exact `Fraction` checks across 8 check families**, `bare_asserts = 0`, `float_literals = 0` (self-audited via `ast` at runtime).
- Three runs, `-I -B`, `-I -O -B`, `-I -B -W error`: all `rc=0`, stderr `0` bytes, stdout **1441 bytes**, SHA-256 **`dad12eabe63fec96f2620fe17f60895dc0199653bf82c86cdf6235601f9eae65`** three times, `cmp` byte-identical.
- Output: `w19/verify_run1.json` … `verify_run3.json`.

---

## 5. SOP-27 peel (summary; full document `SOP27_WHY_PEEL_W19_DIFFUSION_BEDROCK.md`)

**Peel result:** "diffusion is closer to reality" survives only after three corrections: (i) noise is not the content (both families can be stochastic or deterministic); (ii) "parallel vs sequential" is a basis swap, with block diffusion interpolating the entire family; (iii) what survives is **revision as successive projection** onto a nested family of conditioning σ-algebras, exact Gaussian resolvent/Schur structure, and the `¼`-Fisher discrete readout versus zero-curvature continuous velocity readout.

**T1–T4 sieve:** T1 the sentence is aesthetic as stated; T2 "parallel/sequential" and "noisy/deterministic" die under basis swap; T3 the dual claim ("AR is closer to reality because it is causal and irreversible like thermodynamics") is equally defensible ⇒ the original sentence is not falsifiable, and the falsifiable replacement is a matched-compute NLL/arithmetic comparison; T4 certified bedrock = the seven exact operator statements, open boundary = global score nonlinearity, discrete bridging, and empirical inductive bias.

**Bedrock sentence:** diffusion is closer to a *well-posed inverse problem* (known channel, exact resolvent, Markov semigroup, Schur marginal, `¼`-Fisher readout); AR is closer to a *well-posed factorization problem* (exact chain rule, irreversible commit, KV-cache efficiency). Which bias wins on a given manifold is an experiment.

---

## 6. Top 3 concrete, falsifiable Stage-1 experiments

### Exp 1 — Local zero-spend probe (metadata → 0.68 GB local dLLM)
**Stage-0 (executed):** Dream-vs-Qwen2.5 geometry identity is **7/7 fields** (Table 2.3); DiffuCoder card-declares Qwen2.5-Coder-7B; SDAR-8B matches Qwen3-8B; Fast-dLLM-1.5B matches Qwen2.5-1.5B.
**Stage-1 (proposed, zero paid spend):** on the local 3080 / CPU, run `kuleshov-group/mdlm-owt` and `louaaron/sedd-small` (0.68 GB each) through the `dllm`/SEDD runtimes; instrument the per-block RMSNorm Jacobian eigenvalues (`ε/ρ²` radial, `1` tangential) and the softmax–Hellinger curvature factor; then, if a weight download is permitted in the next wave, run the weight-ancestry test for Dream vs Qwen2.5.
**Kill gates (pre-registered):**
- K1: Dream is called a "controlled natural experiment" only if all 7 geometry fields match (**already PASS**) **and** a weight-level ancestor statistic exceeds its permutation null by `≥5σ`; otherwise it is downgraded to "architecture twin".
- K2: if the measured radial eigenvalue of a residual block is outside `[1, 1+gγε/ρ³]` by more than bf16 roundoff, the radial/tangential geometry claim is falsified.
- K3: if the measured Hellinger curvature factor on the softmax readout is not `¼` within `1e-3`, Theorem D2's discriminator is falsified.

### Exp 2 — From-scratch innovation sandbox (our own architecture)
**Design:** matched `25M–50M` testbed, three objectives (AR, MDLM, BD3LM-32) on identical tokens (FineWeb/OpenWebText subset + a synthetic arithmetic/algorithmic panel), applying four verified innovations: ReLU² PSD FFN (removes SwiGLU gate switches), value-residual skip paths, Tikhonov-resolvent / tangential-conditioned residual blocks, Kronecker-preconditioned training/pruning.
**Budget:** lean sweep `$12.13` H200 (2.672 h), or `53.4 h` on the 3080, `356 h` on M1 Max (exact §3.1).
**Kill gates:**
- K1 (objective): if MDLM/BD3LM ELBO NLL is worse than AR by `> 0.10 nats/token` at matched params/tokens/compute, drop diffusion as the pretraining objective for this data manifold.
- K2 (FFN): if ReLU² is worse than SwiGLU by `> 0.02 nats` on **both** AR and diffusion at matched params, drop the ReLU² innovation for this axis.
- K3 (tangential residual): define radial leakage `ℓ = ‖P x‖ / ‖x‖` on held-out residual activations. If the tangential-conditioned block does not reduce `ℓ` by `≥2×` versus baseline at equal validation loss, the conditioning claim is falsified.
- K4 (Kronecker preconditioner): if it does not reach the same loss in `≤0.8×` the optimizer steps, drop it.
- K5 (arithmetic panel): if diffusion beats AR by `≥5` points on the synthetic arithmetic panel while losing `≤0.05 nats` of NLL, that is a positive Stage-2 signal (the "iterative constraint satisfaction" hypothesis); otherwise the hypothesis is dead for this testbed.

### Exp 3 — Exact physics/math manifold test
**Design:** from-scratch continuous flow-matching DiT (`15–25M`) on (a) 2D Navier–Stokes `64²`, (b) reaction–diffusion, (c) `S²` point configurations, with exact conservation-law checks (energy, enstrophy, total mass) and radial/tangential perturbation tomography.
**Budget:** D2b + D2c = `$12.03` H200 (`2.649 h`), or `53 h` on the 3080, `353 h` on M1 Max (exact §3.2).
**Kill gates:**
- K1 (conservation): the model's one-step predicted field must conserve discrete invariants no worse than `2×` the numerical solver's own one-step drift; otherwise the flow-matching model has not learned the physics.
- K2 (tomography): radial perturbations of the activation must produce `< 1/10` of the tangential response at the RMSNorm output; otherwise radial annihilation is falsified.
- K3 (exact score Jacobian): on a Gaussian-mixture toy with rational parameters, the estimated score Jacobian must match the exact analytic value within `5%` relative error at `N ≥ 10⁵` samples; otherwise the estimator is too noisy to certify anything.
- K4 (beats persistence): if the model does not beat a persistence baseline on one-step MSE by `≥2×`, the experiment says nothing about operator learning.

---

## 7. Limits, corrections, and what would kill the direction

- **Zero-download limit:** weight-level ancestry (Dream vs Qwen), actual SEDD dtype/param count, and DiT EMA composition are *not* certified. They are flagged, not guessed.
- **Census is top-of-distribution, not exhaustive:** HF search returns the popular set; niche checkpoints exist. The `44` audited records are a representative slice, not the whole ecosystem.
- **Throughput assumptions:** the wall-time table is exact arithmetic on *assumed* TFLOP/s. Real 3080/M1/H200 MFU for these small models must be measured in Stage 1; the table gives the scenario range so the conclusion is not fragile.
- **"Closer to reality" remains unfalsifiable as stated.** The falsifiable version is Exp. 2's matched-compute comparison. If diffusion fails K1/K5 there, the aesthetic intuition has no operational content on this manifold.
- **What would kill the direction:** (a) MDLM/BD3LM losing to AR by >0.1 nats at matched compute with no arithmetic advantage; (b) the readout Hessian discriminator not reproducing `¼` on real dLLMs; (c) the physics test failing K2 (no radial annihilation) on a real trained model.

---

## 8. Reproducibility

```bash
cd "$HOME/Projects/expedition/scratch/lpi206_ml_campaign"

# 1. HF metadata census (no weight downloads)
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B scripts/w19_hf_census.py

# 2. Exact operator verification, 3x
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  $HOME/.venvs/aletheia-gpu/bin/python3 $flags scripts/verify_diffusion_operators.py
done

# 3. Training-feasibility arithmetic
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B scripts/w19_training_feasibility.py

# 4. Turn-0 portal interposition
cd "$HOME/Projects/expedition"
python3 -I -B tools/portal_ingest_interpose.py \
  --title "Iterative stochastic reconstruction: Gaussian-channel resolvent, Fokker-Planck time marginalization, bidirectional factor graphs, adaptive normalization" \
  --text "$(cat scratch/lpi206_ml_campaign/w19/w19_portal_input.txt)" --top-k 8 --json
```

**Evidence files:** `w19_hf_census.json`, `w19_github_census.json`, `w19/w19_training_feasibility.json`, `w19/w19_portal_interpose.json`, `w19/verify_run{1,2,3}.json`, `SOP27_WHY_PEEL_W19_DIFFUSION_BEDROCK.md`, `RECEIPT_W19_DIFFUSION_PORTAL.md`.
