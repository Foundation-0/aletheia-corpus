# W18-R1B Rename Blueprint (dry run, LPI-218)

Generated 2026-12-21T00:09:56Z. **No rename, move, create, delete or push was performed.** Phase 2 (`W18-R2`) executes from `RENAME_MANIFEST_W18R1.json`.

## Auth

- GitHub: `gh` as **ahrazzle** (keyring). Hugging Face: **ahrazzle** (user), member of **M-Labs** / Moissanite Labs.

## GitHub - Moissanite-Labs (139 repos, 541 open PRs)

| Old | New | Visibility | Archived | Open PRs | Local checkouts |
|---|---|---|---|---|---|
| `transverse-interp` | `interp` | public | no | 19 | 2 |
| `sili-vertical` | `vertical` | public | no | 1 | 0 |
| `siligemma` | `gemma` | public | no | 0 | 2 |
| `siliglimmer` | `glimmer` | public | no | 1 | 0 |
| `silikernels` | `kernels` | public | no | 9 | 6 |
| `sililoop` | `loop` | public | no | 1 | 1 |
| `siliquant` | `quant` | public | no | 30 | 9 |
| `siliqwen` | `qwen` | public | yes | 0 | 2 |
| `silisense` | `sense` | public | no | 2 | 1 |
| `silistack` | `stack` | public | no | 1 | 1 |
| `silitok` | `tok` | public | yes | 0 | 1 |
| `silitrain` | `train` | public | no | 3 | 1 |
| `silqing` | `qing` | public | no | 0 | 1 |

- Collisions: **0** (checked against all 139 existing names and among proposed names).
- `transverse-interp` -> `interp` also gets a description update (general interpretability hub).
- Kept deliberately: `siliconcordat` + `siliconcordat-site` (heritage compound Silicon+Concordat, not a `sili-` prefix); all archived `*-certs` stubs; `exo*`, `weft*`, `holosphere`, `holoemit`, `hone`, `warp-drive`, `pc-wsc`, `ml-os`, `mlx` and other already-clean names.
- New repos recommended: **0** - `train` (ex-`silitrain`), `stack`, `quant` and `kernels` already cover the needs.

## Hugging Face - ahrazzle models (62)

| Old | New | Downloads | Likes | Upstream base |
|---|---|---|---|---|
| `ahrazzle/SiliGoedel-V3.3-SelectiveGDN-Joint1b46-NVFP4` | `ahrazzle/Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs` | 97 | 1 | PrincetonPLI/Goedel-Prover-V3 |
| `ahrazzle/SmolLM2-360M-Siliquant-A16-BlockH4-AdaptZeroCal-4.5bpw` | `ahrazzle/SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs` | 722 | 0 | HuggingFaceTB/SmolLM2-360M |
| `ahrazzle/Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw` | `ahrazzle/Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs` | 703 | 0 | Qwen/Qwen2.5-0.5B |
| `ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw` | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs` | 699 | 0 | Qwen/Qwen2.5-1.5B |
| `ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-4.5bpw` | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-4.5bpw-mlabs` | 694 | 0 | Qwen/Qwen2.5-3B |
| `ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-Sqrt-4.5bpw` | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-Sqrt-4.5bpw-mlabs` | 686 | 0 | Qwen/Qwen2.5-3B |
| `ahrazzle/Qwen2.5-3B-Siliquant-A16-ProjTypeUniform-ZeroCal-4.5bpw` | `ahrazzle/Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs` | 723 | 0 | Qwen/Qwen2.5-3B |
| `ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-3.0bpw` | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadSnake-3.0bpw-mlabs` | 717 | 0 | Qwen/Qwen2.5-3B |
| `ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-p0375-4.5bpw` | `ahrazzle/Qwen2.5-3B-A16-BlockH4-QuadLPT-p0375-4.5bpw-mlabs` | 828 | 1 | Qwen/Qwen2.5-3B |
| `ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw` | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs` | 716 | 0 | Qwen/Qwen2.5-1.5B |
| `ahrazzle/SmolLM2-360M-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw` | `ahrazzle/SmolLM2-360M-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs` | 748 | 0 | HuggingFaceTB/SmolLM2-360M |
| `ahrazzle/aletheia-scribe-0.5b` | `ahrazzle/Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs` | 734 | 0 | Qwen/Qwen2.5-0.5B |
| `ahrazzle/aletheia-weaver-0.5b` | `ahrazzle/Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs` | 768 | 0 | Qwen/Qwen2.5-0.5B |
| `ahrazzle/aletheia-prover-0.5b` | `ahrazzle/Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs` | 736 | 0 | Qwen/Qwen2.5-0.5B |
| `ahrazzle/holosphere-v2-cayleysu2-15m` | `ahrazzle/Holosphere-v2-CayleySU2-15M-mlabs` | 525 | 0 | - |
| `ahrazzle/holosphere-v3-unified-sm86-15m` | `ahrazzle/Holosphere-v3-Unified-sm86-15M-mlabs` | 344 | 0 | - |
| `ahrazzle/holosphere-v4-monarch2-sm86-15m` | `ahrazzle/Holosphere-v4-Monarch2-sm86-15M-mlabs` | 363 | 0 | - |
| `ahrazzle/SiliQwen-1.0` | `ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs` | 788 | 0 | Qwen/Qwen2.5-1.5B |
| `ahrazzle/SiliGemma-4-E2B-FormA` | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs` | 932 | 0 | google/gemma-4-E2B-it |
| `ahrazzle/SiliGemma-4-E2B-FormB-Native` | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs` | 896 | 0 | google/gemma-4-E2B-it |
| `ahrazzle/SiliGemma-1.0` | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs` | 441 | 0 | google/gemma-4-E2B-it |
| `ahrazzle/SilInkling-2-Mini-FormA` | `ahrazzle/Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs` | 1222 | 1 | thinkingmachines/Inkling-2-Mini |
| `ahrazzle/SilInkling-1.0` | `ahrazzle/Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs` | 409 | 1 | thinkingmachines/Inkling-2-Mini |
| `ahrazzle/SiliGemma-2.0` | `ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs` | 720 | 0 | google/gemma-4-E2B-it |
| `ahrazzle/SiliSphere` | `ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs` | 341 | 0 | - |
| `ahrazzle/SiliQwen-2.0` | `ahrazzle/Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs` | 187 | 0 | Qwen/Qwen2.5-1.5B-Instruct |
| `ahrazzle/SilInkling-2.0` | `ahrazzle/Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs` | 308 | 0 | thinkingmachines/Inkling-2-Mini |
| `ahrazzle/SiliGemma-3.0` | `ahrazzle/Gemma-4-E4B-it-Hadamard-SECDED-KVCompression-v3-mlabs` | 244 | 0 | google/gemma-4-E4B-it |
| `ahrazzle/SiliQwen-3.0` | `ahrazzle/Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs` | 40 | 0 | Qwen/Qwen2.5-1.5B-Instruct |
| `ahrazzle/SiliSphere-2.0` | `ahrazzle/Holosphere-v6-Quaternion-Cayley-SECDED-mlabs` | 253 | 0 | - |
| `ahrazzle/aletheia-operator-fingerprint` | `ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs` | 47 | 0 | - |
| `ahrazzle/aletheia-steelman-lens` | `ahrazzle/Aletheia-SteelmanLens-INT8-mlabs` | 43 | 0 | - |
| `ahrazzle/aletheia-lean-triage` | `ahrazzle/Aletheia-LeanTriage-INT8-mlabs` | 53 | 0 | - |
| `ahrazzle/aletheia-homing-cx` | `ahrazzle/Aletheia-HomingCX-INT8-mlabs` | 46 | 0 | - |
| `ahrazzle/aletheia-harness-oracle` | `ahrazzle/Aletheia-HarnessOracle-INT8-mlabs` | 52 | 0 | - |
| `ahrazzle/aletheia-vacuity-radar` | `ahrazzle/Aletheia-VacuityRadar-INT8-mlabs` | 51 | 0 | - |
| `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` | `ahrazzle/Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs` | 965 | 1 | Qwen/Qwen4-35B-A3B |
| `ahrazzle/SiliGoedel-V3` | `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-v3-mlabs` | 1379 | 1 | PrincetonPLI/Goedel-Prover-V3 |
| `ahrazzle/siligptoss-20b-v2` | `ahrazzle/gpt-oss-20b-SLQW-v5-8GB-mlabs` | 73 | 0 | openai/gpt-oss-20b |
| `ahrazzle/silimistral-24b-v2` | `ahrazzle/Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs` | 108 | 0 | mistralai/Devstral-Small-2-24B-Instruct-2512 |
| `ahrazzle/siliqwen4-v2-b2pro` | `ahrazzle/Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs` | 134 | 0 | Qwen/Qwen4-35B-A3B |
| `ahrazzle/silinemotron35-30b-v2` | `ahrazzle/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs` | 122 | 0 | nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16 |
| `ahrazzle/silimuse-30b-v2` | `ahrazzle/Muse-Glimmer-30B-SLQW-v5-8GB-mlabs` | 133 | 0 | meta-models/Muse-Glimmer-30B |
| `ahrazzle/siligemma4-31b-v2` | `ahrazzle/Gemma-4-31B-it-SLQW-v5-8GB-mlabs` | 122 | 0 | google/gemma-4-31B-it |
| `ahrazzle/gemma-4-31b-it-orthtriad-lora` | `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs` | 57 | 0 | google/gemma-4-31B-it |
| `ahrazzle/muse-glimmer-30b-orthtriad-lora` | `ahrazzle/Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs` | 65 | 0 | meta-models/Muse-Glimmer-30B |
| `ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2` | `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs` | 5 | 0 | google/gemma-4-31B-it |
| `ahrazzle/caelis-v1` | `ahrazzle/Caelis-v1-CayleyMenger-mlabs` | 132 | 1 | - |
| `ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw` | `ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` | 1128 | 0 | google/gemma-3-27b-it |
| `ahrazzle/SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw` | `ahrazzle/Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs` | 82 | 0 | Qwen/Qwen3.5-9B |
| `ahrazzle/Hone-0-v2-600Cell-Muon-125M` | `ahrazzle/Hone-0-v2-600Cell-Muon-125M-mlabs` | 72 | 0 | - |
| `ahrazzle/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw` | `ahrazzle/Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs` | 47 | 0 | google/gemma-4-E4B-it |
| `ahrazzle/Hone-X-v3-50M-Byte` | `ahrazzle/Hone-X-v3-50M-Byte-mlabs` | 71 | 0 | - |
| `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit` | `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs` | 52 | 0 | Nanbeige/Nanbeige4.3-3B |
| `ahrazzle/SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit` | `ahrazzle/Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs` | 53 | 0 | Qwen/Qwen4-35B-A3B |
| `ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit` | `ahrazzle/Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs` | 49 | 0 | google/gemma-4-26B-A4B-it |
| `ahrazzle/SiliNanbeige-4.3-3B-v2` | `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs` | 93 | 0 | Nanbeige/Nanbeige4.3-3B |
| `ahrazzle/SiliGoedel-V3.1` | `ahrazzle/Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` | 58 | 0 | PrincetonPLI/Goedel-Prover-V3 |
| `ahrazzle/caelis-v2` | `ahrazzle/Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs` | 54 | 0 | ahrazzle/caelis-v1 |
| `ahrazzle/SiliGoedel-V3.2` | `ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` | 64 | 0 | PrincetonPLI/Goedel-Prover-V3 |
| `ahrazzle/SiliQwen4-35B-A3B-Joint1b46-NVFP4` | `ahrazzle/Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs` | 66 | 0 | Qwen/Qwen4-35B-A3B |
| `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral` | `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-mlabs` | 0 | 0 | meta-models/Muse-Glimmer-1.5-30B |

## Hugging Face - ahrazzle datasets (4)

| Old | New | Downloads | Likes |
|---|---|---|---|
| `ahrazzle/aletheia-specialists-s95-datasets` | `ahrazzle/Aletheia-Specialists-S95-mlabs` | 153 | 0 |
| `ahrazzle/qwen4-linguistic-tokenpage-ple` | `ahrazzle/Qwen4-Linguistic-Tokenpage-PLE-mlabs` | 171 | 0 |
| `ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset` | `ahrazzle/Muse-Glimmer-30B-OrthTriad-Offline-GRPO-mlabs` | 57 | 0 |
| `ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset` | `ahrazzle/Gemma-4-31B-it-OrthTriad-Offline-GRPO-mlabs` | 63 | 0 |

## Hugging Face - ahrazzle spaces (1)

| Old | New | Likes |
|---|---|---|
| `ahrazzle/halo-orthtriad-writeup` | `ahrazzle/Halo-OrthTriad-Writeup-mlabs` | 0 |

## HF checks

- Collisions: models **0**, datasets **0**, spaces **0** (within each repo_type).
- Total downloads preserved by move: **23504**; likes: **7**.
- `scope_check`: **0** non-ML / foreign repos found - all 67 are Moissanite Labs ML artifacts (no Bayt al-Hikma or heritage corpus to protect).
- Collections (6) are metadata, not repos; `move_repo` does not apply: `Previous Iterations`, `Best in Class (Custom Stack)`, `Frontier Architecture POCs`, `Specialist Micro-Models`, `Best in Class (Standard Stack)`, `Archival Data`.
- `move_repo` semantics: same repo id moved -> downloads, likes, git history preserved; old URL redirects while the old name is unused.

## Other GitHub orgs checked

- `Foundation-0`: 200 repos; sili/interp matches: silic0n, boolean-fourier-bent-resiliency-certs; action: none.
- `siliconcordat`: 6 repos; sili/interp matches: none; action: none.
- `aska-physical`: 58 repos; sili/interp matches: none; action: none.
- `Proven-Commons`: 42 repos; sili/interp matches: none; action: none.
- `ahrazzle`: 87 repos; sili/interp matches: none; action: none.

## Local checkouts

- 447 git checkouts with an origin remote under `[REDACTED_SECRET:unix_home_path]/Projects` and `[REDACTED_SECRET:unix_home_path]/hf-releases`; **27** point at repos being renamed (per-rename path lists are in the JSON manifest for `git remote set-url` in Phase 2).
