# Wave 2 scout and tracker receipt

December 24, 2026 US/Central. Cost $0.00. Public HF API and pinned JSON metadata only. No weight bytes or GPU use. [Full candidate audit](WAVE2_LAPTOP_CANDIDATES_AUDIT.md)

## Ranked Wave 2 table

| Rank | Candidate | License | Factors → score | Laptop route |
|---:|---|---|---|---|
| 1 | Gemma 4 E4B | Apache-2.0 | 4 × 5 × 3.5 × 1 = 70 | Native W4/mixed. Official text GGUF is 4.80 GiB on disk. |
| 2 | Nanbeige4.3-3B **bonus** | Apache-2.0 | 3.5 × 5 × 3.75 × 1 = 65.625 | Native W4/mixed below 6 GiB at 8K, with a two-pass decoder. |
| 3 | Gemma 4 E2B | Apache-2.0 | 3 × 5 × 3.5 × 1 = 52.5 | Native W4/mixed. Official text GGUF is 3.12 GiB on disk. |
| 4 | Gemma 4 12B | Apache-2.0 | 4.5 × 3.5 × 3 × 1 = 47.25 | Near the 8 GiB ceiling. Start with text W4 or offload a few layers. |
| 5 | Inkling-2-Mini / Mini-Base | Apache-2.0 | 5 × 2 × 4.5 × 1 = 45 | W4 hybrid. A custom sub-2-bit native port has a plausible memory envelope. |
| 6 | Gemma 4 26B-A4B | Apache-2.0 | 4.5 × 2 × 3 × 1 = 27 | W4 hybrid. Sub-2-bit native is conditional on quality and kernels. |
| 7 | Raon-1-mini **bonus** | Apache-2.0 | 4 × 2 × 3 × 1 = 24 | W4 hybrid with a GPU budget below 6 GiB. Sub-2-bit native is marginal. |
| 8 | Muse Glimmer 1.5 / original 30B | Apache-2.0 | 5 × 1.5 × 2.5 × 1 = 18.75 | W4 hybrid. Sub-2-bit native has little room for retained precision or a draft model. |
| 9 | Gemma 4 31B | Apache-2.0 | 4.5 × 1 × 2.5 × 1 = 11.25 | W4 hybrid. Native at 8K misses the modeled budget. |
| 10 | Mistral 5 Nano / NemoChonk Nano preview | Mistral 5 Ecosystem Open Weight License | 5 × 0.5 × 4.5 × 0.4 = 4.5 | W4 exceeds combined RAM and VRAM. Sub-2-bit hybrid is a storage estimate. |

## Public HF checks and license receipts

- `google/gemma-4-*` returned 38 official repositories. All are ungated and list Apache-2.0. The audit lists each ID, revision, config/index result, and available file size. [Google author search](https://huggingface.co/api/models?author=google&search=gemma-4-&limit=500)
- Exact Mistral Nano repo spellings returned anonymous HTTP 401. The Mistral author listing and source-linked derivative metadata identify the public 95B-A7B NemoChonk preview. Its official filenames differ from the JSON allowlist. [Mistral author search](https://huggingface.co/api/models?author=mistralai&sort=createdAt&direction=-1&limit=45)
- Exact Glimmer searches resolved to `meta-models`. Author searches also covered `meta-llama`, `facebook`, and `meta`. Inkling searches covered `thinkingmachines` and `thinking-machines-lab`. Bonus screening used publisher and architecture-tag searches with scope narrowed by date, exact checkpoint totals and license.

| Checked repo | License advertised by HF | Evidence |
|---|---|---|
| [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/api/models/thinkingmachines/Inkling-2-Mini) | apache-2.0 | fixed-loop target |
| [`thinkingmachines/Inkling-2-Mini-Base`](https://huggingface.co/api/models/thinkingmachines/Inkling-2-Mini-Base) | apache-2.0 | fixed-loop base |
| [`thinkingmachines/TML-d24-varloop-research`](https://huggingface.co/api/models/thinkingmachines/TML-d24-varloop-research) | apache-2.0 | variable-loop research reference |
| [`thinkingmachines/Inkling-2-Small`](https://huggingface.co/api/models/thinkingmachines/Inkling-2-Small) | apache-2.0 | oversize same-family release |
| [`mistralai/NemoChonk-Nano-95B-A7B-Preview`](https://huggingface.co/api/models/mistralai/NemoChonk-Nano-95B-A7B-Preview) | other (`mistral-5-ecosystem-open-weight-license`) | official public weight preview |
| [`botdevhq/Mistral-5-Nano-95B-MLX-Lossless`](https://huggingface.co/api/models/botdevhq/Mistral-5-Nano-95B-MLX-Lossless) | other (`mistral-5-ecosystem-open-weight-license`) | source-linked conversion config and index |
| [`jesdga/Mistral-5-Nano-Basalt`](https://huggingface.co/api/models/jesdga/Mistral-5-Nano-Basalt) | other (`mistral-5-ecosystem-open-weight-license`) | alias and base-model metadata |
| [`strata-engine/NemoChonk-Nano-95B-A7B-Preview-Strata`](https://huggingface.co/api/models/strata-engine/NemoChonk-Nano-95B-A7B-Preview-Strata) | other (`mistral-5-ecosystem-open-weight-license`) | derivative metadata |
| [`StillDeadcode/mistral-5-nano-iq8r-rtn`](https://huggingface.co/api/models/StillDeadcode/mistral-5-nano-iq8r-rtn) | other (`mistral-5-ecosystem-open-weight-license`) | derivative metadata |
| [`willyb23/Mistral-5-Nano-95B`](https://huggingface.co/api/models/willyb23/Mistral-5-Nano-95B) | apache-2.0 | third-party license label, distinct from original |
| [`meta-models/Muse-Glimmer-30B`](https://huggingface.co/api/models/meta-models/Muse-Glimmer-30B) | apache-2.0 | original checkpoint |
| [`meta-models/Muse-Glimmer-1.5-30B`](https://huggingface.co/api/models/meta-models/Muse-Glimmer-1.5-30B) | apache-2.0 | 1.5 checkpoint |
| [`meta-models/Muse-Glimmer-1.5-30B-INT4`](https://huggingface.co/api/models/meta-models/Muse-Glimmer-1.5-30B-INT4) | apache-2.0 | official 1.5 INT4 |
| [`meta-models/Muse-Glimmer-1.5-30B-NVFP4`](https://huggingface.co/api/models/meta-models/Muse-Glimmer-1.5-30B-NVFP4) | apache-2.0 | official 1.5 NVFP4 |
| [`meta-models/Muse-Glimmer-1.5-30B-GGUF`](https://huggingface.co/api/models/meta-models/Muse-Glimmer-1.5-30B-GGUF) | apache-2.0 | official 1.5 GGUF |
| [`meta-models/Muse-Glimmer-1.5-30B-assistant`](https://huggingface.co/api/models/meta-models/Muse-Glimmer-1.5-30B-assistant) | apache-2.0 | official DFlash2 assistant |
| [`Nanbeige/Nanbeige4.3-3B`](https://huggingface.co/api/models/Nanbeige/Nanbeige4.3-3B) | apache-2.0 | ranked bonus |
| [`KRAFTON/Raon-1-mini`](https://huggingface.co/api/models/KRAFTON/Raon-1-mini) | apache-2.0 | ranked bonus |
| [`nvidia/Nemotron-Labs-Cascade-3-30B-A3B`](https://huggingface.co/api/models/nvidia/Nemotron-Labs-Cascade-3-30B-A3B) | other (`openmdw-1.1`) | screened out at 31,577,937,344 |
| [`nvidia/NVIDIA-Nemotron-3.5-Bolt-E2B-BF16`](https://huggingface.co/api/models/nvidia/NVIDIA-Nemotron-3.5-Bolt-E2B-BF16) | other (`openmdw-1.1`) | custom license |
| [`LiquidAI/LFM3-1.7B`](https://huggingface.co/api/models/LiquidAI/LFM3-1.7B) | other (`lfm1.0`) | October repository, custom license |
| [`ibm-granite/granite-switch-4.2-preview`](https://huggingface.co/api/models/ibm-granite/granite-switch-4.2-preview) | apache-2.0 | dual-stream attention and conditional adapters |
| [`allenai/DR-Tulu2-4B`](https://huggingface.co/api/models/allenai/DR-Tulu2-4B) | apache-2.0 | publisher check for novel layer structure |
| [`Neuratal/yuki-nos1-205m-a10m-base`](https://huggingface.co/api/models/Neuratal/yuki-nos1-205m-a10m-base) | cc0-1.0 | experimental low-parameter model |

## Breakthrough Tracker

| Open tracker verified | Posting result |
|---|---|
| [Foundation-0/f0 issue 82](https://github.com/Foundation-0/f0/issues/82) | [One update comment](https://github.com/Foundation-0/f0/issues/82#issuecomment-8056063964) |
| [Moissanite-Labs/quant issue 140](https://github.com/Moissanite-Labs/quant/issues/140) | Checked open |
| [Moissanite-Labs/kernels issue 24](https://github.com/Moissanite-Labs/kernels/issues/24) | Checked open |

`verify_apros_gate.py --dupes` exited **0** before posting and after re-fetching the live comment. Both runs reported **0 failures** and **1 A8 paragraph-length warning**. The gate treated the adjacent Markdown bullets as a single 1,263-character paragraph. A separate text sweep found no disallowed tracking IDs, local home paths, or secret patterns. The required disclosure is the last line. The API response body matched the submitted file byte for byte.
