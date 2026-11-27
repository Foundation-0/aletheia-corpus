# Track S183 (`EXP-Q77`) — Deep Architecture Excavation & Exact Pure-$\mathbb{Q}$ Hardware-Roofline Plan for `thinkingmachines/Inkling-2-Mini`

- **Track / Preregistration:** `TRACK-S183` / [`PREREG_W22_INKLING2_MINI.json`](PREREG_W22_INKLING2_MINI.json) (`EXP-Q77`)
- **Governance & Arithmetic:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU use, `0` weights downloaded into `expedition/`, `WEIGHTS=0`), pure Python 3 stdlib exact $\mathbb{Q}/\mathbb{Z}$ (`int` / `Fraction`, `0` IEEE-754 floats, `0` `ast.Div` `/`, `0` bare `assert`s), deterministic across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- **Verifier:** [`verify_s183_roofline.py`](verify_s183_roofline.py) (`det_sha256 = ecfcdd67ef97d5d3ff50d5a0e5021ed4f9809d1254bfa36a6c9e859b52a6542f`, `7/7` R5 negative controls, `PASS` on `KG-I2M-1..4`).

---

## 1. Exact Architecture Excavation (`thinkingmachines/Inkling-2-Mini`)

All model properties below are verified directly against:
1. Public Hugging Face API metadata (`config.json`, `model.safetensors.index.json`, `hf_quant_config.json`, `README.md`, `.eval_results/Inkling-2-Mini.yaml`, file tree),
2. Safetensors JSON headers (`148,408 B` main + `5,664 B` MTP) fetched via HTTP `Range` requests (`0` weight tensor downloads),
3. `transformers 5.24.0` installed reference implementation (`models/inkling2_loop/{configuration_inkling2_loop.py,modeling_inkling2_loop.py}` and `models/inkling2/modeling_inkling2.py`), cross-checked via PyTorch `meta`-device instantiation.

### 1.1 Exact Layer Topology & Looped Execution Graph (`Inkling2LoopForConditionalGeneration`)

- **Core Dimensions:** `hidden_size = 2304` ($\sqrt{2304} = 48$ exact), `num_hidden_layers = 24` physical layers, `vocab_size = 201024` (`unpadded_vocab_size = 200058`, **un-tied** `embed` and `unembed`), `max_position_embeddings = 1048576` (`1M` context), `final_logit_softcapping = 30.0`.
- **3-Pass Looped Middle Core (`core_start = 6`, `core_end = 18`, `num_passes = 3`, `gate_rank = 64`):**
  - Layers `0..5` (`6` pre-loop layers) execute once.
  - Layers `6..17` (`12` looped core layers) execute **`3` passes** with **shared physical weights**, restarting passes 2 and 3 from `(pre_loop_hidden_states, pre_loop_block_states)` while retrieving `4` messages per layer (`q, k, v, mlp`) from the previous pass via `Inkling2LoopMessageAttentionResidual` (`message_input`: `12 * 4 = 48` learned FP32 queries) and mixing them via rank-64 `Inkling2LoopMessageGate` modules:
    $$\tilde{h} = (1 - \tanh(W_{\mathrm{forget}} z)) \odot h + \tanh(W_{\mathrm{msg}} z) \odot m, \qquad z = W_{\mathrm{down}}([\mathrm{RMSNorm}(h); \mathrm{RMSNorm}(m)]).$$
  - Layers `18..23` (`6` post-loop layers) execute once.
  - **Effective Depth:** `6 + 3 * 12 + 6 = 48` decoder layer applications per token (`2/1 = 2.0x` depth reuse; `3/1 = 3.0x` looped-core adapter leverage).
  - **Cache Topology (`modeling_inkling2_loop.py:1354-1357`):** `DynamicCache` appends **`24` extra cache layers** (`2 * 12`) for passes 2 and 3, creating **`48` logical cache entries** (`40` logical sliding-window + `8` logical full-attention layers, each carrying `2` attention tensors + `4` `conv1d` states of kernel size `4`).
- **Hybrid Attention + Short Causal Convolutions + Block Attention Residuals (`attn_res`):**
  - `20` sliding-window layers (`local_layer_ids = [0..4, 6..10, 12..16, 18..22]`, `sliding_window_size = 1024`) + `4` full-attention layers (`{5, 11, 17, 23}`), i.e., `1` global per `6` layers (`n_layers_per_attn_res_block = 6`).
  - `num_attention_heads = 24`, `num_key_value_heads = 8` (`3:1` GQA), `head_dim = 128`, gated attention output (`gate_attn`), per-head learned attention sinks (`attn_sink_proj`), conditioned relative position bias (`d_rel = 16`, `rel_extent = 1024`), Q/K L2 norm clipping (`qk_l2_clip_threshold = 22.6274`, `rel_l2_clip_threshold = 8.0`), log-position scaling (`n_floor = 8192`, `alpha = 1/10`), static depthwise `sconv` (`k=4`) on sliding K/V + dynamic input-projected `sconv` on global K/V + post-attention/post-MLP `sconv` (`conv1d`) on all `24` layers.
- **Sparse MoE Feed-Forward:** `128` routed experts per layer (`3,072` total experts), `top-8` (`1/16` sparsity), `n_shared_experts = 0`, `moe_intermediate_size = 1152` (`hidden_size / 2`), sigmoid scoring + `e_score_correction_bias` (FP32 buffer) + `route_scale = 8.0`, softcapped SwiGLU (`mlp_gate_softcap = 4.0`, `mlp_up_softcap = 25.0`).
- **Multimodal Vision + Optional MTP Head:**
  - `Inkling2VisionModel`: `23` ViT layers (`h=1024`, `16` heads, `mlp_ratio=4.0`, `patch=20`, `merge=2`, `posemb_grid=32`, `proj_hidden=4096`) = `318,256,128` params.
  - Separate `mtp.safetensors` (`635,801,416 B`): `3` RNN-Markov speculative layers (`h=2304`, `inter=9216`, `block_size=8`, `markov_rank=256`, `target_layer_ids=[5, 23, 41, 48]`) = `317,897,872` params.

### 1.2 Exact Parameter & Native Checkpoint Byte Reconciliation (`0` Byte Discrepancy)

| Component | Exact Params (`HF unpadded`) | Ckpt Dtype | Native Safetensors Bytes | Share of HF Params |
|---|---:|---|---:|---:|
| **MoE Experts `L00..L19` (`2,560` experts)** | `20,384,317,440` | `NVFP4` (`U8` + `F8_E4M3` + `F32` amax) | `11,466,199,200` | `77.253%` |
| **MoE Experts `L20..L23` (`512` experts)** | `4,076,863,488` | `MXFP8` (`F8_E4M3` + `U8` `[1,32]` scale) | `4,204,265,472` | `15.451%` |
| **Quantizable Text Attention (`wq/wk/wv/wo/gate/wr`, `24L`)** | `644,087,808` | `BF16` | `1,288,175,616` | `2.441%` |
| **Loop Controllers (`12L` $\times$ `4` rank-64 gates)** | `28,311,552` | `BF16` | `56,623,104` | `0.107%` |
| **MoE Routers (`24L` $\times$ `128` weights + `3,072` bias)** | `7,077,888` (+`3,072` buf) | `BF16` / `F32` | `14,168,064` | `0.027%` |
| **Non-Quant Attn (`sink/sconv/clip/rel_proj`) + Norms** | `10,238,976` | `BF16` | `20,477,952` | `0.039%` |
| **Block AttnRes (`56` queries) + Cross-Pass (`48` queries)** | `239,616` | `F32` | `958,464` | `0.001%` |
| **Token Embedding + Norm (`[201024, 2304]` + `[2304]`)** | `463,161,600` | `BF16` | `926,323,200` | `1.755%` |
| **Unembedding Head (`[200058, 2304]` HF / `[201024, 2304]` ckpt)** | `460,933,632` (+`2,225,664` pad) | `BF16` | `926,318,592` | `1.747%` |
| **Vision Tower (`23L` ViT + Merger)** | `318,256,128` | `BF16` | `636,512,256` | `1.206%` |
| **Main Checkpoint Total (`model-00001-of-00001.safetensors`)** | **`26,386,412,544`** (`26,388,641,280` ckpt) | Mixed `NVFP4/MXFP8/BF16/F32` | **`19,525,870,752`** (`19,526,019,168` w/ hdr) | **`100.000%`** |

- **Critical Clarification (`52 GiB` vs `19.53 GB`):** Dequantized to `BF16`, the `26.39B` model is **`52,772,825,088 B` (`49.15 GiB`, `52.77 GB`)** — explaining why naive `from_pretrained(..., dtype=bfloat16)` blows past `31 GiB` RAM into swap! On Hugging Face Hub, the checkpoint is natively pre-quantized (`NVFP4` for `L0..19` + `MXFP8` for `L20..23` + `BF16/F32` non-expert) at **`19,526,019,168 B` (`18.185 GiB`)**!
- **Exact Active Params per Token:**
  - `1` physical pass (`24L`, `top-8/128`): `1,528,823,808` expert + `654,458,112` non-expert = `2,183,281,920` decoder (`+ embed + unembed = 3,107,377,152`; `+ vision = 3,425,633,280`, matching README **`3.4B`**).
  - Each extra loop pass (`[6..17]`): `764,411,904` expert + `355,585,536` non-expert/gates/cross-pass = **`1,119,997,440`** (`~1.12B` vs README `~1.0B`).
  - `3`-pass effective active total: **`5,347,372,032`** text w/ vocab (`5,665,628,160` w/ vision, matching README **`5.4B`**).

### 1.3 Symmetric `thinkingmachines` HF Portfolio, `GGUF`, & Linked Repo Excavation (`SOP-18`)

| Repository | Architecture (`model_type`) | `h` / `L` / `E (top-k)` | Loop | Disk Size | Notes & Gating (`gated=False`, `apache-2.0`) |
|---|---|---|---|---:|---|
| **`thinkingmachines/Inkling-2-Mini`** | `Inkling2Loop` (`inkling2_loop`) | `2304` / `24` (`48` eff) / `128 (8)` | `[6,18) x 3` (`varloop=False`) | `20.19 GB` (`18.80 GiB`) | Target model; `NVFP4+MXFP8+BF16` + `mtp.safetensors` |
| `thinkingmachines/TML-d24-varloop-research` | `Inkling2Loop` (`inkling2_loop`) | `2304` / `24` / `128 (8)` | `[6,18) x 1..5` (`varloop=True`) | `20.19 GB` (`18.80 GiB`) | Open-weights variable-loop ablation (`1:2:6:2:1` midtrain); `93.4%` MRCR-256K @ 4 passes |
| `thinkingmachines/Inkling-2-Small` | `Inkling2` (`inkling2`) | `4608` / `48` / `384 (8)` | None | `393.51 GB` | `594B` total / `17B` active (`NVFP4`); `>= 500 GB` VRAM |
| `thinkingmachines/Inkling-2-Small-MXFP8` | `Inkling2` (`inkling2`) | `4608` / `48` / `384 (8)` | None | `622.83 GB` | `MXFP8` `[1,32]` `ue8m0` variant; `>= 800 GB` VRAM |
| `thinkingmachines/Inkling` | `Inkling` (`inkling_mm_model`) | `6144` / `66` / `256 (6+2s)` | None | `1,904.78 GB` | `975B` / `41B` active (`BF16`), also `-NVFP4` (`592.03 GB`) |
| `thinkingmachines/Inkling-Small` | `Inkling` (`inkling_mm_model`) | `4096` / `42` / `256 (6+2s)` | None | `531.94 GB` | `276B` / `12B` active (`BF16`), also `-NVFP4` (`170.76 GB`) |
| `unsloth/Inkling-2-Mini-GGUF` | GGUF (`Dynamic 3.1`) | `2304` / `24` / `128 (8)` | Fixed 3 passes | `7.76–22.87 GB` | `10` quants (`IQ1_S`..`Q8_K_XL`); requires `Mainline_Support` PR |
| `ggml-org/Inkling-2-Mini-GGUF` / `mlx-community/Inkling-2-Mini-4bit` | GGUF / MLX 4-bit | `2304` / `24` / `128 (8)` | Fixed 3 passes | `17.63 GB` (`IQ4_NL`) | Cached `M5 Pro` Splash 1.7.3 benchmark (`63.65–73.12 tok/s`) |
| `brandonmusic/Inkling2-mini-variable-looped-transformer-Flare` | `TML-d24-varloop` derivative | `2304` / `24` / `128 (8)` | Variable | Metadata/adapter | Community Flare fine-tune (`base_model: TML-d24-varloop`) |
| `github.com/thinking-machines-lab/*` | `tinker`, `tinker-cookbook`, `manifolds`, `batch_invariant_ops`, `inkling-verify` | — | — | Public GitHub | `inkling-verify` contains official DeepSWE/MMMU-Pro/HLE/NIAH eval harnesses; `manifolds` has modular manifolds code |

---

## 2. Exact Pure-$\mathbb{Q}$ Hardware Roofline on `31 GiB RAM + 8 GiB RTX 3080 sm_86`

Measured host hardware: `11th Gen Intel i9-11900H` (`8C/16T`, `AVX-512F/VNNI/VPOPCNTDQ`, `24 MiB` L3), `33,316,118,528 B` (`31.028 GiB`) RAM, `890,919,374,848 B` (`829.73 GiB`) free NVMe, `NVIDIA GeForce RTX 3080 Laptop GPU` (`8,192 MiB = 8,589,934,592 B` VRAM, `sm_86`, `356.68 GB/s` STREAM Triad).

### 2.1 `SiliQuant A_16 Block-H4` Exact Byte Breakdown (`3.0 bpw` & `4.5 bpw`)

Using `Track S165` / `SiliKernels` exact `g=128` packing (`3.0 bpw = 48 B / 128 w = 3/8 B/w`; `4.5 bpw = 72 B / 128 w` or `18 B / 32 w` SoA `= 9/16 B/w`, embedding `[16, 11, 4]` Extended Hamming SECDED inline at `0 B` extra parity; note `siliquant-hf-v1` archival `qham11+qquot+CSR` adds ~`0.91 bpw` metadata overhead whereas bare-metal `SiliNative` runtime uses exact `3.0` / `4.5 bpw`):

| Partition | Weights | `BF16` (`B`) | `SiliQuant A_16 3.0 bpw` (`B`) | `SiliQuant A_16 4.5 bpw` (`B`) | Placement on `8 GiB + 31 GiB` Stack |
|---|---:|---:|---:|---:|---|
| **MoE Experts (`3,072` total)** | `24,461,180,928` | `48,922,361,856` | **`9,172,942,848`** (`8.543 GiB`) | **`13,759,414,272`** (`12.815 GiB`) | Split: `HYST` hot VRAM + RAM cold pool |
| **Single Expert (`w13 + w2`)** | `7,962,624` | `15,925,248` | **`2,985,984`** (`2.848 MiB`) | **`4,478,976`** (`4.271 MiB`) | Atomic cache residency unit |
| **Quantizable Attn (`wq/k/v/o/g/r`)** | `644,087,808` | `1,288,175,616` | `241,532,928` (`230.3 MiB`) | **`362,299,392`** (`345.5 MiB`) | **100% Pinned in RTX 3080 VRAM** |
| **Small Backbone (`ctrl/gate/norm/sconv/res`)** | `38,795,520` | `78,076,416` (`BF16+F32`) | — (keep native) | — (keep native) | **100% Pinned in RTX 3080 VRAM** (`74.5 MiB`) |
| **Unembedding (`200,058 x 2304`)** | `460,933,632` | `921,867,264` | `172,850,112` | **`259,275,168`** (`247.3 MiB`) | **Pinned in VRAM** (`H1`: `4.5 bpw`, `H2`: `BF16`) |
| **Token Embedding (`201,024 x 2304`)** | `463,161,600` | **`926,323,200`** (`883.4 MiB`) | — (sparse lookup) | — (sparse lookup) | **Host RAM** (`4,608 B/tok` lookup) |
| **Text-Only Total (`H1: 4.5 bpw Attn/Unemb + 3.0 bpw Exp`)** | `26,068,159,488` | `52,136,312,832` | **`10,798,917,024`** (**`10.057 GiB`**) | `16,047,980,544` (`14.946 GiB` w/ H2) | **`<= 10.1 GiB` (`3.0 bpw`) / `<= 15.0 GiB` (`4.5 bpw`) — fits `100%` in RAM+VRAM!** |

- **Shard-by-Shard Streaming Quantization Feasibility:** Reading `model-00001-of-00001.safetensors` (`19.53 GB`) one layer at a time (`128` experts = `609 MiB` native NVFP4 $\to$ `1,944 MiB` temp BF16 $\to$ `364.5 MiB` `3.0 bpw` `A_16`) holds peak total RAM (including all quantized output weights + `512 MiB` headroom) to **`13,947,528,608 B` (`12.99 GiB <= 15 GiB`)** — zero swap thrash inside `31.03 GiB` RAM.
- **GPU-Pinned Shared Backbone + `HYST` Hot Expert Cache (`6.5 GiB = 6,979,321,856 B` usable VRAM cap at `T = 4,096` BF16 KV+Conv = `305,823,744 B` + `256 MiB` scratch):**
  - **`H1` (`4.5 bpw` Attn+Unembed = `699,650,976 B`):** Leaves `5,705,411,584 B` (`5.314 GiB`) $\implies$ pins **`1,910 / 3,072` experts (`62.17%`, `79/128` per layer)** at `3.0 bpw` (**Zipf-1 hit `91.16%`**) or **`1,273 / 3,072` (`41.44%`)** at `4.5 bpw`!
  - **`H2` (`4.5 bpw` Attn + `BF16` Unembed = `1,362,243,072 B`):** Leaves `5,042,819,488 B` (`4.696 GiB`) $\implies$ pins **`1,688 / 3,072` experts (`54.95%`, `70/128` per layer)** at `3.0 bpw` (**Zipf-1 hit `88.95%`**)!
  - **All cold experts (`~3.4–4.3 GiB`) remain 100% in Host RAM (`0` NVMe paging during decode)!**

### 2.2 Three-Path Execution Comparison & `Track S174` $N^*$ Physical Horizons

| Execution Path | Weight Footprint & Residency | Expected Decode Roofline / Status | Verification / Steering / SECDED Capability | Local Host Readiness |
|---|---|---|---|---|
| **Path A: Shard-Streamed `SiliQuant A_16` (`4.5 bpw` backbone + `3.0 bpw` MoE) + `SiliNative` (`sm_86`) + `AVX-512` Cold Experts** | `10.06 GiB` total text (`6.5 GiB` VRAM w/ `1,910` hot experts + `3.6 GiB` RAM cold + `0.86 GiB` embed) | **`104.71 tok/s`** (Zipf-1 `91.16%` hit, CPU `AVX-512` cold) to **`62.15 tok/s`** (`25%` cold CPU); **`41.86 tok/s`** (`25%` cold PCIe); **`167.41 tok/s`** ideal VRAM-only upper bound | Full `[16,11,4]` `1-LOP3+5-POPC` SECDED (`0 B` parity), `HYST_2` dwell (`-75.86%` chatter), `G-ALIGN-2` `Weft` tangent steering | **RECOMMENDED LOCAL ENGINE** (`CUDA 13.4` + `AVX-512` + `SiliKernels`/`SiliNative` verified on host) |
| **Path B: `unsloth/Inkling-2-Mini-GGUF` (`UD-IQ2_XXS` `8.49 GB`, `UD-Q2_K_XL` `9.14 GB`, `UD-IQ3_XXS` `11.66 GB`)** | `8.49–11.66 GB` + `mmproj` (`0.64 GB`); fits RAM+VRAM offload (`-ot exps=CPU`) | Baseline anchor only; `ggml-org` `IQ4_NL` hits `48.6–66.7 tok/s` on `M5 Pro 64 GB` unified mem (not `8 GiB` PCIe) | `0` SECDED, `0` `SiliNative` tangent hooks; `Q2_K_XL` `0.0595` KLD (`91.6%` top-1), `IQ3_XXS` `0.0269` KLD (`94.7%`) | **NOT INSTALLED** (`llama-cli`/`llama-server`/`ollama` absent; requires building mainline `llama.cpp`) |
| **Path C: `commandcode` Hosted `thinkingmachines/inkling-2-mini`** | `0 B` local VRAM, `0 B` local RAM, `0 B` NVMe weights | Remote API throughput (full native precision, `1M` context, `79.2%` SWE-Bench Verified) | **Zero-VRAM teacher / reference / oracle baseline**; cannot inspect/quantize/steer local weights | **READY NOW** (`Command Code v1.93.4` authenticated; `thinkingmachines/inkling-2-mini` live in `--list-models`) |

**Certified `Track S174` $N^*$ Physical-Horizon Crossovers (Pure-$\mathbb{Q}$):**
1. **Cold-Expert Compute Placement Crossover $B^*$ (`CPU AVX-512` vs `PCIe Gen4 -> GPU`):** At `B=1` decode, transferring `1` cold `3.0 bpw` expert (`2.986 MB`) across `16 GB/s` PCIe + GPU read takes `~195 us`, whereas executing `7.96M` ops on host `AVX-512` (`70 Gw/s`) takes `~114 us` and returns only `4,608 B` (`648x` less PCIe traffic!). **Exact integer crossover $B^* = 2$** (`978285/570688`): **`AVX-512` CPU cold-expert execution strictly beats PCIe weight shipping at $B = 1$ decode**, while **PCIe upload + batched GPU GEMM wins for prefill $B \ge 2$**.
2. **48-Logical-Layer KV Cache Horizon vs `HoloSphere-V4`:** At `T = 1,048,576` (`1M`), `8` looped full-attention layers require `34,359,738,368 B` (`32.00 GiB`) + `160 MiB` sliding + conv = **`34,531,344,384 B` (`32.16 GiB`) > `31.03 GiB` RAM** (forced off-RAM spill), crossing `HoloSphere-V4`'s constant `610,308 B` state at **`T^* = 19` tokens**.
3. **3-Pass Loop Quantization Noise Gate (`Track S96`):** $G_3(\rho) = 1 + \rho + \rho^2$ exceeds `2` past $\rho_* = (\sqrt{5}-1)/2$ (`G_3(3/5) = 49/25 < 2` vs `G_3(5/8) = 129/64 > 2`), explaining why `Inkling-2-Mini` kept exit layers `20..23` in `MXFP8` while using `NVFP4` on `0..19` — motivating **`SiliQuant` mixed-rate (`4.5 bpw` backbone + exit `L20..23` vs `3.0 bpw` `L0..19` experts)**.

---

## 3. Portal Interposition & Cross-Track Synergy (`SOP-19`)

Running `tools/portal_ingest_interpose.py` on `Inkling2LoopForConditionalGeneration` hit `3/7` core pillars (`architecture_silicon`, `optimization_quantization`, `verification_swarm`) and surfaced exact operator bridges across `Track S96`, `Track S45`, `Track S137`, and active Wave-22 tracks:

1. **Portal 216 (`arXiv:2605.23872v1`) $\times$ `Inkling2Loop` $\times$ `TML-d24-varloop-research`:** Contrasts `Portal 216`'s training-free damped Euler ($h=1/K$, $\beta$-anchor, `layer-mode`) against `Inkling-2-Mini`'s learned `message_input` + `tanh` `MessageGate`s + `3x` `DynamicCache` replay. `TML-d24-varloop-research` (`is_varloop=True`, `1..5` passes) provides an immediate open-weights ablation target for `Portal 216`'s `first/last` `0`-extra-KV cache vs `3x` full replay KV (`32 GiB` vs `10.7 GiB` @ 1M).
2. **`Track S164` (`FourierMuxLoopOperators`):** `DualAxisCarry` $\beta_{\min} = 11/20$ bounds carry-state shocks (`max_drift < 3/2`) whereas `Inkling2LoopMessageGate` uses un-clamped `tanh` (`[-1, +1]`), motivating `FT_PIWL` / `DualAxisCarry` monitoring of loop pass divergence.
3. **`Track S170` (`Qwen3.6-35B-A3B` `hot.jsonl`) & `Track S173` (`HYST_2` + `SafeHalt`):** `Inkling-2-Mini` shares the exact `(E=128, top-8)` fanout geometry of `Qwen3.6-35B-A3B`. Applying `HYST_2` + `MIN_ONTIME=4` dwell (`-75.86%` route chatter) and `B_ext^T I_ext = 0` Kirchhoff flow caps prevents VRAM/RAM cache thrashing, while `1-LOP3 + 5-POPC` SECDED + `.sys` canaries guard streamed expert tiles.
4. **`Track S172` (`step_norm_rel` Laminarity):** Predicts outer non-looped layers (`0..5`, `18..23`, especially `L20..23` already MXFP8 in HF) have higher KL sensitivity than the `12` mid-stack looped layers `[6..17]`, validating our mixed-precision `4.5 bpw` backbone/exit + `3.0 bpw` bulk-expert plan.
5. **`Track S180` (`SiliNative` / `HoloEmit`):** `G-ALIGN-3` shared-$H_4$ single-load GEMV (`0 B` spill on `sm_86`) + `G-ALIGN-2` skew-symmetric Cayley-Woodbury `r=4` LoRA (`det >= 1`) provide the exact zero-Voronoi-barrier steering substrate atop frozen `A_16` weights.

---

## 4. Queued Wave-23 Falsifiable Execution Gates (`EXP-Q77b`)

1. **`KG-Q77b-1` (Streaming Quantizer RAM & Syndrome Gate):** Stream-quantize `thinkingmachines/Inkling-2-Mini` from standard HF Hub cache (`$HF_HOME/hub/` only, `WEIGHTS=0` in `expedition/`) into `SiliQuant A_16` (`H1` `4.5 bpw` backbone + `3.0 bpw` experts): peak RSS `<= 15 GiB`, `0` `[16,11,4]` syndrome errors across `100%` of blocks, `<= 10.5 GiB` disk footprint.
2. **`KG-Q77b-2` (Mixed-Precision `L20..23` Sensitivity Kill Gate):** Verify `4.5 bpw` on `L20..23` + `3.0 bpw` on `L0..19` strictly lowers held-out WikiText-2 / Python KL vs uniform `3.0 bpw` at matched `<= 3.25 bpw` average (`+0.50 GiB` cost, `G_3` exit guard), paired with `commandcode` (`Path C`) zero-VRAM teacher/reference grading.
3. **`KG-Q77b-3` (Hybrid `sm_86 + AVX-512 + HYST_2` Decode Roofline):** Measure live `B=1` decode throughput vs `B >= 2` prefill crossover (`B* = 2`) with `0` OOM, `0` SECDED mismatches, and `HYST_2` cache hit stabilization (`>= 80%` hit rate vs un-hysteretic LRU).
