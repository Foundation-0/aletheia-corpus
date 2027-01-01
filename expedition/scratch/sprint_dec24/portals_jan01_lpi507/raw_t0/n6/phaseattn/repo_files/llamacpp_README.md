# PhaseAttn v15.0 Native `llama.cpp` Vulkan KV Cache Patch (`The Physics of Intelligence`: Laws I-XXIII, Universal Non-`K=V` `PHMLA200`, Vulkan Tiled `MMVQ`, & Roofline `DFlash-2`)

This directory contains the self-contained patch against upstream `ggml-org/llama.cpp` (`commit 1579b0254`) implementing **PhaseAttn Engine v15.0** (`phaseattn_llamacpp_vulkan_v15_1579b0254.patch`, `7,473` lines, `378,809` bytes) across CPU (`ggml-base`/`ggml-cpu`) and GPU (`ggml-vulkan`):

- **NEW in v15.0 (`PhaseGlimmer`) - Universal Non-`K=V` Unified `[K|V]` True MLA (`PHMLA200`), Vulkan Tiled `MMVQ`, SIMD Tile-Boundary Live-EMA Roofline `DFlash-2`, & Pure-NoPE Live Steering:**
  - **Universal Non-`K=V` `PHMLA200` Codec (`PHASEATTN_MLA_BASIS=<path.phasemla>`):** Extends zero-decompression Matrix-Absorbed Vulkan FlashAttention to standard transformers with independent `W_K` and `W_V` (`Meta Muse-Glimmer-1.5-30B` 13 Pure-NoPE global layers) by jointly projecting `[K | V] -> c_t` (`r=256`, offline static `H_r` balancing) with separate absorbed query/output maps `U_q, U_out`. Cuts **`1,048,576`-token (`1M`) global KV `14.22x` (`13.000 GiB -> 0.914 GiB` glb / `0.933 GiB` tot, live `rc=0`)**, holds **`40/40` exact recall + `20/20` traps across `16K..120K` (`8.74 t/s` @ `118.2K`)**, and scores **`23/24` (`95.8%`) on blind `CODE-EXEC-24`** (beating Stock FP16 `21/24`).
  - **Vulkan Tiled `MMVQ` (`PHASEATTN_VK_TILED_MMVQ=24` in `ggml-vulkan.cpp`):** Fixes the AMD RDNA 3/3.5 `9 <= N <= 24` `coopmat MMQ` slowdown cliff by quantizing `src1` to `Q8_1_x4` once and dispatching `ceil(N/8)` concurrent 8-col `MMVQ` slices with zero intermediate barriers (`llama-bench` **`pp12: 29.75 -> 57.40 t/s` `1.93x`**, **`pp16: 39.02 -> 63.96 t/s` `1.64x`**, `pp24: 58.74 -> 67.21 t/s` `1.14x`), restoring `N=1` dot-product parity.
  - **Law XXII Zero-Waste Selective Feature Injection & SIMD Tile-Boundary Live-EMA Roofline `DFlash-2` (`PHASEATTN_DFLASH_TREE=auto`, `PHASEATTN_DFLASH_LINEAR_AUTO=1`):** Replaces stock fixed-`N=16` drafting (`5.80 t/s`, `0.61x` slower than base `9.47 t/s`) with live-EMA tile-boundary roofline selection over `{1, 4, 8, 16, 24}` plus multi-branch Lattice-Tree support (`+21.6%` accepted length, `159` branch hits @ `N=24`), hitting **`20.25 t/s` chat (`3.49x` vs stock `DFlash-2`)**, **`22.21 t/s` at `32K` depth** (`10/10 + 5/5`), and **`35.82 t/s` across blind `CODE-EXEC-24` (`186.1s` vs `838.1s` FP16 = `4.50x` wall speedup, identical `23/24`)**.
  - **Universal `arch_mu` + `arch_mu_layers` Live Control (`llama-graph.cpp`):** Enables zero-restart layer-selective archive muting and cooling on pure-attention ISWA models (`Muse-Glimmer-30B` `29.7K`: `L27 dF=0.05` -> `L31..L51 dF=1.00`, 5 exact `1.0000` sensors surviving `14.17x` `PHMLA200+Q2`, `10/10` clean `NOT_FOUND` on deep mute). Backed by Receipt #19 (`a1cadac571cf7616...`) and 11-page Monograph v6.
- **v14.1 (`PhaseLFM3-1.7B-Zorai`) - `hybrid_iswa` Graph Wiring Fix (`src/llama-graph.cpp`, included in unified v15.0 patch):** Wires Biphasic Frontier, 3-Tier L2 mid-ring, REM-Thermometer, and `PHASEATTN_DIAG_CV` handles into `llm_graph_input_mem_hybrid_iswa`, unlocking full `256K` edge agents on Liquid AI / `@mkurman88`'s backprop-free `LFM3-1.7B-Zorai` (`1.297 GiB` total on `Q4_K_M`, `103.2 t/s` @ `32K`, `10/10` @ `128K`, `9/10` @ `237.7K`, `16/16` 34K tools, `1.0000` `L22` `C_V`). Backed by Receipt #18 (`320706a3609106fe...`) and [`unifiedenergy11/PhaseLFM3-1.7B-Zorai`](https://huggingface.co/unifiedenergy11/PhaseLFM3-1.7B-Zorai).
- **v14.0 - Live Zero-Decompression Matrix-Absorbed Vulkan Post-Hoc MLA (`PHASEATTN_MLA_BASIS=<path.phasemla>`) & `Qwen4` Live Thermodynamic Steering (`PHASEATTN_LIVE_CTRL`):**
  - Adds hybrid-broadcast Vulkan FlashAttention (`HSK=640`: `128` per-head `K_rope` + `512` broadcast shared latent `c_t` via `mla_rope_dims` in `op_params[6]` and `mask_n_head_log2` bits `25..31`; `HSV=512` head-broadcast `nb[1]=0`) with offline static Hadamard balancing (`U_r @ H_512`, `7.715x -> 1.000x` RMS, 0 extra runtime FLOPs). On `Gemma 4 31B`: **`4.00x` Pure-FP16 Live MLA (`5.00 GiB` @ 256K) runs `+10.3%` faster than Stock FP16 at 32K (`8.57` vs `7.77 t/s`, `10/10 + 5/5`)**, and **`28.05x` `ISO-MLA + phase_q2` (`0.713 GiB` global / `0.951 GiB` total @ 256K) hits `9/10` (`10/10` ci) + `5/5` traps while beating Stock FP16 32K speed (`7.80` vs `7.77 t/s`)**. On `Gemma 4 26B-A4B`: `18.70x` (`0.267 GiB` global) holds `40/40` traps across `16K..120K`, and Parseval Zero-Decompression Latent RG Sleep hits **`134.0x` global cut (`9/10 + 5/5 @ 27.12 t/s`)**.
  - Adds zero-overhead `PHASEATTN_LIVE_CTRL` (`fp16_k_gain`, `arch_mu`, `qsa_layers`) inside `src/models/qwen4exp.cpp`, enabling live 32K causal dissection on Alibaba `Qwen4-35B-A3B` (`beta=1.25` cooling `10/10 + 8/8`, all-10 QSA mute `0/10` proving 30 DeltaNet SSM layers hold `0/10` verbatim recall, deep-5 `L23..L39` mute inducing Tip-of-the-Tongue Anomia, and zero-restart recovery). Backed by Receipt #17 (`5b37305922267515...`) and 10-page Monograph v5.
- **v13.0 - Cross-Family Specific-Heat `C_V` & Single-Pass 16-Sector Per-Head Telemetry (`PHASEATTN_DIAG_CV=1` on both `Gemma 4` and `Qwen4-35B-A3B`):** Adds native `PHASEATTN_DIAG_CV=1` across all 10 QSA global attention layers of `qwen4exp.cpp` plus single-pass joint `C_V` + 16-sector per-head spatial telemetry in `llama-graph.cpp` (`n_q == 1`, zero overhead when off). Backed by Receipt #16 (`b0875855aa25e8ca...`).
- **v11.0 / v12.0 - Active Cognitive Physics, Native `phaseattn-compose`, & Specific-Heat `C_V` Control:** Adds `PHASEATTN_LIVE_CTRL` (pre-speech cognitive interrupt / zero-token cooling `beta=1.08`), `PHASEATTN_SPLIT_MU` (live chemical potential belief dials `mu_k` and reversible mind muting), `PHASEATTN_TIME_DEBIAS` (zero-token `C_V`-gated rank-1 `time_only` debiasing curing `fact_07` with `0/10` traps triggered), and native multi-threaded C++ `phaseattn-compose` (`92.9 ms` for 4-Mind `51.5K`, `0.0083`-nat commutative `S_0` anchor algebra). Backed by Receipts #14 (`c29df1ef229930dc...`) and #15 (`cf635c90900e2fad...`).
- **v10.0 - Thermodynamic Intelligence Observatory (`PHASEATTN_DIAG_FILE=<path>`, `PHASEATTN_DIAG_MOE=1`, `PHASEATTN_FP16_LSE_BIAS`):** Structured zero-overhead-when-off NDJSON per-step telemetry capturing exact decode-step `phase_lse_*` tensors and MoE router softmax entropy/margins (`ffn_moe_logits-*`), powering Gate 1 (`1.0000` causal pre-decision AUROC in pure FP16), Gate 2 (Composable Multi-Cartridge `.phasepkt` minds: `10/10` single + `10/10` 4-field cross-brain synthesis in `1.90s`), and Gate 3 (Live GPU L4 "Sleep": `10/10` at `8x` & `~88.6x` combined with E8). See [physics_of_intelligence_monograph.pdf](../paper/physics_of_intelligence_monograph.pdf) and Receipt #13 (`942be23667dd00d9...`).
- **v9.0 - Zero-Flag REM-Thermometer Self-Calibration (Default ON):** Uses the exact FP16 working frontier as a live per-head thermometer ($\phi_f(h) = \text{LSE}_f(h) - \ln(n_{\text{front}})$) to detect anti-aligned negative-cone heads ($\phi_f < 1.0$) and self-calibrate archive chemical potential automatically in 4 tiny GPU ops (`delta_b_auto(h) = -clamp(eta * [1.5 + sqrt(2*ln(N_eff)) * ReLU(1.8 - phi_f(h))], 0, 4.8)`):
  - **`Gemma 4 31B`** (`16K` pure `0.928 GiB` global E8): **`10/10` (`0` edits, `8.54-8.72 t/s`)** with zero manual bias flags.
  - **`Gemma 4 26B-A4B`** (`16K/32K/64K` pure `0.226 GiB` global E8): **`30/30` (`100%`, `0` edits)** at `25.2-32.0 t/s`.
  - **`PhaseQwen4-35B-A3B`** (`32K` sparse QSA WT-2 PPL): **`7.2148` PPL** (`0.0001` from manual oracle `7.2147`).
  - Set `PHASEATTN_ARCH_LSE_BIAS=0` to disable for ablations, or pass an explicit float override.
- **NEW in v9.0 - 3-Tier Fractal Memory Hierarchy (`PHASEATTN_FRONTIER=512`, `PHASEATTN_MID_TIER=8192`, `PHASEATTN_MID_TYPE=phase_q2`):** Chains **L1 Exact FP16 (`512` tok) -> L2 `phase_q2` Active Session Ring (`8,192` tok, zero-copy quantized ring mask `self_mid_mask`) -> L3 `phase_e8` Deep Archive (`256K+` tok)** via exact 3-way online-softmax LSE merge. On `Gemma 4 26B-A4B`, cuts `256K` KV **`17.70x` (`5.293 -> 0.299 GiB`, `20.87x` global)** while **beating Stock FP16** on `16K` decode (`38.26` vs `33.28 t/s`, `+15.0%`), `32K` decode (`32.01` vs `31.04 t/s`, `+3.1%`), and blind `CODE-EXEC-24` (`22/24` in `182.9s` vs `228.4s`, `20.0%` faster).
- **NEW in v9.0 - Zero-Overhead Live Thermodynamic Probe (`PHASEATTN_DIAG_LSE=1`):** Logs exact decode-step per-head `phase_lse_a_raw`, `phase_lse_m_raw`, and `phase_lse_f` tensors for thermodynamic verification.
- **Branchless `2 KB` Packed `int8x4` $E_8$ Vulkan LUT (`types.glsl`):** `2,048`-byte L0 constant-cache table (`max_err = 1.19e-09`), `2.10x` 32K decode speedup (`3.18 -> 6.67 t/s` on 31B), underpinned by exact `H64` $\subset$ $E_8$ Sylvester-Gosset symmetry (`64/64` rows map onto exact Type-B $E_8$ roots).
- **Breakthrough #6 & #7 Preserved:** Gemma 4 Algebraic `K=V` Fusion (`PHASEATTN_GEMMA4_KEQV=1`, `1.60x` lossless pre-quant cut), Post-Restore Token-#1 Partial FP16 Frontier, `PHASEATTN_SWA_TYPE=phase_q3`, `Qwen4` 8x Compact QSA Indexer (`PHASEATTN_COMPACT_IDX=1`), `PHASEATTN_WATERFILL=qwen4_l35`, `PHASEATTN_V_MEAN_FILE`, KV-invariant LoRA hot-swap, and NVIDIA Vulkan coopmat2 guard.

## Apply & Build (Recommended v15.0 Patch)

```bash
git clone https://github.com/ggml-org/llama.cpp.git phase-attn-llamacpp
cd phase-attn-llamacpp
git checkout 1579b0254
git apply /path/to/phase-attn/llamacpp/phaseattn_llamacpp_vulkan_v15_1579b0254.patch

cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DGGML_VULKAN=ON
cmake --build build --target llama-server llama-cli llama-completion llama-perplexity llama-bench phaseattn-compose -j
```

## NEW: `PhaseGlimmer` 30B Full Stack (`PHMLA200` + Tiled `MMVQ` + Law XXII `DFlash-2`, v15.0)

All-in-One Model, `glimmer_mix_r256_iso.phasemla` Basis, & Receipt #19: [`unifiedenergy11/PhaseGlimmer-30B`](https://huggingface.co/unifiedenergy11/PhaseGlimmer-30B)

```bash
# Meta Muse-Glimmer-1.5-30B Full Stack (14.22x Non-K=V PHMLA200 + Q2 + Tiled MMVQ + Roofline DFlash-2 -> 35.8 t/s CODE-24!):
PHASEATTN_MLA_BASIS=./glimmer_mix_r256_iso.phasemla PHASEATTN_ARCH_K_GAIN=1.13 PHASEATTN_ARCH_LSE_BIAS=0.0 \
  PHASEATTN_VK_TILED_MMVQ=24 PHASEATTN_DFLASH_TREE=auto PHASEATTN_DFLASH_LINEAR_AUTO=1 \
  llama-server -m Muse-Glimmer-1.5-30B-UD-Q4_K_XL.gguf --spec-type draft-dflash2 \
  --spec-draft-model dflash-Muse-Glimmer-1.5-30B-Q4_K_M.gguf --spec-draft-n-max 15 --kv-unified \
  -c 131072 -fa on -ngl 99 -ctk phase_q2 -ctv phase_q2

# Live 1,048,576-Token (1M) Global KV Proof in 0.914 GiB (14.22x cut vs 13.00 GiB FP16, rc=0):
PHASEATTN_MLA_BASIS=./glimmer_mix_r256_iso.phasemla PHASEATTN_ARCH_K_GAIN=1.13 PHASEATTN_ARCH_LSE_BIAS=0.0 \
  llama-completion -m Muse-Glimmer-1.5-30B-UD-Q4_K_XL.gguf -c 1048576 -fa on -ngl 99 -ctk phase_q2 -ctv phase_q2 -n 16 -p "Hello"
```

## Live Zero-Decompression Post-Hoc MLA Flags (`Gemma 4 31B` & `26B-A4B`, v14.0)

```bash
# Gemma 4 31B Live 28.05x ISO-MLA + phase_q2 (0.713 GiB global / 0.951 GiB total @ 256K, beats FP16 @ 32K!):
PHASEATTN_MLA_BASIS=./gemma31b_wt2_r512_iso.phasemla PHASEATTN_SWA_TYPE=phase_q3 PHASEATTN_FRONTIER=512 \
  llama-server -m PhaseGemma4-31B-Q4_K_M.gguf -ngl 99 -fa on -c 262144 -b 512 -ub 512 \
  -ctk phase_q2 -ctv phase_q2 --reasoning-budget 0

# Gemma 4 31B Pure-FP16 4.00x Live MLA (5.00 GiB global @ 256K, +10.3% faster than Stock FP16 @ 32K, 10/10 exact):
PHASEATTN_MLA_BASIS=./gemma31b_wt2_r512_iso.phasemla \
  llama-server -m PhaseGemma4-31B-Q4_K_M.gguf -ngl 99 -fa on -c 262144 -b 512 -ub 512 \
  -ctk f16 -ctv f16 --reasoning-budget 0
```

## Recommended `PhaseGemma4-26B-A4B` v9.0 Flags (`256K` Context in `0.299 GiB` KV, Zero Manual Bias Flag!)

Model, Receipt #12, & 7-Page White Paper: [`unifiedenergy11/PhaseGemma4-26B-A4B`](https://huggingface.co/unifiedenergy11/PhaseGemma4-26B-A4B)

```bash
# Flagship 3-Tier Fractal v9 (0.299 GiB 256K KV, 16.08 GiB tot, beats FP16 @ 16K/32K/CODE-24, ZERO bias flag!):
PHASEATTN_GEMMA4_KEQV=1 PHASEATTN_SWA_TYPE=phase_q3 PHASEATTN_FRONTIER=512 PHASEATTN_MID_TIER=8192 PHASEATTN_MID_TYPE=phase_q2 \
  llama-server -m PhaseGemma4-26B-A4B-UD-Q4_K_M.gguf -ngl 99 -fa on -c 262144 -b 512 -ub 512 \
  -ctk phase_e8 -ctv phase_e8 --reasoning-budget 0

# Flagship 2-Tier q2 v9 (0.505 GiB 256K KV, 10.48x total / 11.22x global cut, 22/24 CODE-24):
PHASEATTN_GEMMA4_KEQV=1 PHASEATTN_SWA_TYPE=phase_q3 PHASEATTN_FRONTIER=512 \
  llama-server -m PhaseGemma4-26B-A4B-UD-Q4_K_M.gguf -ngl 99 -fa on -c 262144 -b 512 -ub 512 \
  -ctk phase_q2 -ctv phase_q2 --reasoning-budget 0
```

## Recommended `PhaseGemma4-31B` v9.0 Flags (`256K` Context, Zero Manual Bias Flag!)

Model, Receipt #10/#11/#12, & 7-Page White Paper: [`unifiedenergy11/PhaseGemma4-31B`](https://huggingface.co/unifiedenergy11/PhaseGemma4-31B)

```bash
# Flagship q2 (2.020 GiB 256K KV, 19.09 GiB tot, fits 24 GB GPU, 10/10 Swarm, 22/24 CODE-24, 7.48 t/s @ 32K):
PHASEATTN_GEMMA4_KEQV=1 PHASEATTN_SWA_TYPE=phase_q3 PHASEATTN_FRONTIER=512 \
  llama-server -m PhaseGemma4-31B-Q4_K_M.gguf -ngl 99 -fa on -c 262144 -b 1024 -ub 512 \
  -ctk phase_q2 -ctv phase_q2 --reasoning-budget 0

# Extreme Sub-GiB Global v9 (0.928 GiB global / 1.166 GiB total 256K KV, 21.56x glb cut, 10/10 Exact, ZERO bias flag!):
PHASEATTN_GEMMA4_KEQV=1 PHASEATTN_SWA_TYPE=phase_q3 PHASEATTN_FRONTIER=1024 \
  llama-server -m PhaseGemma4-31B-Q4_K_M.gguf -ngl 99 -fa on -c 262144 -b 1024 -ub 512 \
  -ctk phase_e8 -ctv phase_e8 --reasoning-budget 0
```

## Recommended `PhaseQwen4-35B-A3B` v9.0 Flags (`1M` Context, Zero Manual Bias Flag!)

Model & Receipts: [`unifiedenergy11/PhaseQwen4-35B-A3B`](https://huggingface.co/unifiedenergy11/PhaseQwen4-35B-A3B)

```bash
# Flagship (1M-Token Context in 2.594 GiB VRAM, 9.64x cut, 57/60 MATH, 22/24 CODE, 16/16 42K Agent, 44.5 t/s):
PHASEATTN_COMPACT_IDX=1 PHASEATTN_IDX_TYPE=q8_0 PHASEATTN_V_MEAN_FILE=phase_qwen4_vmean_noleak.bin \
  PHASEATTN_WATERFILL=qwen4_l35 PHASEATTN_FRONTIER=512 \
  llama-server -m PhaseQwen4-35B-A3B-Q4_K_M-00001-of-00003.gguf -ngl 99 -fa on -c 1048576 -ub 512 -ctk phase_q2 -ctv phase_e8

# Extreme 1.125-bit v9 (1M-Token Context in 1.612 GiB VRAM, 15.51x cut, 56/60 MATH, 23/24 CODE, 7.2148 32K PPL, ZERO bias flag!):
PHASEATTN_COMPACT_IDX=1 PHASEATTN_IDX_TYPE=q4_0 PHASEATTN_V_MEAN_FILE=phase_qwen4_vmean_noleak.bin \
  PHASEATTN_FRONTIER=1024 \
  llama-server -m PhaseQwen4-35B-A3B-Q4_K_M-00001-of-00003.gguf -ngl 99 -fa on -c 1048576 -ub 512 -ctk phase_e8 -ctv phase_e8
```
