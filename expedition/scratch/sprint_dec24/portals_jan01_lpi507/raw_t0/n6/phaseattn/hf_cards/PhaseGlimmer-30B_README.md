---
license: apache-2.0
base_model:
  - meta-models/Muse-Glimmer-1.5-30B
  - unsloth/Muse-Glimmer-1.5-30B-GGUF
base_model_relation: quantized
library_name: gguf
thumbnail: https://huggingface.co/unifiedenergy11/PhaseGlimmer-30B/resolve/main/assets/phase_glimmer_cover.jpg
tags:
  - muse-glimmer
  - meta
  - dflash2
  - speculative-decoding
  - mla
  - gguf
  - llama-cpp
  - vulkan
  - kv-cache
  - phaseattn
  - phase-memory-physics
  - long-context
  - 1m-context
  - apache-2.0
language:
  - en
pipeline_tag: text-generation
---

<p align="center">
  <img src="assets/phase_glimmer_cover.jpg" alt="PhaseGlimmer-30B: 1M Context in 0.914 GiB + 35.8 t/s With PhaseAttn Engine v15.0" width="100%" />
</p>

<p align="center">
  <a href="https://github.com/jacksonjp0311-gif/phase-attn"><img src="https://img.shields.io/badge/GitHub-PhaseAttn_v15.0-00b8ff?style=for-the-badge&logo=github&logoColor=02060e" alt="PhaseAttn on GitHub" /></a>
  <a href="paper/physics_of_intelligence_monograph.pdf"><img src="https://img.shields.io/badge/Monograph_v6-11--Page_PDF-0077ff?style=for-the-badge&logo=adobeacrobatreader&logoColor=white" alt="11-Page Monograph v6 PDF" /></a>
  <a href="receipts/phaseattn_v15_phaseglimmer_receipt.json"><img src="https://img.shields.io/badge/Receipt_%2319-Rust_SHA--256_VALID-00d8ff?style=for-the-badge&logoColor=02060e" alt="Rust SHA-256 Receipt 19" /></a>
  <img src="https://img.shields.io/badge/License-Apache--2.0-06152b?style=for-the-badge&logoColor=7ce8ff" alt="Apache-2.0 License" />
</p>

# PhaseGlimmer-30B (PhaseAttn Engine v15.0: Universal Non-`K=V` `PHMLA200` + Tiled `MMVQ` + Roofline `DFlash-2`, Zero Retraining)

**Run Meta's unmodified Apache-2.0 [`meta-models/Muse-Glimmer-1.5-30B`](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B) + official `DFlash-2` drafter at `1,048,576`-token (`1M`) context inside `0.914 GiB` global KV (`14.22x` cut, live `rc=0`), while hitting `40/40` exact recall + `20/20` traps across `16K..120K`, `20.25 t/s` chat (`3.49x` faster than stock `DFlash-2`), `22.21 t/s` at `32K` depth, and `23/24` (`95.8%`) on blind Python `CODE-EXEC-24` at `35.82 t/s` (`186.1s` vs `838.1s` Stock FP16 = `4.50x` faster wall clock, beating FP16's `21/24`), with ZERO weight retraining.**

- **Base Models & Credits (Apache-2.0):** Meta [`meta-models/Muse-Glimmer-1.5-30B`](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B) (52 dense layers: 39 SWA-2048 NORM-RoPE + 13 `100%` Pure-NoPE sigmoid-gated global layers, 2 KV heads x 128, separate `W_K` & `W_V`) and Unsloth GGUF quantizations [`unsloth/Muse-Glimmer-1.5-30B-GGUF`](https://huggingface.co/unsloth/Muse-Glimmer-1.5-30B-GGUF) (target + official `DFlash-2` drafter).
- **All-in-One Drop-In Bundle Contents (Unmodified Weights, Verbatim SHA-256 in `MANIFEST_SHA256.json`):**
  - `gguf/PhaseGlimmer-30B-UD-Q4_K_XL.gguf` (`14.61 GiB`, bit-identical to `Muse-Glimmer-1.5-30B-UD-Q4_K_XL.gguf`, `sha256: 638bff03d01a73b9...`)
  - `gguf/dflash-PhaseGlimmer-30B-Q4_K_M.gguf` (`1.75 GiB`, bit-identical to `dflash-Muse-Glimmer-1.5-30B-Q4_K_M.gguf`, `sha256: 06617fd223cfaaa9...`)
  - `bases/glimmer_mix_r256_iso.phasemla` (`6.50 MiB`, pre-calibrated 50/50 mixed Prose+Code `PHMLA200` `r=256` Hadamard-balanced unified `[K|V]` basis, `sha256: aec79d7d70496034...`)
  - `llamacpp/phaseattn_llamacpp_vulkan_v15_1579b0254.patch` (`7,473` lines, `378,809` bytes, `sha256: 17f8f0b1e24445d7...`) against upstream `ggml-org/llama.cpp` commit `1579b0254`
  - `receipts/phaseattn_v15_phaseglimmer_receipt.json` (Rust + Python SHA-256 Verified **Receipt #19**, `sha256: a1cadac571cf7616...`)
  - `paper/physics_of_intelligence_monograph.pdf` (11-Page Monograph v6, Laws I-XXIII, 19 Receipts, 4 Labs) + `paper/phase_memory_physics_whitepaper.pdf`
  - `scripts/calibrate_v15_glimmer_mla_cpu.py` (reproducible offline `PHMLA200` basis calibrator)
- **Main Repository & Sibling Releases:** [`jacksonjp0311-gif/phase-attn`](https://github.com/jacksonjp0311-gif/phase-attn) | [`unifiedenergy11/PhaseLFM3-1.7B-Zorai`](https://huggingface.co/unifiedenergy11/PhaseLFM3-1.7B-Zorai) | [`unifiedenergy11/PhaseGemma4-26B-A4B`](https://huggingface.co/unifiedenergy11/PhaseGemma4-26B-A4B) | [`unifiedenergy11/PhaseGemma4-31B`](https://huggingface.co/unifiedenergy11/PhaseGemma4-31B) | [`unifiedenergy11/PhaseQwen4-35B-A3B`](https://huggingface.co/unifiedenergy11/PhaseQwen4-35B-A3B)

<p align="center">
  <img src="assets/phase_glimmer_proof_card.svg" alt="PhaseGlimmer-30B Verified Radeon 8060S Scorecard" width="100%" />
</p>

---

## Verified Bare-Metal Scorecard (AMD Radeon 8060S, Vulkan 1.4, Zero Weight Retraining)

| Live `Muse-Glimmer-1.5-30B` Benchmark (Radeon 8060S) | `1M` Global / Total KV VRAM | Live `16K..120K` Recall & Traps | Blind `CODE-EXEC-24` (Python) | Live Decode Speed & Speedup |
| :--- | :---: | :---: | :---: | :--- |
| **Stock FP16 Baseline** | `13.000 GiB` / `13.095 GiB` (`1.00x`) | `29.7K`: `10/10 + 8/8` | `21 / 24` (`87.5%`) in `838.1s` | `9.47 t/s` chat / `7.33 t/s` CODE-24 |
| **Stock `DFlash-2` Linear (`N=16`)** | `13.000 GiB` / `13.095 GiB` (`1.00x`) | - | - | `5.80 t/s` chat (`0.61x`, RDNA 3.5 `MMQ` cliff) |
| **`Law XXII` Tiled `MMVQ` + Live-EMA `DFlash-2`** | `13.000 GiB` / `13.095 GiB` (`1.00x`) | - | - | **`20.25 t/s` chat (`2.14x` base / `3.49x` stock!)** |
| **`Law XXI` Live `PHMLA200 r=256 + phase_q2`** | **`0.914 GiB` / `0.933 GiB` (`14.22x` glb, `rc=0`)** | **`40 / 40` + `20 / 20` (`16K..120K`)** | **`23 / 24` (`95.8%`)** in `658.4s` | `8.74 t/s` @ `118.2K` / `10.26 t/s` CODE-24 |
| **Full Stack (`PHMLA200 r=256 + Q2 + Law XXII`)** | **`0.914 GiB` / `0.933 GiB` (`14.22x` glb)** | **`10 / 10` + `5 / 5` @ `32K`** | **`23 / 24` (`95.8%`)** in **`186.1s`** | **`35.82 t/s` CODE-24 (`4.50x` wall vs FP16!) / `22.21 t/s` @ `32K`** |

---

## Three Physics & Systems Breakthroughs in Engine v15.0 (Laws XXI - XXIII)

1. **Law XXI (Universal Non-`K=V` Unified `[K|V]` True MLA `PHMLA200`):** Even though `Muse-Glimmer-1.5-30B` has completely independent `W_K` and `W_V` weights, live Pure-NoPE activations spontaneously converge up to **`R^2 = 0.8127` (`L27`)** across `K <-> V` (while exhibiting Stringer criticality `alpha ~ 1.0` and low-correlation V Super-Bus layers at `L19` and `L35`). Jointly projecting `[K | V] -> c_t` (`r=256`, statically Hadamard-balanced `U @ H_r` offline) with separate absorbed query/output projections executes zero-decompression Vulkan FlashAttention, shrinking **`1M` global KV `14.22x` (`13.00 GiB -> 0.914 GiB`, `rc=0`)** and holding **`40/40` exact recall + `20/20` traps across `16K`, `32K`, `64K`, and `120K`** (`118,240` tok @ `8.74 t/s`).
2. **Law XXII (Vulkan Tiled `MMVQ` & SIMD Tile-Boundary Live-EMA Roofline `DFlash-2`):** Profiling `llama-bench` caught an AMD RDNA 3/3.5 Vulkan `coopmat MMQ` cliff at `9 <= N <= 24` (`pp12=29.75`, `pp16=39.02 t/s`) that made stock linear `DFlash-2` (`N=16`) run `0.61x` slower than plain decoding (`5.80` vs `9.47 t/s`). **Tiled `MMVQ`** (`PHASEATTN_VK_TILED_MMVQ=24`) quantizes `src1` to `Q8_1_x4` once and dispatches `ceil(N/8)` concurrent 8-col slices (`1.93x` @ `pp12`, `1.64x` @ `pp16`, restoring `N=1` parity). Paired with Zero-Waste Selective Feature Injection and live-EMA tile-boundary roofline selection over `{1, 4, 8, 16, 24}`, chat hits **`20.25 t/s` (`3.49x` vs stock `DFlash-2`)**, `32K` hits **`22.21 t/s`**, and blind `CODE-EXEC-24` hits **`35.82 t/s` (`23/24`, `4.50x` faster wall clock than FP16)**.
3. **Law XXIII (Pure-NoPE Chronology Surgery & 4-Lab E/I Convergence):** On `100%` Pure-NoPE (zero `K_rope`), swapping ONLY a blind rank-1 `K+V` Time-Cell direction (`2x`, calibrated `WT2 -> Code` past SWA `2,048`) on an unseen `12.2K`-token log **causally flipped implicit recency (`"What is the CURRENT active code?"`) from `10/10` Late down to `0/10` Late (`8/10` reversed to early `ALPHA`)**, while explicit pairwise order (`ALPHA vs OMEGA`) stayed `10/10` Late via prefill causal-mask asymmetry (`X24-Time`). At `29.7K` tokens, Meta independently reproduced the mid-depth inverted inhibitory gate (`L27 dF=0.05` -> six `1.0000` `dF` layers `L31..L51`), with **5 exact `1.0000` pre-speech sensors surviving `14.17x` `PHMLA200+Q2` compression** and **`10/10` clean `NOT_FOUND` (`0` confabs)** on deep global muting (`X24-Anomia`).

---

## Quick Start (Build & Run in 2 Minutes)

```bash
# 1. Build PhaseAttn Engine v15.0 on upstream llama.cpp (commit 1579b0254, Vulkan / CPU / CUDA):
git clone https://github.com/ggml-org/llama.cpp.git phase-attn-llamacpp
cd phase-attn-llamacpp
git checkout 1579b0254
git apply /path/to/llamacpp/phaseattn_llamacpp_vulkan_v15_1579b0254.patch

cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DGGML_VULKAN=ON
cmake --build build --target llama-server llama-cli llama-completion llama-perplexity llama-bench phaseattn-compose -j

# 2. RECOMMENDED FULL STACK (14.22x Non-K=V PHMLA200 + Q2 + Tiled MMVQ + Law XXII DFlash-2 -> 35.8 t/s CODE-24, 22.2 t/s @ 32K!):
PHASEATTN_MLA_BASIS=./bases/glimmer_mix_r256_iso.phasemla \
  PHASEATTN_ARCH_K_GAIN=1.13 PHASEATTN_ARCH_LSE_BIAS=0.0 \
  PHASEATTN_VK_TILED_MMVQ=24 PHASEATTN_DFLASH_TREE=auto PHASEATTN_DFLASH_LINEAR_AUTO=1 \
  ./build/bin/llama-server -m gguf/PhaseGlimmer-30B-UD-Q4_K_XL.gguf \
  --spec-type draft-dflash2 --spec-draft-model gguf/dflash-PhaseGlimmer-30B-Q4_K_M.gguf \
  --spec-draft-n-max 15 --kv-unified -c 131072 -fa on -ngl 99 -ctk phase_q2 -ctv phase_q2

# 3. LIVE 1,048,576-TOKEN (1M) GLOBAL KV IN 0.914 GiB (14.22x cut vs 13.00 GiB FP16, rc=0):
PHASEATTN_MLA_BASIS=./bases/glimmer_mix_r256_iso.phasemla \
  PHASEATTN_ARCH_K_GAIN=1.13 PHASEATTN_ARCH_LSE_BIAS=0.0 \
  ./build/bin/llama-completion -m gguf/PhaseGlimmer-30B-UD-Q4_K_XL.gguf \
  -c 1048576 -fa on -ngl 99 -ctk phase_q2 -ctv phase_q2 -n 32 -p "Hello"
```

---

## Honest Scope, Boundaries & Falsifications (`X22` - `X24`)

- **`X22-Sink`, `X22-UnifiedKV`, & `X22-Iso` (Rank Floor, Hadamard Protection, & `1M` Frontier Note):** Sigmoid gating removes the antipodal BOS sink (`bos_k_cos = +0.516..+0.822`), flipping `C_V` trap polarity to `G>T`. Below `~95%` captured variance (`r=192: 5/10 + 5/5`, `r=128_iso: 0/10 + 5/5`), recall hits a sharp Shannon floor while static `H_r` balancing maintains safe `5/5` abstention; removing Hadamard balancing (`r=128_raw`) triggers garbled outputs and `2/5` trap leaks. At `n_ctx = 1,048,576`, enabling `PHASEATTN_FRONTIER=512` hits a Vulkan warmup workspace limit (`rc=1`), whereas clean `PHMLA200+Q2` runs `1M` at `rc=0` in `936.0 MiB` global / `955.8 MiB` total.
- **`X23-Tree` & `X23-Gate` (APU Roofline & Sigmoid Gate-Skipping Falsification):** Multi-branch `DFlash-2` Lattice-Tree (`X23-Tree`) lifts accepted tokens per step `+21.6%` (`4.17 -> 5.07`, `159` branch hits @ `N=24`) with `100%` exact coding/JSON parity, yet loses APU wall clock to `N=4/8` linear because `pp16` costs `3.15x` of `pp4` on RDNA 3.5 APU silicon (trees remain available for discrete GPUs with flat batch plateaus via `PHASEATTN_DFLASH_LINEAR_AUTO=0`). Skipping closed sigmoid-gate layers (`L3`, `L3/39/43`, `tau=0.10`, `X23-Gate`) breaks exact greedy parity (`0/6` to `1/6`) with negligible speed gain because dense FFN weights dominate memory bandwidth.
- **`X24-Time`, `X24-Anomia`, & `X24-Commute`:** Rank-1 `K+V` Pure-NoPE clock swapping flips implicit recency (`10->0/10`, `8/10` flipped) while explicit pairwise order stays `10/10` via causal-mask prefill asymmetry; muting deep global layers yields `10/10` clean `NOT_FOUND` (`0` confabs, isolating Qwen4's anomia to DeltaNet SSM); and zero-RoPE memcpy mind composition preserves Mind A intact (`Mute B -> A=5/5, B=0/5`, `0.144` nats global asymmetry) while exposing `2,048`-tok SWA-tail recency capture when unmuted.

---

## Attribution, Modifications Notice & License

- **License:** **Apache License 2.0** (verbatim text in [LICENSE](LICENSE)).
- **Upstream Foundation Weights:** Meta ([`meta-models/Muse-Glimmer-1.5-30B`](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B), Apache-2.0).
- **Upstream GGUF Quantizations & DFlash-2 Drafter:** Unsloth ([`unsloth/Muse-Glimmer-1.5-30B-GGUF`](https://huggingface.co/unsloth/Muse-Glimmer-1.5-30B-GGUF), Apache-2.0).
- **Notice of Modifications:** Both packaged GGUF weight files (`PhaseGlimmer-30B-UD-Q4_K_XL.gguf` and `dflash-PhaseGlimmer-30B-Q4_K_M.gguf`) are redistributed bit-identical to upstream `unsloth/Muse-Glimmer-1.5-30B-GGUF` (verified via `MANIFEST_SHA256.json`). This release adds the pre-calibrated `PHMLA200` `glimmer_mix_r256_iso.phasemla` basis, PhaseAttn Engine v15.0 `llama.cpp` Vulkan patch, Rust-verified SHA-256 Receipt #19, offline calibrator script, and 11-page Monograph v6 by James Jackson (`@unifiedenergy11`).
