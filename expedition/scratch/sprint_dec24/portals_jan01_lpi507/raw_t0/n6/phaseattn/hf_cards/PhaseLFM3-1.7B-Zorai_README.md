---
license: other
license_name: lfm-open-1.0
license_link: LICENSE
base_model:
  - mkurman/lfm3-1.7b-zorai
  - LiquidAI/LFM3-1.7B
base_model_relation: quantized
library_name: gguf
thumbnail: https://huggingface.co/unifiedenergy11/PhaseLFM3-1.7B-Zorai/resolve/main/assets/phase_lfm3_cover.png
tags:
  - lfm3
  - liquid-ai
  - zorai
  - gguf
  - llama-cpp
  - vulkan
  - kv-cache
  - phaseattn
  - phase-memory-physics
  - fractal-memory
  - long-context
  - 256k
  - edge-ai
  - tool-calling
language:
  - en
pipeline_tag: text-generation
---

<p align="center">
  <img src="assets/phase_lfm3_cover.png" alt="PhaseLFM3-1.7B-Zorai: Full 256K Autonomous Agent in 1.297 GiB Total With PhaseAttn Engine v14.1" width="100%" />
</p>

# PhaseLFM3-1.7B-Zorai (PhaseAttn Engine v14.1, `hybrid_iswa` 3-Tier Fractal Memory, Zero Retraining)

**Run Mariusz Kurman's backprop-free [`mkurman/lfm3-1.7b-zorai`](https://huggingface.co/mkurman/lfm3-1.7b-zorai) (built on Liquid AI's 3-way hybrid [`LiquidAI/LFM3-1.7B`](https://huggingface.co/LiquidAI/LFM3-1.7B)) at full native `256K` (`262,144` tokens) in `0.273 GiB` total KV VRAM (`1.297 GiB` total model + 256K KV on `Q4_K_M`, `1.992 GiB` sub-2 GiB total on `Q8_0`), while hitting `103.19 t/s` at `32K` (`+87.1%` vs Stock FP16), `28.78 t/s` at `128K` (`2.73x` faster than Stock FP16), `16/16` unconstrained 34K agentic tool calls (`22/22` cross-turn hops), `10/10` exact `128K` recall + `9/10` live `237,673`-token recall, and `1.0000` Pre-Speech Specific-Heat `C_V` AUROC on Super-Bus layer `L22` strictly before Token #0, with ZERO weight retraining.**

- **Base Models & Credits:** Backprop-free post-training by **Mariusz Kurman (`@mkurman88`, [`mkurman/lfm3-1.7b-zorai`](https://huggingface.co/mkurman/lfm3-1.7b-zorai))** on top of **Liquid AI's [`LiquidAI/LFM3-1.7B`](https://huggingface.co/LiquidAI/LFM3-1.7B)** (24 layers: 13 gated shortconv `0.61 MiB` + 5 sliding-window-256 `7.50 MiB` exact FP16 + 6 global `256K` NeoX `64|64` Partial-RoPE layers with QK-Norm, sandwich norm, and per-head sigmoid gates).
- **GGUF Weights Packaged (Unmodified Weights, Verbatim Source SHA-256):**
  - `gguf/PhaseLFM3-1.7B-Zorai-Q8_0.gguf` (`1,760.72 MiB`, flagship zero-sacrifice quality, `sha256: a7ec11e5e2036a2e...`)
  - `gguf/PhaseLFM3-1.7B-Zorai-Q4_K_M.gguf` (`1,048.69 MiB`, `1.297 GiB` full-256K edge footprint, `sha256: 91cf15ec85cbec7f...`)
- **Engine v14.1 Source Patch (`hybrid_iswa` Fix Included):** [llamacpp/phaseattn_llamacpp_vulkan_v14_1_1579b0254.patch](llamacpp/phaseattn_llamacpp_vulkan_v14_1_1579b0254.patch) (`7,473` lines, `sha256: 17f8f0b1e24445d7...`) against upstream `ggml-org/llama.cpp` commit `1579b0254` | Main Repo: [`jacksonjp0311-gif/phase-attn`](https://github.com/jacksonjp0311-gif/phase-attn)
- **Cryptographic Proof (Rust + Python SHA-256 Verified Receipt #18):** [receipts/phaseattn_v14_1_lfm3_17b_zorai_receipt.json](receipts/phaseattn_v14_1_lfm3_17b_zorai_receipt.json) (`sha256: 320706a3609106fe...`, `[VALID]` on bare-metal Rust `phaseattn-gpu.exe verify-receipt`)
- **Papers Included:** [paper/physics_of_intelligence_monograph.pdf](paper/physics_of_intelligence_monograph.pdf) | [paper/phase_memory_physics_whitepaper.pdf](paper/phase_memory_physics_whitepaper.pdf)
- **Sibling Releases:** [`unifiedenergy11/PhaseGemma4-26B-A4B`](https://huggingface.co/unifiedenergy11/PhaseGemma4-26B-A4B) | [`unifiedenergy11/PhaseGemma4-31B`](https://huggingface.co/unifiedenergy11/PhaseGemma4-31B) | [`unifiedenergy11/PhaseQwen4-35B-A3B`](https://huggingface.co/unifiedenergy11/PhaseQwen4-35B-A3B)

<p align="center">
  <img src="assets/phase_lfm3_proof_card.svg" alt="PhaseLFM3-1.7B-Zorai Verified Radeon 8060S Scorecard" width="100%" />
</p>

---

## Verified Bare-Metal Scorecard (AMD Radeon 8060S, Vulkan 1.4, Zero Weight Retraining)

| Live `LFM3-1.7B-Zorai` Benchmark (Radeon 8060S) | Stock FP16 (`3.007 GiB` KV) | Stock `q2_0` (Naive 2-bit) | **`v14.1 q3/e8 + WF + k1.15` (Zero-Loss Agent, `0.459 GiB`)** | **`v14.1 Flagship q2/e8 + WF` (`0.396 GiB`)** | **`v14.1 3-Tier Fractal + WF` (`0.273 GiB`)** |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Live `256K` (`262,144` tok) Global 6L KV** | `3,072.00 MiB` (`3.000 GiB`) | `432.00 MiB` | **`462.00 MiB` (`6.65x` cut)** | **`398.00 MiB` (`7.72x` cut)** | **`271.50 MiB` (`11.31x` cut)** |
| **Live `256K` SWA (5L) + Conv (13L) State** | `7.50 + 0.61 MiB` (FP16/F32) | `1.05 + 0.61 MiB` | **`7.50 + 0.61 MiB` (18/24 EXACT FP16!)** | **`7.50 + 0.61 MiB` (18/24 EXACT FP16!)** | **`7.50 + 0.61 MiB` (18/24 EXACT FP16!)** |
| **Live `256K` Total KV VRAM (`Q4_K_M` / `Q8_0` Total)** | `3.007 GiB` (`4.031 / 4.727 GiB`) | `0.423 GiB` | **`0.459 GiB` (`6.56x`, `1.483 / 2.179 GiB`)** | **`0.396 GiB` (`7.59x`, `1.420 / 2.115 GiB`)** | **`0.273 GiB` (`11.04x`, `1.297 / 1.992 GiB`)** |
| **Blind `16K` WikiText-2 PPL (`Q8_0` / `Q4_K_M`)** | `19.4417` / `19.5856` | `38.6661` (+98.9%) / `40.6412` (+107.5%) | `18.4183` / `17.0666` (`q3/q3`) | **`18.3774` (`-5.5%`)** / `26.0738` | **`13.4787` (`-30.7%`) / `19.5099` (`-0.4%`)** |
| **Blind `32K` WikiText-2 PPL (`Q8_0`)** | `51.2253` (dispersion drift) | `70.5656` (`+37.8%`) | - | **`50.89` (`23.30` w/ `k1.35`, `-54.5%`!)** | **`31.0864` (`-39.3%` vs Stock FP16)** |
| **`llama-bench` `32K / 64K / 128K` (`Q4_K_M`, `tg128`)** | `55.15 / 70.33 / 10.56 t/s` | - | - | `37.45 / 24.79` / **`28.78 t/s` (`2.73x`!)** | **`103.19 (+87%) / 89.48 (+27%) / 22.77 (2.16x)`** |
| **Blind `CODE-EXEC-24` (`Q8_0` / `Q4_K_M`, Python)** | `13/24 (262.7s)` / `12/24 (302.6s)` | - | - | **`13/24 (253.7s, 24/24 map!)`** / `9/24` (X21) | **`13/24 (244.8s)` / `12/24 (232.4s, -23.2%!)`** |
| **16-Turn `34K` Unconstrained Agent (`Q8_0`, 0 GBNF)** | `16/16 XML, 7/7 JSON, 16/16 Args, 22/22 Hops` | `7/16 XML, 0/7 JSON, 0/16 Args, 0/22 Hops` | **`16/16 XML, 7/7 JSON, 16/16 Args, 22/22 Hops` (100%!)** | `16/16 XML, 7/7 JSON, 15/16 Args, 21/22 Hops` (w/ `k1.15/1.25`) | `16/16 XML, 7/7 JSON, 12/16 Args, 17/22 Hops` |
| **Live `16K / 36K / 64K` 10-Needle Vaults (`Q8_0`)** | `10/10`, `10/10`, `10/10` | - | - | **`10/10`, `10/10`, `10/10`** (w/ `k1.25`, `0` edits!) | **`10/10`, `10/10`, `9/10`** (`0` edits @ 16K/36K) |
| **Live `128K` (`122,880` tok) Vault + `.phasepkt` (`Q8_0`)** | `10/10` (`244.0s` pf, `21.10 t/s`) | - | - | `9/10`, **`41.72 t/s` (`1.98x`)**, `1.69s` restore (`127x`) | **`10/10` (`0` edits) LIVE & COLD**, `113.7 MiB`, `3.23s` restore (`75.5x` vs FP16), `25.70 t/s` |
| **Live `256K` (`237,673` tok) Vault (`Q8_0` / `Q4_K_M`)** | - | - | - | - | **`9/10` exact @ `16.32 t/s` (`1.992 GiB`) / `9/10` exact @ `21.22 t/s` (`1.297 GiB`)** |
| **Pre-Speech `C_V` Super-Bus `L22` AUROC (Before Tok #0)** | **`1.0000`** (`L22_cv` & `L22_jsd`) | - | - | - | **`1.0000`** (`L22_cv`), `0.9800` (`L22_jsd`) |

---

## Five First-Principles Engineering & Physics Breakthroughs in Engine v14.1

1. **Engine v14.1 `hybrid_iswa` Graph Wiring Fix (`src/llama-graph.cpp`):** Prior to v14.1, `llm_graph_input_mem_hybrid_iswa` (`set_input`, `can_reuse`, `build_inp_mem_hybrid_iswa`) omitted the Biphasic FP16 Frontier, 3-Tier L2 mid-ring, REM-Thermometer auto-bias, and `PHASEATTN_DIAG_CV` tensor handles used by `build_attn_iswa_impl`. Wiring those 31 lines unlocks the entire Phase Memory Physics stack for `LLM_ARCH_LFM3` and all future hybrid Conv + SWA + Global architectures with bit-exact FP16 parity (`51.2253` vs `51.2264` at 32K, `0.002%` diff).
2. **Zero-Data Static Spectral X-Ray & 18/24 Exact FP16 Architecture:** Pure static weight analysis (`xray_lfm3_static.py`, 0 tokens) revealed that keeping all 13 conv layers (`0.61 MiB`) plus all 5 SWA-256 layers (`7.50 MiB` via `PHASEATTN_SWA_TYPE=f16`) unquantized leaves **18 of 24 layers at 100.0% exact FP16/FP32** even at 256K. Across the 6 global `64|64` NeoX Partial-RoPE layers, **`L22` (`S = 66,716.4`, `PR = 899.2`) and `L14` (`S = 40,940.9`, `PR = 715.2`) carry `75.35%` of total Synthesis-Bus energy**, while **`L18` collapses to a 50.5-rank bottleneck (`S = 125.8`, `530x` smaller than `L22`)**. Targeted `PHASEATTN_LAYER_TYPES` water-filling protects `[L22, L14]` for only `+36 to +68 MiB` at 256K.
3. **Long-Context Softmax-Dispersion Cure (Pure Inference-Time Physics):** `LFM3-1.7B-Zorai` uses `rope_type = "default"` without YaRN inverse-temperature scaling, causing Stock FP16 WikiText-2 PPL to drift from `19.4417` at 16K to `51.2253` at 32K. Applying inverse-temperature sharpening (`PHASEATTN_FP16_K_GAIN=1.35`) cures pure FP16 down to **`28.9018` (`-43.58%`)** and cuts `Flagship q2/e8 + WF` 32K PPL to **`23.2951` (`-54.52%`, 2.2x lower than Stock FP16)** while lifting `36K` and `64K` vaults from `9/10` to **`10/10` (0 edits)** and locking **`16/16` (`22/22` hops)** unconstrained agentic tool-calling at `K_GAIN=1.15`.
4. **3-Tier Fractal Edge Engine (`1.297 GiB` Total for Live `237,673`-Token Recall):** Chaining `L1 FP16[512] -> L2 phase_q2[8192] -> L3 phase_e8[256K]` with `L22, L14` water-filling runs **`103.19 t/s` at 32K (`+87.1%`)**, **`89.48 t/s` at 64K (`+27.2%`)**, **`22.77 t/s` at 128K (`2.16x`)**, achieves **`10/10` (0 edits)** live and cold `.phasepkt` (`113.66 MiB`, `3.23s` restore = `75.5x` faster than Stock FP16 prefill, 1-bit SHA-256 tamper rejected) at `122,880` tokens, and retrieves **`9/10` exact verbatim needles at `237,673` live tokens (`21.22 t/s` on `Q4_K_M` in `1.297 GiB` total)**.
5. **Cross-Family Law XV Universality (`AUROC = 1.0000` Before Token #0):** On a 24K archive with 10 grounded keys and 10 absent traps, even when the strict single-key prompt made the 1.7B verbal output head abstain (`NOT_FOUND`), **Super-Bus `L22`'s Specific Heat `C_V` (`PHASEATTN_DIAG_CV=1`) separated all 10 present keys from all 10 absent traps with zero overlap (`AUROC = 1.0000`) strictly before Token #0** on both pure FP16 and `11.04x`-compressed 3-Tier Fractal.

---

## Quick Start (Build & Run in 2 Minutes)

```bash
# 1. Build PhaseAttn Engine v14.1 on upstream llama.cpp (commit 1579b0254, Vulkan / CPU / CUDA):
git clone https://github.com/ggml-org/llama.cpp.git phase-attn-llamacpp
cd phase-attn-llamacpp
git checkout 1579b0254
git apply /path/to/llamacpp/phaseattn_llamacpp_vulkan_v14_1_1579b0254.patch

cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DGGML_VULKAN=ON
cmake --build build --target llama-server llama-cli llama-completion llama-perplexity llama-bench -j

# 2. RECOMMENDED EDGE 256K PRESET: 3-Tier Fractal + L22/L14 Super-Bus (1.297 GiB total on Q4_K_M, 1.992 GiB on Q8_0):
#    11.04x KV cut, 103.2 t/s @ 32K, 10/10 @ 128K, 9/10 @ 237K, exact CODE-EXEC-24 FP16 parity (13/24 Q8, 12/24 Q4)!
PHASEATTN_SWA_TYPE=f16 PHASEATTN_FRONTIER=512 PHASEATTN_MID_TIER=8192 PHASEATTN_MID_TYPE=phase_q2 \
  PHASEATTN_LAYER_TYPES="22:phase_q2/phase_e8,14:phase_q2/phase_e8" \
  ./build/bin/llama-server -m gguf/PhaseLFM3-1.7B-Zorai-Q4_K_M.gguf \
  -ngl 99 -fa on -c 262144 -b 512 -ub 512 -ctk phase_e8 -ctv phase_e8 -np 1

# 3. ZERO-SACRIFICE AGENTIC TOOL-CALLING PRESET (0.459 GiB KV @ 256K, 6.56x cut):
#    16/16 XML, 7/7 strict RFC-8259 JSON, 16/16 exact args, 22/22 cross-turn hops across 34K tokens (100% FP16 parity!):
PHASEATTN_SWA_TYPE=f16 PHASEATTN_FRONTIER=512 PHASEATTN_LAYER_TYPES="22:phase_q3/phase_q2,14:phase_q3/phase_q2" \
  PHASEATTN_ARCH_K_GAIN=1.15 \
  ./build/bin/llama-server -m gguf/PhaseLFM3-1.7B-Zorai-Q8_0.gguf \
  -ngl 99 -fa on -c 262144 -b 512 -ub 512 -ctk phase_q3 -ctv phase_e8 -np 1

# 4. BALANCED FLAGSHIP q2/e8 + SUPER-BUS PRESET (0.396 GiB KV @ 256K, 7.59x cut, 28.78 t/s @ 128K = 2.73x faster):
#    Exact 24/24 CODE-EXEC-24 pass/fail parity on Q8_0; add PHASEATTN_ARCH_K_GAIN=1.25 for >= 32K vaults (10/10 @ 36K/64K):
PHASEATTN_SWA_TYPE=f16 PHASEATTN_FRONTIER=512 PHASEATTN_LAYER_TYPES="22:phase_q3/phase_q2,14:phase_q3/phase_q2" \
  ./build/bin/llama-server -m gguf/PhaseLFM3-1.7B-Zorai-Q8_0.gguf \
  -ngl 99 -fa on -c 262144 -b 512 -ub 512 -ctk phase_q2 -ctv phase_e8 -np 1
```

## Honest Scope, Boundaries & Falsifications

- **Falsification X21 (`Q4_K_M` + 2-Tier `q2/e8` `CODE-EXEC-24` Dip):** On `Q4_K_M` weights, 2-Tier `q2/e8 + WF` dipped from `12/24` to `9/24` on blind Python coding, whereas **3-Tier Fractal + WF** matched Stock FP16 exactly (`12/24`) while running `23.2%` faster (`232.44s` vs `302.56s`) in `1.297 GiB` total. Use **3-Tier Fractal + WF** for `Q4_K_M`, and **`q3/e8 + WF + k1.15`** (for strict multi-turn agentic tools) or **3-Tier Fractal / Flagship `q2/e8 + WF`** for `Q8_0`.
- **Asymmetric Key-Dominance on 1.7B Agents:** Deep `1.125`-bit `phase_e8` Keys (`3-Tier`) preserve `16/16` XML and `7/7` strict JSON across `34K` tokens while blurring 5/22 deep cross-turn hops (`17/22`). Upgrading Keys to `phase_q3` while keeping `1.125`-bit `E8` Values (`q3/e8 + WF + k1.15`, `6.56x` KV cut) restores literal `16/16` args and `22/22` cross-turn hops.
- **Targeted `PHASEATTN_ARCH_K_GAIN` Guidance:** `K_GAIN=1.25..1.35` cuts `32K` WikiText-2 PPL by up to `-54.5%` and raises `36K/64K` vaults to `10/10`, but `K_GAIN=1.25` drops `-1` on short-context `Q8_0` `CODE-EXEC-24` (`13/24 -> 12/24`). Keep `K_GAIN` unset for short coding tasks and use `1.15..1.25` for `>= 32K` long-context / multi-turn agent runs.
- **Runtime Requirements:** Biphasic Frontier and 3-Tier Fractal rings require single-slot decoding (`-np 1`) and `-ub <= W_front` (`512`). For 6-layer `LFM3` `PHASEATTN_DIAG_CV=1` spatial tomography, use up to 8 sectors so the diagnostic graph fits inside the default ggml context pool.
- **Reproducible Benchmark Included:** Run [scripts/bench_lfm3_agentic_toolcall.py](scripts/bench_lfm3_agentic_toolcall.py) directly against your local `llama-server` to reproduce the 16-turn unconstrained tool-calling audit.

## Attribution, Modifications Notice & License

- **License:** **LFM Open License v1.0** (verbatim copy shipped in [LICENSE](LICENSE); permissive redistribution and commercial use below the $10,000,000 annual revenue threshold defined in Section 5).
- **Upstream Foundation Weights:** Liquid AI, Inc. ([`LiquidAI/LFM3-1.7B`](https://huggingface.co/LiquidAI/LFM3-1.7B)).
- **Backprop-Free Post-Training & Source GGUFs:** Mariusz Kurman (`@mkurman88`, [`mkurman/lfm3-1.7b-zorai`](https://huggingface.co/mkurman/lfm3-1.7b-zorai) & [`mkurman/lfm3-1.7b-zorai-GGUF`](https://huggingface.co/mkurman/lfm3-1.7b-zorai-GGUF)).
- **Notice of Modifications:** The packaged GGUF weight files (`Q8_0` and `Q4_K_M`) are redistributed bit-identical to `mkurman/lfm3-1.7b-zorai-GGUF` (verified via `MANIFEST_SHA256.json`). This release adds the PhaseAttn Engine v14.1 `llama.cpp` Vulkan runtime patch (including `hybrid_iswa` Biphasic Frontier / 3-Tier Fractal / REM-Thermometer / `DIAG_CV` support), static spectral X-ray, Rust SHA-256 Receipt #18, portable agentic benchmark script, and technical papers by James Jackson (`@unifiedenergy11`).
