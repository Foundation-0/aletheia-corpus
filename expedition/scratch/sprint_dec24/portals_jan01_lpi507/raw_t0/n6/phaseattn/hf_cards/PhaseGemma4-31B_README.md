---
language:
- en
- multilingual
license: apache-2.0
base_model: google/gemma-4-31B-it
library_name: gguf
pipeline_tag: text-generation
thumbnail: https://huggingface.co/unifiedenergy11/PhaseGemma4-31B/resolve/main/assets/phase_gemma4_cover.png
tags:
- phaseattn
- gemma4
- gemma-4-31b
- kv-cache
- e8-lattice
- keqv-fusion
- llama-cpp
- vulkan
- long-context
- 256k-context
- swarm
- gguf
---

<p align="center">
  <img src="./assets/phase_gemma4_cover.png" alt="PhaseGemma4-31B (Engine v7.0) Hero Cover Art" width="100%"/>
</p>

# PhaseGemma4-31B (All-in-One Release, PhaseAttn Engine v9.0 / Phase Memory Physics)

**PhaseGemma4-31B** is a self-contained, **zero-retraining** release packaging **Google's Gemma 4 31B-it (`Q4_K_M`, Apache-2.0)** with **PhaseAttn Engine v9.0** (`llama.cpp` native Vulkan/CPU patch) and our 7-page [**Phase Memory Physics White Paper PDF**](./paper/phase_memory_physics_whitepaper.pdf), cutting **262,144-token (256K) KV cache VRAM from `21.172 GiB` (FP16) down to `2.020 GiB` (`10.48x` total / `11.22x` global cut)** in Flagship mode and **`1.166 GiB` (`0.928 GiB` global, `18.16x` / `21.56x` cut)** in Extreme `1.125`-bit E8 mode.

With `17.065 GiB` `Q4_K_M` model weights + `2.020 GiB` 256K KV cache = **`19.085 GiB` total VRAM** (down from **`38.237 GiB`** in Stock FP16), **full 256K-context Gemma 4 31B fits comfortably inside a single 24 GB consumer GPU** with **exact `22 / 24` (`91.67%`) blind coding parity** (and `25.5s` faster wall clock than Stock FP16), **`10 / 10` (`100%`) 16K zero-re-prefill `.phasepkt` swarm recall**, and **`7.48 t/s` live 32K decode** (`90.12%` of Stock FP16 speed, faster total benchmark wall clock).

> **NEW in Engine v10.0 (Receipt #13 `942be23667dd00d9...` + [6-Page Physics of Intelligence Monograph PDF](./paper/physics_of_intelligence_monograph.pdf) + [`llamacpp/phaseattn_llamacpp_vulkan_v10_1579b0254.patch`](./llamacpp/phaseattn_llamacpp_vulkan_v10_1579b0254.patch)):**
> - **Law VIII (Live Silicon fMRI in Pure FP16):** Zero-confounder causal pre-decision Observatory (`PHASEATTN_DIAG_FILE`) hits **`1.0000` AUROC** strictly before Token #0 on `Gemma 4 31B` (`12.2K`) and reveals its exact E/I circuit: **`L35(0.98) -> L41(1.00 Excitatory) -> L47(0.07 = 0.93 Inverted Inhibitory Gate!) -> L53(1.00) -> L59(1.00 Lock)`**.
> - **Laws IX & X (Composable Multi-Cartridge `.phasepkt` Minds & Live GPU L4 Sleep):** Verified on sibling `26B-A4B`: `10/10` single + `10/10` 4-field cross-brain synthesis in `1.90s` (`82.3x` faster, `0` re-prefill) and `10/10` live GPU L4 Sleep up to `8x` (`36.07 t/s`) & `~88.6x` (`E8+4x`).
> - **Engine v9.0 Highlights (Receipt #12 `9bcf1cbbf39d06e3...` + [7-Page White Paper PDF](./paper/phase_memory_physics_whitepaper.pdf)):** Zero-Flag REM-Thermometer Auto-Calibration hits **`10 / 10` (`0` edits, `8.54 - 8.72 t/s`)** at pure `0.928 GiB` global E8 on `31B` with zero manual bias flags; 3-Tier Fractal speeds up 16K decode `+7.5%` (`9.18 t/s`).
> - **Sibling Releases:** [**`unifiedenergy11/PhaseGemma4-26B-A4B`**](https://huggingface.co/unifiedenergy11/PhaseGemma4-26B-A4B) (`0.299 GiB` 256K KV, faster than FP16!) | [**`unifiedenergy11/PhaseQwen4-35B-A3B`**](https://huggingface.co/unifiedenergy11/PhaseQwen4-35B-A3B) (`1M` context in `1.61-2.59 GiB`).
> - **Engine v8.0 Highlights Preserved (Receipt #11 `491d5f56df7dd4d1...`):** Branchless `2 KB` $E_8$ Vulkan LUT (`2.10x` 32K speedup: `3.18 -> 6.67 t/s`, `-517.4s` wall). `gguf/PhaseGemma4-31B-Q4_K_M.gguf` (`17.065 GiB`) is 100% byte-identical to upstream `unsloth/gemma-4-31B-it-GGUF` (Apache-2.0, zero retraining).

<p align="center">
  <img src="./assets/phase_gemma4_proof_card.svg" alt="PhaseGemma4-31B Verified Master Scorecard" width="100%"/>
</p>

---

## The Two New Mathematical Breakthroughs in PhaseAttn v7.0

### 1. Breakthrough #6: Gemma 4 Algebraic `K=V` Fusion (`PHASEATTN_GEMMA4_KEQV=1`)
Gemma 4 31B has `60` layers (`50` SWA-1024 local layers + `10` full 256K global layers at `blk.5, 11, 17, 23, 29, 35, 41, 47, 53, 59` with `n_head_kv = 4`, `head_dim = 512`). Across all 10 global layers:
- `k_eq_v = true` (zero separate `attn_v.weight`; `V = rms_norm(W_k x)` already lies on the unit sphere).
- NeoX Proportional RoPE rotates only **25%** of the `512` dimensions (`128` RoPE dims `[0..63, 256..319]`), leaving **`384` exact NoPE dimensions** (`[64..255, 320..511]`, `rope_freqs = 1e+30`) untouched.
- Stock `llama.cpp` still allocates two separate `512`-dim KV tensors (`1,024` dims/head), duplicating all `384` NoPE dimensions.

By folding `K`'s learned norm scale onto Query `Q` across the `384` NoPE dims:
$$Q_{\text{nope}}^\top K_{\text{nope}} = (Q_{\text{nope}} \odot \gamma_{K,\text{nope}})^\top V_{\text{nope}}$$
we unify `K` and `V` into **one single overlapping `640`-dim `H64`-aligned buffer** per KV head:
```text
[ K_rope (128 dims) | V_nope (384 dims) | V_rope_src (128 dims) ] = 640 dims/head
```
- **Lossless `1.60x` KV cut before a single bit of quantization** (Gate 0 exact unfused 1,901-token `'London'` logprob: Stock FP16 `-0.000076`, Algebraic K=V FP16 `-0.000060`, K=V + W512 FP16 `-0.000066`).
- **Zero-Copy Native Vulkan FlashAttention:** Packs `v_misalign_blocks` into unused bits `16..23` of `p.mask_n_head_log2` (zero push-constant growth), keeping `f16`, `phase_q3`, `phase_q2`, and `phase_e8` 100% native on Vulkan with zero buffer copy.
- **Independent SWA Control (`PHASEATTN_SWA_TYPE=phase_q3`):** Keeps all 50 local SWA-1024 layers crisp at `3.25b` (`243.75 MiB` total, `4.92x` cut) while global 256K layers compress to `2.25b` or `1.125b`.

### 2. Breakthrough #7: Post-Restore Partial FP16 Frontier + MMSE Key Temperature Equalization
Restoring a `.phasepkt` onto a blank GPU previously invalidated `front_cell_id`, leaving the Biphasic FP16 working-memory frontier switched off (`fmode = 0`) until a full `W` new tokens accumulated. In v7.0, `get_frontier_f0()` dynamically tracks live post-restore cells so **FP16 working memory activates on token #1 immediately after `.phasepkt` restore**, fusing the compressed archive `[0 .. f0-1]` with live FP16 working memory `[f0 .. n_kv-1]`.

Direct 3-point live ablation on the exact same `16K` `1.125`-bit `K=V phase_e8` `.phasepkt` (`0.928 GiB` global @ 256K):
1. **Before fix (`fmode = 0`, frontier inactive after restore):** **`0 / 10`** (pulled `ZR-...-KRYPTON`, then collapsed into `-S-S-S-` repetition).
2. **Post-restore FP16 frontier ON, `arch_k_gain = 1.00` (MMSE gain OFF):** **`1 / 10`** (`9x "Not provided"` as the uncompressed FP16 frontier drowned out the `0.68x`-attenuated E8 archive).
3. **Post-restore FP16 frontier ON, `arch_k_gain = 1.4704` (v7 default):** **`7 / 10` exact (`10 / 10` needles located)**, zero repetition collapse.

---

## Verified Benchmark Scorecard (Live AMD Radeon 8060S, Vulkan 1.4)

Every metric below is cryptographically sealed in [`receipts/phaseattn_v7_gemma4_receipt.json`](./receipts/phaseattn_v7_gemma4_receipt.json) (Python + Rust `phaseattn-gpu.exe` verified SHA-256: `dff0cdc8c58e85d6f65fca37591ec94d7acca80d3ee0e0d977b3715f47699a59`).

### 1. Live `262,144`-Token (256K) GPU KV VRAM & 1,901-Token Parity

| Mode (`-ctk` / `-ctv`) | Global 256K KV | SWA 1K KV | **Total 256K KV** | **Cut vs FP16 (Total / Global)** | Total VRAM w/ Q4_K_M | 1.9K `'London'` Logprob | 0K Gen |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `stock_f16` (Baseline) | `20,480 MiB` (`20.00 GiB`) | `1,200 MiB` | **`21.172 GiB`** | `1.00x / 1.00x` | `38.237 GiB` | `-0.000076` | `11.5 t/s` |
| `stock_q4_0` | `5,760 MiB` (`5.625 GiB`) | `337.5 MiB` | **`5.955 GiB`** | `3.56x / 3.56x` | `23.020 GiB` | - | `10.1 t/s` |
| `v7_q2e8_w512_swa_q3` (Drop-In) | `2,200 MiB` (`2.148 GiB`) | `243.75 MiB` | **`2.386 GiB`** | **`8.87x / 9.31x`** | `19.451 GiB` | `-0.000228` | `11.0 t/s` |
| **`v7_keqv_q2_w512_swa_q3` (Flagship)** | **`1,825 MiB` (`1.782 GiB`)** | `243.75 MiB` | **`2.020 GiB`** | **`10.48x / 11.22x`** | **`19.085 GiB`** | **`-0.000065`** | `11.3 t/s` |
| **`v7_keqv_e8_w1024_swa_q3` (Extreme)** | **`950 MiB` (`0.928 GiB`)** | `243.75 MiB` | **`1.166 GiB`** | **`18.16x / 21.56x`** | **`18.231 GiB`** | `-0.008606` (`99.14%`) | `11.3 t/s` |

### 2. End-to-End Live Intelligence, Swarm Handoff & 32K Speed

| Live Benchmark (Radeon 8060S) | `stock_f16` (`21.172 GiB`) | **`v7_keqv_q2_w512_swa_q3` (`2.020 GiB`, Flagship)** | **`v7_keqv_e8_w1024_swa_q3` (`1.166 GiB`, Extreme)** |
| :--- | :---: | :---: | :---: |
| **Blind `CODE-EXEC-24`** (24 Python unit tests) | `22 / 24` (`91.67%`) in `611.28s` | **`22 / 24` (`91.67%`)** in **`585.75s`** (`25.5s` faster, identical pass map) | **`22 / 24` (`91.67%`)** in **`591.24s`** (`20.0s` faster, identical pass map) |
| **16K 10-Needle `.phasepkt` Swarm Handoff** | `2,026.17 MB` FP16 KV eq. | **`10 / 10` (`100%`) EXACT** (`3.76s` restore, `22.13s` query = **`9.15x` faster**, `9.44 t/s`, tamper rejected) | **`10 / 10` (`100%`) EXACT, `0` edits** (`PHASEATTN_ARCH_LSE_BIAS=-3.0..-4.5`, **`7.95 t/s`**, tamper rejected; `7/10` at `bias=0`) |
| **Live `32K` Decode (`llama-bench -d 32768 -n 32`)** | `8.30 t/s` (`wall = 750.44s`; `64K = 6.74 t/s`) | **`7.48 t/s`** (`90.12%` of Stock, **faster total wall `738.68s`**) | **`6.67 t/s`** (**`2.10x` vs v7 `3.18 t/s`**, `80.4%` of Stock, `806.0s` wall) |
| **Cross-Family Zero-Regression (`PhaseQwen4-35B-A3B`)** | - | **`PASS` (`rc = 0`, `ok = True`)** | - |

---

## Quick Start: Build Engine v9.0 & Run 256K Gemma 4 31B in 1.17 - 2.02 GiB KV

### 1. Build Patched `llama.cpp` (Vulkan / CPU / CUDA)
```bash
git clone https://github.com/ggml-org/llama.cpp.git phase-attn-llamacpp
cd phase-attn-llamacpp
git checkout 1579b0254
git apply /path/to/llamacpp/phaseattn_llamacpp_vulkan_v9_1579b0254.patch

cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release -DGGML_VULKAN=ON
cmake --build build --target llama-server llama-cli llama-bench -j
```

### 2. Run Flagship 256K Mode (`2.020 GiB` KV, `10.48x` Cut, `10/10` Swarm, `22/24` Code)
```bash
PHASEATTN_GEMMA4_KEQV=1 PHASEATTN_SWA_TYPE=phase_q3 PHASEATTN_FRONTIER=512 \
  llama-server -m gguf/PhaseGemma4-31B-Q4_K_M.gguf \
  -c 262144 -b 1024 -ub 512 -fa on -ngl 99 \
  -ctk phase_q2 -ctv phase_q2 --reasoning-budget 0
```

### 3. Run Extreme Sub-GiB Global Mode (`0.928 GiB` Global / `1.166 GiB` Total KV, `21.56x` Cut, Zero-Flag Auto-Bias `10/10` Exact!)
```bash
PHASEATTN_GEMMA4_KEQV=1 PHASEATTN_SWA_TYPE=phase_q3 PHASEATTN_FRONTIER=1024 \
  llama-server -m gguf/PhaseGemma4-31B-Q4_K_M.gguf \
  -c 262144 -b 1024 -ub 512 -fa on -ngl 99 \
  -ctk phase_e8 -ctv phase_e8 --reasoning-budget 0
```
*(Add `PHASEATTN_MID_TIER=8192 PHASEATTN_MID_TYPE=phase_q2` for 3-Tier Fractal mode: `9.18 t/s` live 16K decode, `+7.5%` faster!)*

### 4. Reproduce the 16K 10-Needle Zero-Re-Prefill `.phasepkt` Swarm Demo
```bash
python scripts/run_phase_gemma4_swarm_demo.py \
  --server /path/to/phase-attn-llamacpp/build/bin/llama-server \
  --model gguf/PhaseGemma4-31B-Q4_K_M.gguf \
  --mode q2
```

---

## Honest Boundaries & Scope

- **Flagship `q2` vs Extreme `e8`:** Use **`v7/v8_keqv_q2_w512_swa_q3` (`2.020 GiB`)** as the zero-tuning default (`10/10` exact 16K swarm recall, `22/24` blind coding parity `25.5s` faster than Stock FP16, `7.48 t/s` @ 32K). Extreme **`v8_keqv_e8_w1024_swa_q3` (`0.928 GiB` global / `1.166 GiB` total @ 256K)** now reaches **`10 / 10` (`0` edits, 100% spelling-perfect)** with `PHASEATTN_ARCH_LSE_BIAS=-3.0` to `-4.5` and **`6.67 t/s` @ 32K (`2.10x` speedup via the `2 KB` branchless LUT)**; note that optimal `|delta_b*|` scales with effective archive distractor count $N_{\text{eff}}$ and cuts off sharply above `|delta_b| >= 6.0` (`1/10` at `-6.0`, `0/10` at `-9.0`), so it is exposed explicitly rather than hard-coded.
- **`.phasepkt` Context Checkpoints:** Default `llama-server` saves `2` context checkpoints (`325.03 MiB`) inside the `586.30 MB` (`q2`) / `532.01 MB` (`e8`) 16K slot files; pure compressed 16K KV state is `~270.5 MiB` (`q2`) / `~216.6 MiB` (`e8`) vs `2,026.17 MB` FP16.
- **RL Reasoning Turn Framing:** `Gemma 4 31B-it` is an RL reasoning model; pass `--reasoning-budget 0` (or `chat_template_kwargs: {"enable_thinking": false}`) for clean direct output without thinking-token drift.

---

## Repository Contents & Ecosystem Links

- `gguf/PhaseGemma4-31B-Q4_K_M.gguf` (`17.065 GiB`): Byte-identical Apache-2.0 `Q4_K_M` GGUF (`unsloth/gemma-4-31B-it-GGUF` / `google/gemma-4-31B-it`).
- `llamacpp/phaseattn_llamacpp_vulkan_v9_1579b0254.patch` (plus `v8`, `v7`): Unified Engine v9.0 patch (Zero-Flag REM-Thermometer Auto-Calibration + 3-Tier Fractal Memory + `2 KB` branchless E8 LUT + Gemma 4 `K=V` Fusion + Universal GQA/ISWA Biphasic Frontier + Post-Restore Frontier + Qwen4 CompactIdx + NVIDIA `coopmat2` fix).
- `paper/phase_memory_physics_whitepaper.pdf`: Flagship 7-page **Phase Memory Physics** technical white paper (all 7 Laws, 4 vector figures, all 12 receipts, honest falsifications `X1-X5`).
- `receipts/phaseattn_v9_fractal_thermodynamics_receipt.json`, `receipts/phaseattn_v8_memory_physics_receipt.json`, & `receipts/phaseattn_v7_gemma4_receipt.json`: Cross-language Rust+Python verified Master Receipts #12 (`9bcf1cbbf39d06e3...`), #11 (`491d5f56df7dd4d1...`), and #10 (`dff0cdc8c58e85d6...`).
- `scripts/run_phase_gemma4_swarm_demo.py`: Reproducible 16K `.phasepkt` swarm handoff script.
- `MANIFEST_SHA256.json`: Full SHA-256 manifest for every file in this repository.
- **Main PhaseAttn Repository:** [github.com/jacksonjp0311-gif/phase-attn](https://github.com/jacksonjp0311-gif/phase-attn)
- **Sibling Release (`Qwen4-35B-A3B` 1M Context):** [huggingface.co/unifiedenergy11/PhaseQwen4-35B-A3B](https://huggingface.co/unifiedenergy11/PhaseQwen4-35B-A3B)

## License & Attribution

Apache License 2.0. Base weights: Google DeepMind (`google/gemma-4-31B-it`, Apache-2.0), GGUF quantization: Unsloth (`unsloth/gemma-4-31B-it-GGUF`, Apache-2.0). PhaseAttn Engine v7.0, Algebraic `K=V` Fusion, Biphasic Working-Memory Frontier, and benchmark receipts: Copyright 2026 James Jackson. See [LICENSE](./LICENSE).
