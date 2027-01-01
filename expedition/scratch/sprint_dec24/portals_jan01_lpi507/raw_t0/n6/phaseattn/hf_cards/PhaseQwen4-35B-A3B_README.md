---
language:
- en
- multilingual
license: apache-2.0
library_name: gguf
pipeline_tag: text-generation
thumbnail: https://huggingface.co/unifiedenergy11/PhaseQwen4-35B-A3B/resolve/main/assets/phase_qwen4_cover.png
tags:
- phaseattn
- qwen4
- qwen4exp
- kv-cache
- e8-lattice
- phaselora
- llama-cpp
- vulkan
- long-context
- 1m-context
- agentic
- gguf
---

<p align="center">
  <img src="./assets/phase_qwen4_cover.png" alt="PhaseQwen4-35B-A3B Cover Art" width="100%"/>
</p>

# PhaseQwen4-35B-A3B (All-in-One Release, Engine v9.0 / v6.0)

> **NEW Engine v10.0 & 6-Page Physics of Intelligence Monograph ([Monograph PDF](./paper/physics_of_intelligence_monograph.pdf) | [7-Page White Paper](./paper/phase_memory_physics_whitepaper.pdf) | Receipt #13 `942be23667dd00d9...`):**
> - **Unified v10.0 Patch ([`llamacpp/phaseattn_llamacpp_vulkan_v10_1579b0254.patch`](./llamacpp/phaseattn_llamacpp_vulkan_v10_1579b0254.patch)):** Adds the **Thermodynamic Intelligence Observatory** (`PHASEATTN_DIAG_FILE` + `PHASEATTN_DIAG_MOE`), **Laws VIII-X** (Pure-FP16 `1.0000` causal pre-decision AUROC, Multi-Cartridge `.phasepkt` composition `10/10` 4-field cross-brain synthesis in `1.90s`, Live GPU L4 Sleep `10/10` up to `8x` & `~88.6x` E8), plus all v9.0 breakthroughs (Zero-Flag REM-Thermometer `7.2148` 32K WT-2 PPL on `PhaseQwen4-35B`, 3-Tier Fractal Memory, exact `H64` $\subset$ $E_8$, and `2 KB` $E_8$ Vulkan LUT).
> - **Sibling Releases:** [**`unifiedenergy11/PhaseGemma4-26B-A4B`**](https://huggingface.co/unifiedenergy11/PhaseGemma4-26B-A4B) (**`0.299 GiB` 256K KV**, beats FP16, `10/10` Multi-Cartridge & `~88.6x` L4 Sleep!) | [**`unifiedenergy11/PhaseGemma4-31B`**](https://huggingface.co/unifiedenergy11/PhaseGemma4-31B) (`256K` in `1.17 - 2.02 GiB`, fits 24 GB GPU, `1.0000` FP16 E/I circuit).

**PhaseQwen4-35B-A3B** is a Phase-Aware, Lattice-Hardened edition of **Qwen4-35B-A3B-Q4_K_M** (Apache-2.0) engineered for **1,048,576-token (1M) local GPU contexts in 1.61 to 2.59 GiB total KV+Indexer VRAM**, **FP16-class coding (`22-23/24`) and hard math (`56-57/60`) via our v6 Biphasic Working-Memory Frontier (`10-20 MiB`) + MMSE Key Temperature Equalization Law**, **16-turn 42K unconstrained agentic tool-calling (`16/16` XML, `7/7` JSON, `22/22` hops)**, **`10/10` 60K needle recall at 1.125 bits/element**, and **2x smaller (`132.26 MB`) zero-re-prefill 35B `.phasepkt` v5 multi-agent swarm handoff**.

Every component lives in **this single repository** (zero model retraining required for the v6 engine upgrade): the drop-in 3-shard `PhaseQwen4-35B-A3B` GGUF model (`Shard 2`, the `26.07 GB` 256-expert MoE knowledge bank, is **100% byte-identical** to stock Qwen4), standalone native `--lora` GGUF adapters, the unified `llama.cpp` Vulkan/CPU/CUDA v6 + v5 patches, the portable 35B `.phasepkt` v5 swarm script, the paper, and both Python+Rust cross-language SHA-256 master receipts.

> **Engine v6.0 Upgrade Highlights (Zero Weight Changes, Receipt `90c88f08ee124c62...`):**
> - **Biphasic Working-Memory Frontier (`PHASEATTN_FRONTIER=512|1024`) + Exact Split-KV LSE Merge:** Keeps the live reasoning scratchpad (`78.5%` of attention mass) in a `10-20 MiB` lossless FP16 ring buffer fused algebraically with the compressed 1M archive (`0.000000` Layer-3 CPU diff, `-0.0024` unfused Vulkan 32K parity).
> - **MMSE Key Temperature Equalization Law:** Cures the $(1 - \text{NMSE}_K)$ archive dot-product attenuation (`0.6804x` on `phase_e8`, `0.8860x` on `phase_q2`) that otherwise causes up to `3,000x` archive suppression against an uncompressed FP16 frontier. Automatic per-type gains (`1.0172x` `q3`, `1.0630x` `q2`, `1.4704x` `e8`, zero extra bits) lift `1.125b` `60K Long-Needle` from `1/10 -> 10/10` and drop `1.125b` 32K WT-2 PPL by **`-0.5101`** (`7.6566 -> 7.1465`).
> - **Layer-35 Synthesis-Bus Water-Filling (`PHASEATTN_WATERFILL=qwen4_l35`, `+0.132 GiB` @ 1M):** Upgrades only Layer 35 (`35:phase_q3/phase_q2`), lifting Flagship `2.594 GiB`/1M from v5 `53/60 -> 57/60` `MATH-60`, `17/24 -> 22/24` `CODE-24` (exact FP16 parity!), **`16/16` XML, `7/7` JSON, `16/16` ARGS, `22/22` hops** on `16-Turn 42K Agent` (`39.4 t/s`), and **`6.7772`** (`g=1.063`) / **`6.7166`** (`g=1.13`) 32K WT-2 PPL.
> - **Extreme `1.125b` (`1.612 GiB`/1M, `15.51x` cut, `44.0 t/s`):** `phase_e8/e8 + q4_0 + W=1024` hits **`56/60` `MATH-60`**, **`23/24` `CODE-24` (beats FP16!)**, **`10/10` `60K Long-Needle`**, and **`7.1465`** WT-2 PPL.
> - **`.phasepkt` v5 (`PHPKT535`) Ultra-Compact Swarm Codec:** Compact QSA `CIDX` (`0x43494458`) + `Q8_0` Gated DeltaNet cuts live 32K 35B handoff wire size **in half** (`267.07 MB -> 132.26 MB`, `5.91x` vs FP16 KV; `1.65s` restore, `0` re-prefill, `10/10` recall in `6.23s`, SHA-256 tamper rejected).

<p align="center">
  <img src="./assets/phase_qwen4_proof_card.svg" alt="PhaseQwen4-35B-A3B Verified Master Scorecard" width="100%"/>
</p>

---

## Why PhaseQwen4 Exists (The 4 Verified Breakthroughs)

1. **8x Lossless Compact QSA Indexer (`PHASEATTN_COMPACT_IDX=1`):**
   Upstream `qwen4exp` allocates `2 x 128` indexer rows per token even though QSA pooling uses `kpool = 4`, wasting 87.5% of indexer VRAM on dead raw keys and zero-padded slots. Our Compact QSA Indexer keeps only pooled keys (`(kv_size / 4 + 512) x 128`) plus a `4,096`-row `F16` ring buffer (`10 MiB` total).
   - **Bit-Exact Parity on 32K WikiText-2:** Stock `5.00 GiB` `f16` indexer = **`6.6228 +/- 0.13235`** vs Compact `0.635 GiB` `f16` indexer = **`6.6228 +/- 0.13235`** (`0.0000` delta).
   - **Live 1,048,576-Token (1M Context) GPU VRAM on AMD Radeon 8060S:** Drops total KV + Indexer memory from **`25.00 GiB` (FP16)** down to **`2.45 GiB` (`10.20x` cut, `43.1 t/s`)** at `phase_q2/e8 + q8_0` and **`1.59 GiB` (`15.70x` cut, `43.9 t/s`)** at `phase_e8/e8 + q4_0`.

2. **10-Layer Exact-`H64` Diverse STE `PhaseLoRA` Baked Into Shard 3 (MoE Shard 2 Untouched):**
   Qwen4-35B-A3B concentrates all 10 Full-Attention QSA layers (`blk.3, 7, 11, 15, 19, 23, 27, 31, 35, 39`) inside `Shard 3` (`4.56 GB`), while all 256 routed MoE experts reside inside `Shard 2` (`26.07 GB`). We trained a rank-32 Straight-Through Estimator `PhaseLoRA` matching `llama.cpp`'s exact `H64` Walsh-Hadamard block rotation on both `K` and `V` (`n_rot_k = 64, n_rot_v = 64`) and the exact 240-root Conway-Sloane E8 lattice on `8,192` diverse zero-leakage tokens (`Salesforce/wikitext` train split, verified 0 line overlap with test, plus code, multi-needle, and JSON), then baked the 60 attention tensors cleanly into `Shard 3` while also shipping `PhaseLoRA-Qwen4-35B-E8.gguf` (`13.13 MB`) as a standalone `--lora` for stock Qwen4 users.
   - **Blind 32K WikiText-2 PPL:** Cuts `phase_q2/e8` below `7.00` (`7.0362 -> 6.9466`, `-0.090`) and lifts zero-calibration `phase_e8/e8` (`1.125 bpe`) by `-0.105` (`7.4975 -> 7.3929`), while keeping `f16` locked within `+0.016` (`6.6228 -> 6.6390`).

3. **Unconstrained 16-Turn 42K Agentic Survival & 60K Long-Needle Recall at 1.125 to 1.69 bpe:**
   Tested live with **zero GBNF grammar guardrails**, 16 sequential security-audit turns, 7 strict JSON tool schemas, 22 multi-turn entity hops, and `89.1%` live KV cache reuse (`~42,254` tokens):
   - **`phase_q2/e8 + mu_V + Compact q8_0` (`2.45 GiB` @ 1M):** **`16/16` XML, `7/7` JSON, `16/16` ARGS, `22/22` HOPS** at **`39.88 t/s`** on Turn 16 (faster than Stock FP16 at `39.67 t/s`).
   - **`phase_e8/e8 + mu_V + Compact q4_0` (`1.59 GiB` @ 1M):** Rescues **+5 full agentic turns** over Stock Qwen4 (`8/16 ARGS, 17/22 HOPS, Turn 5 fail` -> **`16/16 XML, 7/7 JSON, 13/16 ARGS, 21/22 HOPS, Turn 11 first miss, 40.51 t/s`**).
   - **60K Long-Needle (`59,819` tokens, 10 disjoint keys):** **`10/10` (`100.0%`)** at **`1.69b`** AND **`10/10` (`100.0%`)** at **`1.125b`** (`phase_e8/e8`).

4. **World-First Live 35B Zero-Re-Prefill `.phasepkt` Swarm Memory Handoff in Native `llama-server`:**
   Our v5 `llama.cpp` patch inspects `phaseattn.kv_invariant` in GGUF adapter metadata inside `lora_should_clear_cache()` (`tools/server/server-common.cpp`). When an adapter modifies only `attn_q` and `attn_output` (zero `attn_k`, zero `attn_v`, zero `ssm_*` tensors), `llama-server` preserves live GPU KV + DeltaNet slots across live LoRA hot-swaps.
   - **Live 32K Proof:** Agent A (Base 35B, `scale=0.0`) prefilled `31,998` tokens in `73.11s` (`phase_q2/e8`) and sealed a SHA-256 `.phasepkt` (`267.07 MB` vs `781.20 MB` FP16 KV, `0.80s`). GPU Slot 0 was erased completely. Agent B hot-swapped to `PhaseQwen4-35B-QO-Swarm-Specialist.gguf` (`10.0 MB`, `scale=1.0`, `0` K/V/SSM violations), verified SHA-256, restored Slot 0 in `3.79s`, and answered all 10 buried needles with **`cache_n = 31,998`**, **`prompt_n = 102` (`0` archive re-prefill tokens)**, and **`10/10` (`100%`) recall in `7.28s` (`10.05x` faster than re-prefilling)**. A 1-bit tamper test was rejected by SHA-256 verification.

---

## Verified Benchmark Scorecard (Live AMD Radeon 8060S, Vulkan 1.4)

All numbers below are cryptographically sealed in [`receipts/phase_qwen4_35b_master_receipt.json`](./receipts/phase_qwen4_35b_master_receipt.json) (Python + Rust verified SHA-256: `26679611156108e45c61f35585baa24f76153de8900d6629bdcd9c9a74e68424`).

### 1. Live 1,048,576-Token (1M Context) Total KV + Indexer VRAM

| Mode (`-ctk` / `-ctv` + QSA Indexer) | Main KV (1M) | QSA Indexer (1M) | Total KV+Idx VRAM | Cut vs FP16 | Live Decode Speed |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Stock `f16` / `f16` (Uncompacted `f16`) | 20,480.00 MiB | 5,120.00 MiB | **25.000 GiB** | 1.00x | baseline |
| `phase_q2` / `phase_e8` + **Compact `q8_0`** | 2,160.00 MiB | 350.66 MiB | **2.452 GiB** | **10.20x** | **43.1 t/s** |
| `phase_q2` / `phase_e8` + **Compact `q4_0`** | 2,160.00 MiB | 190.35 MiB | **2.295 GiB** | **10.89x** | **42.3 t/s** |
| `phase_e8` / `phase_e8` + **Compact `q8_0`** | 1,440.00 MiB | 350.66 MiB | **1.749 GiB** | **14.30x** | **42.9 t/s** |
| `phase_e8` / `phase_e8` + **Compact `q4_0`** | 1,440.00 MiB | 190.35 MiB | **1.592 GiB** | **15.70x** | **43.9 t/s** |

### 2. Blind 32,768-Token WikiText-2 Perplexity (Stock vs PhaseQwen4-35B-A3B)

| Quantization Mode | Stock Qwen4-35B | PhaseQwen4-35B (Compact IDX) | Delta | Notes |
| :--- | :---: | :---: | :---: | :--- |
| `f16` / `f16` (Anchor) | `6.6228 +/- 0.13235` | `6.6390 +/- 0.13293` | `+0.016` | Tight FP16 anchor lock (0.0000 Compact IDX parity) |
| `q4_0` (Stock) vs `phase_q3` (PhaseQwen4) | `6.6642` (`7.03 GiB`) | `6.6659` (`4.40 GiB`) | `+0.002` | Matches Q4_0 quality at 37% less VRAM |
| `phase_q2` / `phase_e8` (`1.69b`, 0-cal) | `7.0318 +/- 0.13939` | **`6.9599 +/- 0.13744`** | **`-0.072`** | Crosses below `7.00` PPL zero-calibration |
| `phase_q2` / `phase_e8` (`1.69b`, `+mu_V`) | `7.0362 +/- 0.13952` | **`6.9466 +/- 0.14021`** | **`-0.090`** | Recommended 1M Agentic mode (`2.45 GiB`) |
| `phase_e8` / `phase_e8` (`1.125b`, 0-cal) | `7.4975 +/- 0.14998` | **`7.3929 +/- 0.14701`** | **`-0.105`** | Ultra-low-VRAM 1.125b lattice mode (`1.59-1.75 GiB`) |

### 3. Live 16-Turn 42K Unconstrained Agent (0 GBNF) & 60K Long-Needle Recall

| Model & KV Mode | 1M VRAM | XML Valid | JSON Valid | Exact Args | Cross-Turn Hops | First Miss | T16 Speed | 60K Needle (59,819 tok) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Stock `Qwen4-35B` (`f16`) | 25.00 GiB | 16/16 | 7/7 | 16/16 | 22/22 | None | 39.67 t/s | 10/10 (100%) |
| Stock `Qwen4-35B` (`phase_e8/e8`, `+mu_V`) | 1.59 GiB* | 14/16 | 7/7 | 8/16 | 17/22 | Turn 5 | 39.98 t/s | N/A |
| **PhaseQwen4 (`phase_q2/e8`, `+mu_V`, Cmp `q8`)** | **2.45 GiB** | **16/16** | **7/7** | **16/16** | **22/22** | **None** | **39.88 t/s** | **10/10 (100%)** |
| **PhaseQwen4 (`phase_e8/e8`, `+mu_V`, Cmp `q4`)** | **1.59 GiB** | **16/16** | **7/7** | **13/16** | **21/22** | **Turn 11** | **40.51 t/s** | **10/10 (100%)** (Cmp `q8`) |

*\*Stock `phase_e8/e8` baseline ran without Compact QSA Indexer (`2.66 GiB` @ 1M); PhaseQwen4 ran with Compact QSA Indexer (`1.59 GiB` @ 1M `q4_0` idx for 16T agent, `1.75 GiB` @ 1M `q8_0` idx for 60K needle).*

### 4. Live 35B Zero-Re-Prefill `.phasepkt` Swarm Handoff

| Metric | Agent A (Base 35B, `scale=0.0`) | Agent B (10 MB Q/O Specialist LoRA, `scale=1.0`) |
| :--- | :---: | :---: |
| Archive Length | `31,998` tokens | `31,998` tokens (`cache_n = 31,998`) |
| Archive Re-Prefill Tokens | `31,998` (initial read) | **`0`** (`prompt_n = 102` query suffix only) |
| Latency | `73.11s` prefill + `0.80s` save | `3.79s` verify/restore + **`7.28s` query (`10.05x` faster)** |
| Wire Artifact (`.phasepkt`) | `267.07 MB` vs `781.20 MB` FP16 KV (`2.93x` cut at 32K) | SHA-256 verified (`08d31449...`), 1-bit tamper rejected |
| 10-Needle Recall | Oracle archive | **`10/10` (`100.0%`)** |

---

## Operating Mode Guide & Honest Boundaries (v6.0 Updated, Zero Hype)

We publish every measured boundary alongside every win so you can pick the right operating point for your workload:

| Workload | Recommended Mode (v6.0 Patch) | 1M Context VRAM | Verified Behavior (Radeon 8060S) |
| :--- | :--- | :---: | :--- |
| **All-Round Flagship (Math, Coding, 1M Agents & Swarms)** | `phase_q2/e8` + `vmean` + Compact `q8_0` + `WATERFILL=qwen4_l35` + `FRONTIER=512` | **2.594 GiB** (`9.64x` cut) | **`57/60` MATH**, **`22/24` CODE (FP16 parity!)**, **`16/16` 42K Agent (`22/22` hops)**, **`6.7772`** PPL, **`44.5 t/s`** @ 1M |
| **Extreme VRAM-Starved 1M Coding, Math & 60K Retrieval** | `phase_e8/e8` + `vmean` + Compact `q4_0` + `FRONTIER=1024` | **1.612 GiB** (`15.51x` cut) | **`56/60` MATH**, **`23/24` CODE (beats FP16!)**, **`10/10` 60K Needle**, **`7.1465`** PPL, **`44.0 t/s`** @ 1M |
| **Zero-Frontier Minimalist 1M Agent (v5 Compatibility)** | `phase_q2/e8` + `vmean` + Compact `q8_0` | **2.452 GiB** (`10.20x` cut) | **`16/16` 42K Agent**, **`10/10` 60K Needle**, **`6.9466`** PPL |

**Measured Boundaries (v6.0 Receipt `receipts/phaseattn_v6_biphasic_receipt.json`):**
- **Closing the v5 Math/Coding Gap:** In v5 (without the Biphasic Frontier), `1.69b` scored `53/60` on `MATH-LOGIC-60` and `17/24` on `CODE-EXEC-24`. Enabling v6 `PHASEATTN_FRONTIER=512` + `PHASEATTN_WATERFILL=qwen4_l35` (`2.594 GiB` @ 1M) lifts that to **`57/60` (`95.0%`, 4/5 categories `12/12`)** and **`22/24` (`91.7%`, exact match to full `25 GiB` FP16)** while holding **`16/16` XML, `7/7` JSON, `16/16` ARGS, `22/22` hops** on the 16-turn 42K agent.
- **1.125b Agentic Ceiling (`1.612 GiB` @ 1M):** With `FRONTIER=1024` + `1.4704x` equalization, `phase_e8/e8` hits `56/60` Math, `23/24` Code, and `10/10` 60K Needle, while 16-turn 42K unconstrained tool-calling scores `13/16` XML (`12/16` ARGS, `4/22` hops) due to 1-bit E8 key variance beyond 38K tokens; use the `2.594 GiB` Flagship for `16/16` unconstrained agents.
- **Frontier & Compact QSA Constraints:** `PHASEATTN_FRONTIER=W` requires `n_stream == 1`, Flash Attention on, and `-ub <= W` (larger ubatches fall back cleanly to the archive). `PHASEATTN_COMPACT_IDX=1` targets streaming/append/suffix-reuse sessions (ring buffer covers latest `4,096` tokens).
- **`.phasepkt` v5 Wire Size (`PHPKT535`):** Cuts live 32K 35B handoff from `267.07 MB` (v5) to **`132.26 MB`** (`2.02x` smaller, `5.91x` vs FP16 KV; `1.65s` restore, `0` re-prefill, `10/10` recall).

---

## Repository Layout (Everything in One Repo)

```text
PhaseQwen4-35B-A3B/
|-- README.md                                              # This Model Card
|-- LICENSE                                                # Apache License 2.0
|-- MANIFEST_SHA256.json                                   # Full SHA-256 manifest of every file
|-- gguf/
|   |-- PhaseQwen4-35B-A3B-Q4_K_M-00001-of-00003.gguf      # Shard 1 (0.01 GB metadata/tokenizer)
|   |-- PhaseQwen4-35B-A3B-Q4_K_M-00002-of-00003.gguf      # Shard 2 (26.07 GB 256 MoE experts, 100% unmodified)
|   |-- PhaseQwen4-35B-A3B-Q4_K_M-00003-of-00003.gguf      # Shard 3 (4.56 GB, 60 Exact-H64 PhaseLoRA tensors baked)
|   `-- phase_qwen4_vmean_noleak.bin                       # Exact PHVM Value-centering vector (20,608 bytes)
|-- adapters/
|   |-- PhaseLoRA-Qwen4-35B-E8.gguf                        # Standalone native --lora for stock Qwen4-35B (13.13 MB)
|   `-- PhaseQwen4-35B-QO-Swarm-Specialist.gguf            # Certified KV-Invariant Q/O swarm adapter (10.0 MB)
|-- llamacpp/
|   |-- phaseattn_llamacpp_vulkan_v6_1579b0254.patch       # RECOMMENDED v6 patch (Biphasic Frontier + MMSE Eq + Waterfill + CIDX)
|   `-- phaseattn_llamacpp_vulkan_v5_1579b0254.patch       # Legacy v5 patch (Compact QSA + KV-Inv LoRA)
|-- scripts/
|   |-- run_phase_qwen4_swarm_v5_demo.py                   # v6 Ultra-Compact .phasepkt v5 (132 MB @ 32K) swarm demo
|   `-- run_phase_qwen4_swarm_demo.py                      # v5 .phasepkt swarm demo
|-- receipts/
|   |-- phaseattn_v6_biphasic_receipt.json                 # Python + Rust SHA-256 v6 Master Receipt (90c88f08...)
|   `-- phase_qwen4_35b_master_receipt.json                # Python + Rust SHA-256 v5 Master Receipt (26679611...)
|-- paper/
|   `-- phaseattn_paper.pdf                                # PhaseAttn technical paper
`-- assets/
    |-- phase_qwen4_cover.png                              # 1280x640 social cover art
    |-- phase_qwen4_banner.svg
    `-- phase_qwen4_proof_card.svg
```

---

## Quickstart (Engine v6.0)

### 1. Build Patched `llama.cpp` (Vulkan, CUDA, or CPU)

```bash
git clone https://github.com/ggml-org/llama.cpp.git
cd llama.cpp
git checkout 1579b0254
git apply /path/to/PhaseQwen4-35B-A3B/llamacpp/phaseattn_llamacpp_vulkan_v6_1579b0254.patch
cmake -B build -DGGML_VULKAN=ON -DCMAKE_BUILD_TYPE=Release
cmake --build build --config Release --target llama-server llama-cli llama-perplexity -j
```

*(For NVIDIA GPUs, swap `-DGGML_VULKAN=ON` for `-DGGML_CUDA=ON`; for Apple Silicon, `-DGGML_METAL=ON`.)*

### 2. Run 1M-Token Context in 2.59 GiB VRAM (Flagship v6: `57/60` Math, `22/24` Code, `16/16` Agent)

**Linux / macOS:**
```bash
export PHASEATTN_COMPACT_IDX=1
export PHASEATTN_IDX_TYPE=q8_0
export PHASEATTN_V_MEAN_FILE=./gguf/phase_qwen4_vmean_noleak.bin
export PHASEATTN_WATERFILL=qwen4_l35
export PHASEATTN_FRONTIER=512

./build/bin/llama-server \
  -m ./gguf/PhaseQwen4-35B-A3B-Q4_K_M-00001-of-00003.gguf \
  -c 1048576 -ub 512 -fa on -ngl 99 \
  -ctk phase_q2 -ctv phase_e8 \
  --host 127.0.0.1 --port 8080
```

**Windows PowerShell:**
```powershell
$env:PHASEATTN_COMPACT_IDX = "1"
$env:PHASEATTN_IDX_TYPE = "q8_0"
$env:PHASEATTN_V_MEAN_FILE = ".\gguf\phase_qwen4_vmean_noleak.bin"
$env:PHASEATTN_WATERFILL = "qwen4_l35"
$env:PHASEATTN_FRONTIER = "512"

.\build\bin\Release\llama-server.exe `
  -m .\gguf\PhaseQwen4-35B-A3B-Q4_K_M-00001-of-00003.gguf `
  -c 1048576 -ub 512 -fa on -ngl 99 `
  -ctk phase_q2 -ctv phase_e8 `
  --host 127.0.0.1 --port 8080
```

*(For extreme `1.61 GiB` 1M VRAM with `56/60` Math, `23/24` Code, and `10/10` 60K Needle, unset `PHASEATTN_WATERFILL`, set `PHASEATTN_IDX_TYPE=q4_0`, `PHASEATTN_FRONTIER=1024`, and use `-ctk phase_e8 -ctv phase_e8`.)*

### 3. Already Have Stock `Qwen4-35B-A3B-Q4_K_M`? Apply Standalone `PhaseLoRA` (`13.13 MB`)

```bash
./build/bin/llama-server \
  -m /path/to/Qwen4-35B-A3B-Q4_K_M-00001-of-00003.gguf \
  --lora ./adapters/PhaseLoRA-Qwen4-35B-E8.gguf \
  -c 1048576 -ub 512 -fa on -ngl 99 -ctk phase_q2 -ctv phase_e8
```

### 4. Run Live 35B Zero-Re-Prefill `.phasepkt` v5 Swarm Handoff (`132.26 MB` @ 32K)

```bash
python ./scripts/run_phase_qwen4_swarm_v5_demo.py \
  --server ./build/bin/llama-server \
  --model ./gguf/PhaseQwen4-35B-A3B-Q4_K_M-00001-of-00003.gguf \
  --lora ./adapters/PhaseQwen4-35B-QO-Swarm-Specialist.gguf \
  --vmean ./gguf/phase_qwen4_vmean_noleak.bin \
  --dn-mode q8_0 --frontier 512
```

### 5. Independently Verify the v6 SHA-256 Master Receipt

```bash
python -c "import hashlib,json,pathlib; d=json.loads(pathlib.Path('receipts/phaseattn_v6_biphasic_receipt.json').read_text()); c=d.pop('receipt_sha256'); h=hashlib.sha256(json.dumps(d,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()).hexdigest(); print('VALID' if h==c else 'INVALID', h)"
```

---

## Credits & License

- **Base Model:** Qwen4-35B-A3B by Alibaba Cloud Qwen Team (Apache-2.0). `Shard 2` (`26.07 GB`, 256 MoE experts + PLE) is distributed completely unmodified.
- **PhaseAttn / PhaseQwen4 Engineering:** Compact 8x QSA Indexer, 10-Layer Exact-`H64` STE `PhaseLoRA`, E8 Lattice KV Kernels (`phase_q3`, `phase_q2`, `phase_e8`), and Native KV-Invariant `.phasepkt` Swarm Runtime by James Jackson (`@unifiedenergy11`).
- **Source Ecosystem:** [`jacksonjp0311-gif/phase-attn`](https://github.com/jacksonjp0311-gif/phase-attn)
- **License:** Apache License 2.0 (see [`LICENSE`](./LICENSE)).
