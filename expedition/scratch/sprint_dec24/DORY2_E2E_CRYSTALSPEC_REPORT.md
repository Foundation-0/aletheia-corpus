# Dory 2.0 4B End-to-End `CrystalSpec v7` Laptop Engine & `KG-336B` Long-Context Gate (`LPI-339b`, `$0.00` Cloud)

- **Overall Verdict:** **PASS (`5/5` E2E Gates + `4/4` Kernel Gates + `89/89` `0`-Spill `sm_86` Kernels + `3× -I` R4 Byte-Exact)** · **Cloud Spend:** **`$0.00`**
- **Headline Throughput (`8 GiB` RTX 3080 Laptop, Real Stage-1A `2.8405 GiB` Checkpoint `fdfd623b5182`):**
  - **`k=4` Exact Decode (`Mode 2`, Fused `sm_86` + Sparse `relu²` + CUDA Graph):** **`56.57 tok/s`** (**`7.04×`** over Stage-1A eager `8.04 tok/s`, **`6.08×`** energy cut `10.186 -> 1.675 J/tok`, `3,965 MiB = 3.87 GiB` VRAM).
  - **`k=4` Lossless Self-Speculative (`Mode 3`, `k=1->4` + Shared Prelude `I` + `<6 µs` SAM):** **`55.83 tok/s`** mean (**`61.18 tok/s`** on `code`, `+7.5%` over `M=1`!), **`0 / 192` mismatches** vs exact `k=4`, `4,077 MiB` (`3.98 GiB`) VRAM.
  - **Parameter-Free `direct_margin` Adaptive Exit (`Mode 5`, 2-Level `k=2 -> k=4`, no 1-bit sign):** **`87.77 tok/s`** (**`10.92×`** over eager, **`1.143 J/tok` = `0.875 tok/J`**, `94.71%` forced-teacher `k=4` agreement, `3,857 MiB` VRAM).
- **Decisive `KG-336B` Pre-Spend Verdict (`1K–8K` Context Diagnostic):** **PIVOT Stage-1B (`$1.80` H200 + `$2.00` Nebius) from repair-only Option (A) to Option (B) `k=1->4` Self-Distillation + Reasoning/Code/IFBench** (+ cheap `0.15` auxiliary `last_loop` regularizer for 8K top-1 flip damping).
- **Compliance & Safety:** Clean-room Apache-2.0 (`0` Neutrino code/bins, `0` Claude/Anthropic `H4`), `WEIGHTS=0` in `expedition/`, `PYCACHE=0`, `0` bare `assert`s, `0` host-path literals, ALL GPU runs wrapped in `systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0` + `host_resource_guard.py --min-mem-gib 12 --require-gpu-idle`, verified `torch.cuda.memory_allocated() == 0` and `nvidia-smi = 2 MiB` idle on every teardown.

---

## 1. Objective 1 — Precision-Matched `sm_86` Mixed W4A16 + W8A16 + `split_k` + Exact Sparse `relu²` `down_proj` (`dory2_mixed_sm86.cu`)

### 1.1 Exact Precision Audit of `$HOME/hf-releases/dory2-4b-crystalspec-stage1/model.safetensors`
Header inspection confirmed `1,010` serialized tensors (`3,049,950,440 B = 2.8405 GiB`):
- **158 W4A16 modules** (`w_striped` `int32` `[K, N//8]` + `scales` `fp16` `[K//128, N]`): all 23 GDP `v/k/q` + 22/23 `z_proj` (fused into `(14336, 3072)` on 22 layers and `(11264, 3072)` on `L18`), 21/23 GDP `out_proj`, 22/23 MLP `up_proj`, 13/23 MLP `down_proj`, `L12/L42` fused `qkv` (`(5120, 3072)`), `L05` `q/v/o`.
- **74 W8A16 modules** (`q_weight` `int8` `[N, K]` + `scales` `fp16` `[N, K//128]`): `embed_tokens` + `lm_head` (`131072×3072`), 10 `KG-335G-2` pinned MLP `down_proj` (`[3,6,8,10,27,29,34,36,43,51]`), 23 fused GDP `[b_proj, a_proj]` (`(384, 3072)`), recurrent GQA `L19/L33` fused `qkv` (`(5120, 3072)`), `L26` fused `qk` (`(4096, 3072)`), `L19/26/33` `o_proj`, `L00/L21` `out_proj`, `L18` `z_proj`, `L03` `up_proj`, `L05` `k_proj`.
- **BF16 / FP32:** `L26.v_proj` (`1024×3072`), `state_update.proj` (`3072×3072`), 38 `loop_conditioning.{down,up}_proj` (`256×3072`, `3072×256`), norms, `conv1d`, `A_log`/`dt_bias` (FP32), `kv_gauge_adapter` (`72 KiB` FP16). Precomputing the exact 10-state `(k, idx)` loop-conditioning tables and freeing the 152 redundant `gamma/beta/gate/adapter_gate` head projections cuts resident GPU weights to **`2,743.55 MiB` (`2.679 GiB`)**.

### 1.2 Compilation, PTXAS Zero-Spill Audit & W8A16 Bandwidth (`KERNEL_SM86_BENCH.json`)
- **PTXAS (`nvcc -O3 -arch=sm_86 -Xptxas -v`):** **`89 / 89` compiled kernel entry points = `0 B` stack frame, `0` spill stores, `0` spill loads**, max `60` registers (`gdp_step_fused_kernel`), all GEMV/WMMA/sparse/GQA kernels `<= 48` registers.
- **Exact FP16-Scale Precision:** All W4/W8 kernels read the checkpoint's native `__half` scales directly with zero BF16 mantissa truncation. `50 / 50` linear parity cases across `M in {1, 2, 4, 8, 16}` and `5` Dory shapes PASS (`worst_fp16_err = 0.000977 <= 1e-3`, `worst_bf16_err = 0.007812 <= 1e-2`).
- **Zero-I2F BF16 Magic-Bias `0x4300` (`128.0 + q`):** Added native 3-instruction BF16 nibble unpack in `dequant_u4_to_v2<__nv_bfloat16>`, accelerating `M=2..16` `G6`-WMMA across all W4 shapes.

| W8A16 `M=1` Shape (BF16 I/O) | `N × K` | Latency (`µs`) | Achieved `GB/s` | `%` Peak (`384 GB/s`) | Gate (`>= 85%`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`lm_head` (W8)** | `131072 × 3072` | **`1,104.65`** | **`370.45`** | **`96.47%`** | **PASS** |
| **`mlp.up_proj` (`L03` W8)** | `12288 × 3072` | **`107.15`** | **`358.08`** | **`93.25%`** | **PASS** |
| **`mlp.down_proj` (10 pinned W8)** | `3072 × 12288` | **`108.73`** | **`352.89`** | **`91.90%`** | **PASS** |
| **`rec_attn.qkv` (`L19/33` W8)** | `5120 × 3072` | **`47.10`** | **`339.48`** | **`88.41%`** | **PASS** |
| `rec_attn.o_proj` (W8) | `3072 × 3072` | `29.74` | `322.73` | `84.04%` | *(small mat)* |
| `gdp.ba_fused` (W8) | `384 × 3072` | `7.83` | `153.99` | `40.10%` | *(launch floor)* |

### 1.3 Static-Workspace `split_k > 1` (`M = 2..8`) + `G6`-WMMA (`M = 16`) Speedup
Enabling automatic static-workspace `split_k > 1` on `G6`-WMMA for `M = 2..8` eliminates the `M = 4..8` `split_k = 1` bottleneck:
- `proj_3072_w4`: `M=4` `60.70 -> 28.47 µs` (**`2.13×`**), `M=8` `61.62 -> 29.36 µs` (**`2.10×`**), `M=16` `33.02 µs`.
- `proj_3072_w8`: `M=4` `89.27 -> 39.27 µs` (**`2.27×`**), `M=8` `90.62 -> 40.42 µs` (**`2.24×`**).
- `gdp_ba_w8 (384×3072)`: `M=4` `63.30 -> 13.00 µs` (**`4.87×`**), `M=8` `64.41 -> 13.29 µs` (**`4.85×`**).
- `attn_qkv_w4 (5120×3072)`: `M=4` `69.07 -> 49.72 µs` (**`1.39×`**), `M=8` `69.84 -> 49.64 µs` (**`1.41×`**).
- `lm_head_w8 (131072×3072)`: `M=2` GEMV `1.111 ms`; `M=4` WMMA **`1.415 ms`** (`1.50×` vs GEMV); `M=8` WMMA **`1.366 ms`** (`2.75×` vs GEMV `3.752 ms`).

### 1.4 Exact Zero-Skipping Sparse `relu²` `down_proj` (`TWCR-v1` Breakthrough)
Column-major `[K, N]` (W8) / `[K, N//2]` (W4) storage paired with GPU-resident warp-ballot compaction (`relu2_compact_kernel`, 0 host sync, 100% CUDA-Graph safe, 0 extra weight bytes) achieves **exact numerical parity vs dense** (`worst_fp16_err = 0.000244 / 0.000488 <= 1e-3`, `worst_bf16_err = 0.000977 <= 1e-2`, including `0%` and `100%` nonzero edge cases):

| Batch `M` | Active Cols / `12,288` (Void `%`) | W4 Dense -> **Sparse (`µs`)** | W4 Speedup / **Eff. `GB/s`** | W8 Dense -> **Sparse (`µs`)** | W8 Speedup / **Eff. `GB/s`** |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **`M = 1`** | `1,244` (**`89.88%`**) | `60.67 ->` **`19.11`** | **`3.18×`** / **`1,018.7`** | `106.97 ->` **`29.24`** | **`3.66×`** / **`1,311.4`** |
| **`M = 2`** | `1,943` (`84.19%`) | `158.90 ->` **`43.06`** | **`3.69×`** / `452.1` | `115.61 ->` **`58.75`** | **`1.97×`** / `652.5` |
| **`M = 4`** | `2,843` (`76.86%`) | `110.50 ->` **`66.23`** | **`1.67×`** / `293.9` | `133.30 ->` **`101.38`** | **`1.32×`** / `378.2` |
| `M = 8` | `3,783` (`69.21%`) | `109.36 -> 163.97` | `0.67×` *(WMMA crossover)* | `128.67 -> 215.99` | `0.60×` *(WMMA crossover)* |

- **Fused Non-Linear & Recurrent Parity (`M=4` with rollback snapshots vs `modeling_dory2.py`):** `conv1d_silu_step` = **`0.0`** (out/state/hist), register-resident `gdp_step_fused` (`11.90 µs` at `M=1`) = **`0.0`** (out/state/rollback-hist0), `gated_group_rms_norm` = **`0.0`**, `argmax_margin` (`V=131,072`, all 32 warp lanes verified) = **`0.0`**, `nope_gqa_decode` + folded `affine_diag` gauge = `0.000732` (1 BF16 ULP).

---

## 2. Objectives 2 & 3 — Full End-to-End Fused & CUDA-Graphed 5-Mode Benchmark (`DORY2_E2E_BENCH.json`)

Evaluated apples-to-apples on the exact same `3` real prompts (`math`: `3x+7=28`, `code`: `is_prime`, `prose`: memory-bandwidth/speculation explanation; `64` greedy tokens each = `192` tokens total) directly on `$HOME/hf-releases/dory2-4b-crystalspec-stage1/`:
- **Prefill Logit Parity vs Stage-1A Eager:** `math`: `max_diff=0.3398, cos=0.999333, top1=True`; `code`: `max_diff=0.2993, cos=0.999568, top1=True`; `prose`: `max_diff=0.2500, cos=0.999733, top1=True`.
- **Mode 2 Greedy Match vs Stage-1A Eager:** **`97.92%`** (`100.0%` code, `100.0%` prose, `93.75%` math — 1 late-token BF16 rounding divergence).
- **Peak GPU Footprint:** **`4,097.2 MiB` (`4.001 GiB`)** on `nvidia-smi` (`<= 4.2 GiB` gate PASS, **`3.999 GiB` free** on `8 GiB` RTX 3080), `end_allocated_bytes = 0 B`, `nvidia-smi = 2 MiB` idle after teardown.

| Mode (`k=4` target unless noted) | Mean `tok/s` (`code / math / prose`) | Speedup vs Eager | `E[L]` / `alpha` (`p1`) | Exact Match vs `k=4` | `nvidia-smi` (`MiB`) | NVML Power (`W`) | Energy (`J/tok` / `tok/J`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **1. Eager Stage-1A W4A16 (`k=4`)** | **`8.04`** (`8.06 / 8.11 / 8.03`) | `1.00×` | — | Ref (`eager`) | `3,439` | `80.05` | `10.186` / `0.0982` |
| **2. Fused `sm_86` + Sparse `relu²` + CUDAGraph (`k=4, M=1`)** | **`56.57`** (`56.9 / 57.1 / 55.7`) | **`7.04×`** | `1.00` / — | **`100%` (`97.9%` vs eager)** | **`3,965`** | `80.48` | **`1.675`** / **`0.5968`** |
| **3. Lossless `k=1->4` + Shared `I` + `<6 µs` SAM** | **`55.83`** (**`61.2`** / `54.9 / 51.4`) | **`6.94×`** | `3.005` / `0.739` (`82.7%`) | **`0 / 192` mismatches** | **`4,077`** | `78.10` | **`1.730`** / **`0.5781`** |
| **4. Lossless `k=2->4` + Shared `I` + `<6 µs` SAM** | **`49.55`** (`54.7 / 50.1 / 43.8`) | **`6.16×`** | `3.205` / `0.818` (`88.7%`) | **`0 / 192` mismatches** | **`4,097`** | `82.10` | `2.060` / `0.4854` |
| **5a. `direct_margin` 2L Exit (`th=0.125`, `k_bar=2.01`)** | **`87.77`** (`88.9 / 86.9 / 87.5`) | **`10.92×`** | — | `94.71%` FT (`23.4%` free) | **`3,857`** | `78.57` | **`1.143`** / **`0.8749`** |
| **5b. `direct_margin` 2L Exit (`th=0.497`, `k_bar=2.13`)** | **`81.68`** (`87.0 / 85.4 / 76.7`) | **`10.16×`** | — | `93.65%` FT (`42.2%` free) | **`3,857`** | `81.37` | **`1.237`** / **`0.8084`** |

- *Run Energy:* `0.69085 Wh` (fused 4-mode benchmark). *Disclaimer: Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*
- **Honest Serial Break-Even Insight (`CS-06`):** Exact graph profiling measured `full k=4 M=1 = 17.03 ms`, `prelude I = 1.43 ms`, `draft k=1 R+O = 6.48 ms` (`7.91 ms` total), `draft k=2 R+O = 9.89 ms`, `target k=4 R+O M=4 = 24.88 ms`. Thus serial `k=1->4` at `L=3` takes `3×7.91 + 1.43 + 24.88 = 50.04 ms`, requiring **`E[L] >= 2.94` (`p1 >= 82%`)** to beat our already-saturated `17.03 ms` `M=1` engine. On `code` (where `<5.24 µs` SAM adds 13 free copy tokens), Mode 3 already beats `M=1` (`61.18 vs 56.90 tok/s`, `+7.5%`). Lifting `k=1->4` neural acceptance from `83–87% -> >95%` via self-distillation pushes `E[L]` to `~3.75` (**`~75–85+ tok/s` lossless `k=4`**!).

---

## 3. Objective 4 — Decisive Pre-Spend `1K–8K` Long-Context `last_loop` vs `per_loop` Diagnostic (`DORY2_LONGCTX_DIAG.json`)

Executed natively on local RTX 3080 (`$0.00` cloud, `1,091.0 s`, `24.11 Wh`, `3,696.8 MiB` peak alloc, `0 B` teardown, `2 MiB` idle smi) with true committed-past exposure (`256`-token streaming chunks + `64` token-by-token AR continuation steps):

### 3.1 Held-Out Streaming Long-Context PPL & True AR Continuation Drift (`WT2-eval` + `C4-eval`, `1K -> 8K`)

| Context | `per_loop` Stream PPL (`WT2 / C4`) | `last_loop_raw` Ratio (`Stream / AR`) | `last_loop_raw` AR `KL` | **`last_loop_raw` AR Top-1 Flip** | `last_loop_gauge` (`72 KiB`) Ratio / AR `KL` |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **`1,024`** (`768` exp.) | `5.546 / 20.524` | **`1.00375×`** / `0.9822×` | `0.010334` | **`3.125%`** (`4/128`) | `1.00548×` / `0.011660` *(worse)* |
| **`2,048`** (`1,792` exp.) | `6.680 / 16.711` | **`1.00417×`** / `1.0044×` | `0.034899` | **`5.469%`** (`7/128`) | `1.00797×` / `0.028476` *(stream worse)* |
| **`4,096`** (`3,840` exp.) | `7.052 / 16.770` | **`1.00373×`** / `1.0123×` | `0.015812` | **`6.250%`** (`8/128`) | `1.00580×` / `0.018332` *(worse)* |
| **`8,192`** (`7,936` exp.) | `7.107 / 17.580` | **`1.00560×`** / `0.9777×` | `0.012071` | **`11.719%`** (`15/128`) | `1.00712×` / `0.012282` *(worse)* |

- **Zero-train `damp_diag_025` (`72 KiB`) is FALSIFIED at `1K–8K`:** It worsens streaming PPL ratio at ALL 4 lengths (`1.0055–1.0080×` vs raw `1.0037–1.0056×`) and worsens AR KL at `1K, 4K, 8K`. **Drop `damp_diag_025`!**

### 3.2 Needle-in-a-Haystack (`1K/2K/4K/8K × 5` Depths) & Reasoning/Code (`12` Tasks)

| Arm | NIAH Single (`1K/2K/4K/8K`) | NIAH Multi-Distractor (`4K/8K`) | No-Needle Decoy FP | Reasoning/Code Pass (`Math / Code`) | Forced-Teacher Flip vs `per_loop` | Free-Run Exact Traj Match |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`k=4 per_loop`** | **`20/20` (`100%`)** | **`2/2` (`100%`)** | `0/2` | `2/12` (`1/6`, `1/6`) | `0.00%` | `12/12` |
| **`k=4 last_loop_raw`** | **`20/20` (`100%`)** | **`2/2` (`100%`)** | `0/2` | **`2/12`** (`1/6`, `1/6`) | **`1.74%`** (`1.70%` M / `1.79%` C) | `1/12` |
| `k=4 last_loop_gauge` | `20/20` (`100%`) | `2/2` (`100%`) | `0/2` | `2/12` (`1/6`, `1/6`) | `1.60%` | `0/12` |
| `k=2 per_loop` | — | — | — | `2/12` (`1/6`, `1/6`) | `1.53%` (`98.47%` agree) | `1/12` |
| `k=1 per_loop` | `20/20` (`100%`) | `2/2` (`100%`) | `0/2` | `4/12` (`3/6`, `1/6`) | `4.60%` (`95.40%` agree) | `0/12` |

*(Honest Law-4 note on `4C`: raw completion prompts with `128`-token cap truncated verbose `k=4` CoTs before `FINAL:`, explaining `2/12` vs `4/12` for terser `k=1`; critically, `per_loop` and `last_loop_raw` tie identically at `2/12` with only `1.74%` forced-teacher flip.)*

### 3.3 Hard Data-Driven `KG-336B` Stage-1B Recommendation (`$1.80` Modal H200 + `$2.00` Nebius)
- **VERDICT: PIVOT TO OPTION (B) (`k=1->4` Self-Distillation + Reasoning/Code/IFBench) + Cheap `0.15` Auxiliary `last_loop` Consistency Loss.**
  1. **Why NOT repair-only Option (A):** Raw `last_loop` already achieves `1.0056×` streaming PPL at `8K` (`+0.56%`), **`20/20` (`100%`) NIAH**, **`2/2` (`100%`) multi-needle distractor retrieval**, and **`0.0 pp` reasoning/code pass-rate drop** while cutting KV cache **`2.50×`**. Spending `$3.80` strictly on KV gauge repair solves a non-catastrophic `0.56%` PPL gap.
  2. **Why Option (B) is Highest ROI:** Our fused `sm_86` `M=1` engine (`56.57 tok/s`) puts lossless `k=1->4` self-speculation right at its `82%` serial break-even wall (`55.83 tok/s` mean). Distilling `k=1` (and `k=2`) toward `k=4` (`KL(P_4 || S_1)`) + verified reasoning/code/IFBench SFT (`85%` loss weight) lifts `k=1->4` acceptance from **`83–87% -> >95%`**, directly unlocking **`75–85+ tok/s` 100% lossless `k=4`** on this exact `8 GiB` laptop GPU!
  3. **Free Long-Context Insurance (`15%` auxiliary loss):** Because `last_loop` AR top-1 flip rate *does* scale monotonically from `3.13% (1K) -> 11.72% (8K)`, adding a lightweight `0.15 * KL(P_4^{per} || S_4^{last})` term on `4K–8K` chunks inside the same H200 run damps 8K flip drift at `$0.00` extra cloud cost.

---

## 4. Verification & Artifact Digest Index

All source files pass 3-mode Python R4 (`-I -B`, `-I -O -B`, `-I -B -W error` byte-exact), `0` bare `assert`s, `0` host-path literals, `PYCACHE=0`, `WEIGHTS=0`, and `sha256sum -c dory2_e2e_crystalspec/SHA256SUMS` (`OK`). See `dory2_e2e_crystalspec/SHA256SUMS` for full digests.
