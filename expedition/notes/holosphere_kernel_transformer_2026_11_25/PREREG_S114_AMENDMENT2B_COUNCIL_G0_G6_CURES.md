# PREREG-S114-AMENDMENT2B: Pre-GPU Council `G0–G6` / `F1–F6` Hardening Addendum for `HoloSphere-V3` (`T = 8192`, `15M -> 50M`)

- **Protocol ID:** `PREREG-S114-AMENDMENT2B-COUNCIL-G0-G6-CURES-V1`
- **Status:** `LOCKED_PRE_RUN` (pre-run SHA-256 recorded in `verification/AUDIT_LOG.md` strictly prior to any Slot-6 RTX 3080 execution)
- **Immutable Parent Protocols (Frozen & Verified Untouched):**
  - `PREREG_S114_SILISPHERE_FUSED_ENTITY.md` (`5fa927a06933c3cff057b65f75c1d2f190e10f1e420303d582dfb7c802ee69a4`)
  - `PREREG_S114_AMENDMENT1_S107_S108_CONVERGENCE.md` (`b661b54359dacd455813f4d83e6547e0a89036afb6d527566c2a97f905e89a12`)
  - `PREREG_S114_AMENDMENT2_V3_T8192_SCALEUP.md` (`6d0f9a18131e5cc01b3c07b4e11a21a7e3edcca015c2f770d7024b5c86286000`)
- **Triggering Pre-GPU Audit Source:** Frontier Convergence Discovery Council Synthesis (`verification/reports/COUNCIL_CONVERGENCE_FRONTIER_2026_11_25.md`, Inquiry 3 — numerical, quantization-dynamics, and optimization kill-gates `G0–G7` / `F1–F7`).
- **Updated Executable Harness:** `track-s114-holosphere-geometry-silicon/v3_scaleup/holosphere_v3_ablation.py` & `test_v3_scaleup_r5.py` (all changes applied strictly BEFORE any Slot-6 GPU run).

---

## 1. Pre-GPU Architectural & Numerical Cures Baked Into `HoloSphere-V3` (`F1–F6`, `G0–G6`)

| Cure / Gate | Numerical Trap Identified Pre-GPU | Exact Implemented Fix in `holosphere_v3_ablation.py` | Pre-GPU CPU Verification Receipt (`CUDA_VISIBLE_DEVICES=""`) |
| :--- | :--- | :--- | :--- |
| **`F1` / `G6`** | Pure orthogonal `H_256 x bent4` gives `<e_k, v_t> = 0` for distinct bytes (`~92–94%` dead Step-0 Woodbury readouts). | Added strictly causal depthwise byte conv `CausalDepthwiseByteConv(kernel_size=4, groups=D, bias=False)` (`4*D` params: `2,048` at `15M`, `3,072` at `50M`; **`0` token lookup-table params!**) right after `H_256 x bent4` on Row 3. | Distinct-byte adj cos: `0.0` (raw) -> **`0.480659`** (conv4); causality leak = **`0.0`**; 16-symbol bigram linear probe (`chance=0.0625`): raw `0.0547` -> **`1.0000` (`16x` chance `>= 2x` gate!)**. |
| **`F2` / `G0`** | Unnormalized `H_4^2 = 4 I_4` diverges (`2^16 = 65,536` -> FP16 `Inf` by iter 16). | Enforced exact orthonormal `H_4 / 2` scaling in stdlib `G0` check + live PyTorch `SiliquantA16BlockH4STE` RMS ratio check `[0.95, 1.05]`. | `h4_half_gram_err = 0.0`, `iter16_amax = 1.0`, live quant/FP RMS ratio = **`0.99872`**. |
| **`F3` / `G2`** | `BF16`/`FP16` `S_ckpt` drifts (`> 1e-2` at `gamma = 0.99999`), and `FP16` `pow_gamma` flushes `gamma = 0.50^31` to `0.0`. | Forced `S_ckpt`, `s_0`, `u_0`, `w_su2`, `w_q_fast`, and `chunk32_holosphere_layer` strictly in **`FP32`** (never BF16/FP16 even inside autocast!), plus updated VRAM budget for **`FP32 S_ckpt`**. | `gamma=0.50, t=31`: FP32 `4.6566e-10` vs FP16 `0.0`; `gamma=0.99999, t=31`: FP32 rel err **`4.68e-7`** vs FP16 `1.0`; live `s_end.dtype == float32`. |
| **`F4` / `G3`** | `A_16` `int8` EF chatter / windup if `beta_ef = 1` or decay applied to quantized EF. | Updated `A16Int8ErrorFeedbackAdamW`: `beta_ef = 0.99`, hysteresis `h = 0.10 * s_blk`, `||ef||_inf <= 2 * s_blk` clamp, and decoupled weight decay strictly on **FP32 master weights ONLY**. | Live 2-step smoke on Rows 2 & 3: `beta_ef = 0.99`, `max_ef_over_s_le_2 = 2.0`, `hyst_active_frac = 82.2–82.8%`. |
| **`F5` / `G4`** | `CayleySU2` `32.5x` geodesic step lock-in at `||w|| = 8` + `27%` detached NR radial gradient leak. | Added `CayleyInverseFisherPrecond` (`||w|| <= 8.0` clamp + exact `(1 + ||w||^2)/2` inverse-Fisher backward preconditioner) + `S3UnitNormTangentSTE` per-step `T_U S^3` tangent projection on every `SU(2)` update. | Precond err **`4.58e-7`**; `||g_rad|| / ||g||` = **`5.3e-8 <= 1e-3`**; live Row 3 `max ||w|| = 0.0326 <= 8.0`. |
| **`F6` / `G5`** | `int8` `S_prefix` shadow tile traps entries `< s_q / 2` at `0` (absorbing-zero recency bias when `Delta < 0.089 * M_r`). | Added `G5` shadow desync check + budgeted **`FP16` shadow tile (`+16 KiB/seq/layer`)** inside `estimate_v3_vram_budget()`. | `500`-trial near-margin test: `int8` desync `25.6%` vs **`FP16` shadow `0.0% <= 1.0%`**. |

---

## 2. Updated Exact `CS-08 <= 0.5%` Parameter Parity (Including `CausalDepthwiseByteConv4`)

Verified bit-identically by pure-stdlib `--budget-json` (`payload_sha256 = 641eff1ac6ac8edc0cdc5d6db73b73d6eef2d5d5b2baba544cf95e3c5aeaab09`) AND live CPU-instantiated PyTorch `nn.Module`s (`0` discrepancy):

- **`15M` (`D = 512, H = 16, L = 6, V = 260, C = 32`):**
  - `Row0_RoPE_nGPT`: `15,281,153` non-emb (`+133,120` tok_emb, `0.0000%`)
  - `Row1_CayleySU2` / `Row2_Step0_A16BlockH4_Int8EF`: `15,281,921` non-emb (`+133,120` tok_emb, `+0.0050%`)
  - **`Row3_HoloSphereV3_UnifiedCellOp`:** **`0`** tok_emb, `2,048` `byte_conv4`, **`15,234,817`** non-emb (**`-0.3032% <= 0.5%`**, strictly fewer non-emb and total params than Row 0!)
- **`50M` (`D = 768, H = 24, L = 10, V = 260, C = 32`):**
  - `Row0_RoPE_nGPT`: `50,357,761` non-emb (`+199,680` tok_emb, `0.0000%`)
  - `Row1_CayleySU2` / `Row2_Step0_A16BlockH4_Int8EF`: `50,359,681` non-emb (`+199,680` tok_emb, `+0.0038%`)
  - **`Row3_HoloSphereV3_UnifiedCellOp`:** **`0`** tok_emb, `3,072` `byte_conv4`, **`50,424,193`** non-emb (**`+0.1319% <= 0.5%`**, strictly fewer total params than Row 0!)

---

## 3. Updated Exact `8 GiB` `GA104M` `T = 8192` VRAM Budgets With Strict `FP32 S_ckpt` + `FP16` Shadow (`< 6.5 GiB` Ceiling)

| Config (`T = 8192, C = 32`, `S_ckpt = FP32`) | Naive Unchunked Act (MiB) | `Chunk32` Ckpt Total (MiB) | Act Cut | Peak VRAM `int8`-EF (GiB) | Peak VRAM FP32-Opt (GiB) | Headroom `< 6.5 GiB` (MiB) | Row 3 `O(1)` vs Row 0 KV State (MiB) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`15M` (`B=4, D=512, L=6`)** | `13,824.00` | `498.00` | `27.76x` | **`1.527`** (`1,563.85 MiB`) | `1.582` | **`5,092.15`** | `1.78` vs `384.00` (`215.58x`) |
| **`S117 Ref` (`B=4, D=512, L=12`)** | `27,648.00` | `996.00` | `27.76x` | **`2.226`** (`2,279.66 MiB`) | `2.334` | **`4,376.34`** | `3.56` vs `768.00` (`215.58x`) |
| **`50M` (`B=2, D=768, L=10`)** | `17,280.00` | `622.50` | `27.76x` | **`1.909`** (`1,955.27 MiB`) | `2.091` | **`4,700.73`** | `2.23` vs `480.00` (`215.58x`) |
| **`50M` (`B=4, D=768, L=10`)** | `34,560.00` | `1,245.00` | `27.76x` | **`2.817`** (`2,884.60 MiB`) | `2.999` | **`3,771.40`** | `4.45` vs `960.00` (`215.58x`) |
| **`50M` (`B=1, D=768, L=10`)** | `8,640.00` | `311.25` | `27.76x` | **`1.456`** (`1,490.61 MiB`) | `1.638` | **`5,165.39`** | `1.11` vs `240.00` (`215.58x`) |

All pass/kill/partial gates `V3-G1..V3-G4` from `PREREG_S114_AMENDMENT2_V3_T8192_SCALEUP.md` remain strictly unchanged and binding, augmented by pre-run gates `G0`, `G2`, `G3`, `G4`, `G5`, and `G6` above (all `6/6` passed on CPU with `torch.compile(fullgraph=True, backend="aot_eager") max_diff_vs_eager = 0.0`).
