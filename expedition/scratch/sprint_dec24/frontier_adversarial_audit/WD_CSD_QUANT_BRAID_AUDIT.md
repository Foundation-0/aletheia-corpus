# WD-CSD Calibrator Edge-Case & `SOP-22b` W8/W4 Quantization Braid Audit (CPU-Only)

**Audited:** `wd_csd_calibrator.py` (`592L`) + real `Dory2.0-4B-BF16` `layers.5.mixer.{q,k}_proj` (`2` heads, `D=128`, `T=512`, `delta=1e-3`, `CUDA_VISIBLE_DEVICES=""`).

## 1. Edge-Case Red-Team (`wd_csd_calibrator.py`)
- **PASS:** `rank0_sk_only` (`inv=0.0`), `rank1_both` (`inv=1.09e-15`), `near_sing_1e14` (`inv=1.11e-16, condL=64.0`), and `heavy_tail_5000` (`0` violations, `pruned=50.28%`).
- **[P1 Bug] `rank0_both` & `tiny_scale_1e-20` CRASH (`line 175`):** When `||Sigma|| <= 1e-12`, `sq_scale = clamp_min(1e-12)` -> `a_inv ~ 1e-16` -> `c_mat ~ 1e-32 < eig_floor=1e-30` in `_spd_pow`, clamping `c_half` up `10x` and failing `Riccati residual 99.0 > 1e-10`. Fix: normalize `a_inv, b_mat` by `sq_scale, sk_scale` before `_spd_pow` (or return `I` when `max_eig <= 1e-15`).
- **[P1 Bug] `NaN q_batch` Silently Accepted (`evaluate_certified_bounds_fp32`):** Missing `torch.isfinite(q_batch).all()` check allows `NaN` queries to pass with `soundness_violations=0, err=0.0` (because `NaN < NaN` is `False`).

## 2. `SOP-22b` Braid: Real `Dory2.0-4B-BF16` L5 NoPE Offline Weight Folding × `W8` / `W4`
Evaluating `(W_q' = L_q^T W_q, W_k' = L_k_inv W_k)` on linear NoPE logits (`alpha_sharp = 76.70`, `0` pruning violations across all runs):

| `max_cond` | `cond(L)` | Pruned (`L5`) | `W8_ten` Rel / KL | `W4_row` Rel / KL | `W4_g128` Rel / KL | `W4_ten` Rel / KL |
|---:|---:|---:|---:|---:|---:|---:|
| `1.0` (`box+ball`) | `1.00` | `38.64%` | `0.33%` / `0.0004` | `5.72%` / `0.0984` | `2.48%` / `0.0392` | **`8.77%`** / `0.3501` |
| `2.0` (`wd_csd`) | `2.00` | `40.93%` | `0.29%` / `0.0006` | `4.34%` / `0.0579` | `2.40%` / `0.0191` | `8.45%` / `0.2482` |
| `4.0` (`wd_csd`) | `4.00` | `47.00%` | `0.34%` / `0.0003` | **`4.07%`** / `0.0308` | `1.99%` / `0.0074` | `9.63%` / **`0.3616`** |
| `8.0` (`wd_csd`) | `8.00` | `49.78%` | `0.38%` / `0.0007` | `4.31%` / `0.0227` | `1.81%` / `0.0078` | `9.44%` / `0.3538` |
| **`16.0` (Pareto)** | **`16.00`** | **`51.27%`** | `0.37%` / `0.0006` | `4.33%` / **`0.0234`** | **`1.80%`** / **`0.0068`** | `9.40%` / `0.2936` |
| `64.0` (`wd_csd`) | `55.02` | `51.56%` | `0.37%` / `0.0005` | `4.30%` / `0.0212` | `1.79%` / `0.0066` | `9.32%` / `0.2620` |

## 3. Exact Pareto Frontier & 2 Destructive-Interference Walls
1. **Constructive Braid on Per-Row / Group-128 `W4` (Pareto `max_cond = 16.0`):** `WD-CSD` equalizes anisotropic row scales (SmoothQuant effect), **cutting `W4_g128` KL `5.8x` (`0.0392 -> 0.0068`) and `W4_row` KL `4.2x` (`0.0984 -> 0.0234`)** while lifting pruning `38.64% -> 51.27%` (`99.4%` of `mc=64`'s `51.56%` at `3.4x` lower `cond(L)`!).
2. **Wall 1 (Per-Tensor `W4`):** Stretching rows without per-row scales degrades `W4_ten` (`8.77% -> 9.63%`, `KL=0.3616` at `mc=4`); per-channel or `g128` scales are mandatory for `W4`.
3. **Wall 2 (Pre-`QK-Norm` Folding Trap):** Folding `(L_q^T, L_k_inv)` into `(W_q, W_k)` *before* `q_norm`/`k_norm` breaks `(L_q^T q)^T (L_k_inv k) = q^T k` (`postRN_MAE` explodes **`199x`**: `0.15 -> 29.86` at `mc=64`). Fold strictly *after* `QK-Norm` (or apply `(L_q, L_k_inv)` at runtime post-norm).
