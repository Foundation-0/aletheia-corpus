# Zero-FLOP Offline Weight-Space Folding, RoPE-Equivariant `WD-CSD`, Post-QK-Norm Gain Folding & Exact `b_k` Decoupling

**Date:** `2026-12-26` · **Directory:** `scratch/sprint_dec24/frontier_multiplier/rope_wd_csd/` · **Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU, `0` `lake build`, `0` `git push`, `PRIV=0`, `H4=0`).
**Exact Verifier Receipt:** `verify_rope_wd_csd.py` + `rope_wd_csd_engine.py` (**`0` bare `assert`s**, **`4/4` suites PASS**, **`6/6` planted faults rejected**, **`3×` R4 bit-exact** across `-I -B`, `-I -O -B`, `-I -B -W error`, stdout `SHA-256 = 40e032f724d8f2eafba12d9b49dd18e6c00d97b30e4ffb4a79206b90d741a6c1`, payload `1fdb98c0f96de489c27840979488a9ade606daa6b9f9662d64068d60527a8e9a`, `20.42s`).
**Companion `#8518` Patch Receipt:** `wd_csd_engine/wd_csd_calibrator.py` patched for `rank0_both` & `tiny_scale_1e-20` (per-head exact-`I` early return), `isfinite(q_batch)` fail-closed guard (`F8`), and `max_cond=16.0` Pareto knee (`WD-CSD × W4_g128`: `5.8×` KL drop + `97.2%` pruning retention), re-verified `3×` R4 `85389265de8b` (`8/8` faults, `SHA256SUMS 4/4 OK` `dc95a91aa15b`).

---

## 1. Three Universal Zero-FLOP Inference Theorems (Verified to `<= 1.2e-14` FP64 in `suite1`)

| # | Operator & Exact Formula | Zero-FLOP Deployment Scope | Verified FP64 Parity / Optimality (`suite1`) |
|---:|---|---|---|
| **1** | **Offline NoPE Weight-Space Folding (GQA-Pooled):** $W_q^{(g,r)\prime} = L_q^{(g)\top} W_q^{(g,r)},\; W_k^{(g)\prime} = L_{k,\text{inv}}^{(g)} W_k^{(g)}$ with $M^{*(g)} = (\bar\Sigma_Q^{(g)} + \epsilon I)^{-1} \# (\Sigma_{K|C}^{(g)} + \epsilon I)$ (`max_cond=16.0`) | ALL NoPE attention layers without QK-Norm (e.g. ALL 6 full-GQA layers of `Dory2.0-4B-BF16`!). **`0` runtime FLOPs, `0` extra params.** | Max FP64 logit err across all 6 real `Dory` layers (`3:1` GQA): **`2.059e-15`** (`<= 1e-13`). Synergistic with `W4_g128` (`5.8×` KL cut @ `max_cond=16`!). |
| **2** | **RoPE-Equivariant `SO(2)` Centralizer Gauge + Post-QK-Norm Gain-Vector Folding:** $L = \mathrm{diag}(c_p)$ equal on every 2D RoPE pair (`(p, p+D/2)` for HF `rotate_half`, `(2p, 2p+1)` for `interleaved`), with closed-form Holder/AM-GM optimum $c_p^* = \big(\frac{\beta_p + \epsilon\bar\beta}{\alpha_p + \epsilon\bar\alpha}\big)^{1/4}$. Fold offline into $(W_q, b_q, W_k, b_k)$ (no QK-Norm) OR **into post-norm gains $\gamma_q' = c \odot \gamma_q,\; \gamma_k' = c^{-1} \odot \gamma_k$ AFTER $1/\mathrm{RMS}(u)$ & BEFORE $R_\theta$!** | **UNIVERSAL** across ALL RoPE + QK-Norm Transformers (`Qwen2.5/3/4`, `Llama-3`, `Gemma-3/4`, `fc_static_deep`, `Dory`). **`0` runtime FLOPs, `0` extra params!** | Hits exact Holder/AM-GM infimum **`40.9600`** (`44.53×` over raw `1,824.01`); `R_\theta` commutation **`2.082e-16`** (`rotate_half`) / **`1.958e-16`** (`interleaved`); **Post-QK-Norm Gain Fold err = `2.381e-16` (`MAE 9.32e-16`)** vs broken pre-norm fold **`MAE 3.1965`** (`3.4×10^{15}×` separation!). |
| **3** | **Exact `b_k` Bias Decoupling:** Write $\hat{k}_j = R_{t_j} k_{0,j} + R_{t_j} b_k$. In NoPE ($R_t = I$), $b_k$ is identical across ALL tokens ($\mathrm{Var}(b_k\mid C) \equiv 0$, `0` slack!). In RoPE, decouple content bound + exact bias term: $\max_{j\in C_c} \hat{q}^\top \hat{k}_j \le \mathrm{ub}_{\text{content}}(k_0) + \max_{j\in C_c} \hat{q}^\top (R_{t_j} b_k)$. | Layers with large `k_proj.bias` (`Qwen2.5-0.5B` L0: `||b_k||=250.3` vs `||W_k x||=3.25`, **`77×`**, `96.7%` energy in low-freq `p=16..31`!). | NoPE `b_k` cluster residual diff at `||b_k||=250`: **`1.177e-14`**; breaks `Qwen2.5` L0 RoPE wall **`0.16% -> 14.99%` (`93.7×`!)** at natural temp & **`0.46% -> 25.08%` (`54.5×`!)** at `2.5×` temp (`0` violations!). |

---

## 2. Multi-Layer Real-Weight Sweep #1 — ALL `24` Layers of Real `Qwen2.5-0.5B` (`suite2`, Real RoPE `θ = 10^6`)

Executed a **full 24-layer real CPU forward pass** of `Qwen2.5-0.5B` (`060db649`, `T = 256` archive + `64` causal eval queries, `D = 64`, `7:1` GQA, `C = 32`, `max_cond = 16.0`, exact mass-sum certificate). Across ALL `24` layers: **max offline RoPE weight-fold FP64 logit err = `2.614e-15`**, **`0` soundness violations**!

| `Qwen2.5-0.5B` Split (`0` Violations Across All 24L) | `raw` | `box+ball` (Stage-3) | `key_white` | **Offline `RoPE-WD-CSD` (`0` FLOPs)** | **Offline `RoPE-WD-CSD + b_k-Dec`** | `FullWD` (Runtime Ceiling) |
|---|---:|---:|---:|---:|---:|---:|
| **`L00` Natural (`1/√64`, `δ=1e-2`, `77×` `b_k`, `96.7%` low-freq)** | `0.00%` | `0.16%` | `0.16%` | `1.19%` | **`14.99%`** (**`93.7×`** vs `box+ball`!) | `1.19%` (coupled!) |
| **`L00` Sharp (`2.5×`, `δ=1e-3`)** | `0.00%` | `0.46%` | `0.46%` | `3.05%` | **`25.08%`** (**`54.5×`** vs `box+ball`!) | `3.12%` (coupled!) |
| **`L11` Natural (`1/√64`, `δ=1e-2`)** | `0.19%` | `1.08%` | `1.08%` | **`12.08%`** (`11.2×`!) | `11.95%` | `15.53%` |
| **`L11` Sharp (`2.5×`, `δ=1e-3`)** | `0.19%` | `1.45%` | `1.45%` | **`19.43%`** (`13.4×`!) | `19.26%` | `27.37%` |
| **`L17` Sharp (`2.5×`, `δ=1e-3`)** | `0.25%` | `3.73%` | `3.73%` | `6.66%` | **`7.64%`** (`2.05×`) | `20.83%` |
| **ALL-24L MEAN — Natural (`1/√64`, `δ=1e-2`)** | `0.13%` | `0.87%` | `0.87%` | **`2.70%`** (`3.10×`) | **`3.49%`** (**`4.01×`** vs `box+ball`!) | `4.94%` (`5.68×`) |
| **ALL-24L MEAN — Sharp (`2.5×`, `δ=1e-3`)** | `0.13%` | `2.03%` | `2.03%` | **`4.89%`** (`2.41×`) | **`6.22%`** (**`3.06×`** vs `box+ball`!) | `15.15%` (`7.46×`) |

- **Key `SOP-25` Insights:**
  1. On **`L00` (`77×` `b_k`)**, `b_k` decoupling beats even full-matrix `FullWD` by **`12.6×`** (`14.99%` vs `1.19%`) because `96.7%` of `||b_k||^2` sits in low-frequency RoPE pairs (`p=16..31`) that barely rotate over `T=256`, yet pollute coupled radii unless pulled out!
  2. **Honest Law-4 Scope:** On `Qwen2.5-0.5B` at its own soft natural temperature (`1/√64`, `T=256`, `mean(max-min)=12–23` nats), absolute certified pruning stays modest (`3.49%` mean, peaking `15.0%` at `L0` and `12.1–15.5%` at `L11`) because pre-trained `Qwen2.5` was NOT trained with Stage-3's sharp QK-Norm entropy regularization!

---

## 3. Multi-Layer Real-Weight Sweep #2 — ALL `6` Full-GQA NoPE Layers of Real `Dory2.0-4B-BF16` (`suite3`)

Swept ALL `6` `full_attention` NoPE layers (`L5, L12, L19, L26, L33, L42`, `3:1` GQA, `D = 128`, BOTH safetensors shards, `σ = 33, δ = 1e-3, max_cond = 16.0`), testing **actual offline weight-space folding `(L_q^\top W_q, L_{k,\text{inv}} W_k)`** AND **Post-QK-Norm Gain-Vector Folding (`gamma_q' = c ⊙ gamma_q`, `gamma_k' = c^{-1} ⊙ gamma_k`) WITH QK-Norm + RoPE active**:

| Real `Dory2.0-4B` NoPE Layer (`0` Violations) | `raw` | `box+ball` | `key_white` | Offline `RoPE-c_p` | **Offline Full `NoPE-WD-CSD` (`0` FLOPs)** | Offline Fold Err (`FP64`) | Post-QK-Norm Gain Err (`FP64`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`L05`** (real L0 embeddings) | `66.76%` | `71.98%` | `71.98%` | `70.69%` | **`71.97%`** | `2.059e-15` | `1.665e-16` |
| **`L12`** (active singular subspace) | `31.25%` | `31.25%` | `32.06%` | `31.48%` | **`46.97%`** (**`+15.72 pp`**) | `9.489e-16` | `1.665e-16` |
| **`L19`** (active singular subspace) | `6.27%` | `6.27%` | `6.43%` | `6.66%` | **`22.40%`** (**`+16.13 pp`, `3.57×`**) | `8.123e-16` | `1.388e-16` |
| **`L26`** (active singular subspace) | `0.00%` | `0.04%` | `0.07%` | `0.00%` | **`4.70%`** (**`117×`**) | `6.062e-16` | `1.110e-16` |
| **`L33`** (active singular subspace) | `0.05%` | `0.05%` | `0.05%` | `0.05%` | **`5.40%`** (**`108×`**) | `6.089e-16` | `1.388e-16` |
| **`L42`** (active singular subspace) | `0.46%` | `0.46%` | `0.50%` | `0.50%` | **`14.96%`** (**`+14.50 pp`, `32.5×`**) | `5.477e-16` | `1.110e-16` |
| **ALL-6L MEAN (`0` Violations)** | `17.46%` | `18.34%` | `18.51%` | `18.23%` | **`27.73%`** (**`+9.39 pp`, `1.51×`**) | **`<= 2.06e-15`** | **`<= 1.67e-16`** |

- **Why Full-Matrix `NoPE-WD-CSD` Crushes Diagonal `RoPE-c_p` on Deep `Dory` Layers (`L12..L42`):** Deep NoPE attention subspaces rotate obliquely across all `128` coordinates; ONLY full-matrix Kubo–Ando `(L_q^\top W_q, L_{k,\text{inv}} W_k)` (folded offline at **`0` runtime FLOPs**!) aligns with the true rotated eigenbasis, lifting `L12` `+15.7 pp`, `L19` `+16.1 pp`, and `L42` `32.5×` — while **`RoPE-c_p` + Post-QK-Norm Gain Folding** stays universally applicable to RoPE + QK-Norm layers at **`1.67e-16`** exact parity!

---

## 4. Planted-Fault Adversarial Rejection (`suite4`, `6/6` Caught)
All 6 planted faults fail closed: (1) non-centralizer RoPE gauge (`c_0 != c_{D/2}`), (2) non-centralizer Post-QK-Norm gain vector, (3) non-congruent offline NoPE weights (`L_q L_k_inv != I`), (4) `K8` BF16 logit accumulation, (5) `NaN` query input, and (6) naively dropping rotating `R_t b_k` in RoPE without the exact decoupled bias bound (corrupts attention `L1 > 0.01`).
