# Dory 2.0 4B `k=1..8` Lyapunov Diagnostic & `SU(2)+BoundedLLG+Ewald` Convergence Report (`LPI-340`, `$0.00` Cloud)

**Date:** 2026-12-25 | **Hardware:** Local `8 GiB` NVIDIA GeForce RTX 3080 Laptop GPU (`systemd-run MemoryMax=10G` + `host_resource_guard.py`, `0 B` teardown, `2 MiB` idle `nvidia-smi`) | **License:** Clean-Room Apache-2.0 (`0` bare `assert`s, `PYCACHE=0`, `WEIGHTS=0`, `3x -I` R4 verified)

---

## Executive Verdict

1. **Real Dory 2.0 4B (`$HOME/hf-releases/dory2-4b-crystalspec-stage1/`) is a Progress-Conditioned Finite-Horizon Trajectory, NOT a Fixed-Point Attractor (`CS-06` Discovery):**
   - Within its training horizon (`k=1..4`), `native_rescaled` WT2 PPL improves monotonically (`11.63 -> 11.02 -> 10.81 -> 10.68`; Math `2.37 -> 2.30 -> 2.29 -> 2.27`), matching Stage-1A (`parity max_abs_diff = 0.00e+00`).
   - Mechanistically, loops `k=1..3` (`progress = 0.25, 0.50, 0.75`) operate inside an expanded internal workspace (`L2 = 398–446`; decoding early yields WT2 PPL `5,664–19,884`), and loop `k=4` (`progress = 1.00`) executes a massive **`68.7°` exit rotation** (`step_chord = 1.1223`, `cos = 0.3630`, `L2: 397.7 -> 118.6`) onto the output decoding manifold!
   - That single `k=3 -> k=4` exit rotation amplifies tangent kicks by `4.34x–4.77x` (`lambda_step = +1.467 / +1.563`), driving in-distribution `native_rescaled (k=4, k0=2->4)` Lyapunov exponent to **`lambda_L = +0.9011` (`eps=1e-2`) / `+0.9625` (`eps=5e-2`)** (`kick recovery = -506% / -589%`, `19.15%` top-1 flips).
   - Beyond `k=4` (`k=5..8`), **EVERY** conditioning schedule degrades: `native_rescaled` degrades WT2 `+30.0%` (`10.68 -> 13.89`, `lambda_L(4->8) = +0.3419`), `clamped_k4` (`loop_idx = min(t, 3)`) drifts off the decoding manifold `4.75x` (`10.68 -> 50.73`, `L2: 118.6 -> 459.8`) despite mild tangent contraction (`lambda_L(4->8) = -0.0533`, turning `+0.0086` at `k=7->8`), `wrapped_k4` explodes at `k=5..7` (`4,586–7,226`) and lands at `43.51` (`k=8`, `lambda_L = +0.1703`), `extrapolated_progress` degrades `2.89x` (`30.90`), and `extrapolated_both` collapses catastrophically (`269,681` WT2 PPL).
2. **Stage-1B (`stage1b_train.py`) `L_fixpt` Verdict — CRITICAL TRAP AVOIDED:**
   - **DO NOT** naively add `||h_hat^(4) - h_hat^(3)||_2^2` to the `$1.80` H200 SFT run: it directly fights pretrained Dory 2.0 4B's `68.7°` `k=3 -> k=4` workspace-to-readout exit rotation!
   - **SAFE DROP-IN (0% extra FLOPs):** Use **spherical readout-manifold alignment** between `k=1` and `k=4` (which `stage1b_train.py` ALREADY computes for `k=1->4` self-distillation, both at `progress = 1.0`):
     `L_fixpt_align = 0.02 * ||h_hat^(k=1) - sg(h_hat^(k=4))||_2^2`.
   - **OPTIONAL `k=5..8` EXTRAPOLATION UPGRADE (`+6%` wall cost):** On `25%` of steps, unroll 1 extra clamped `loop=3` step (`k=5`) from `state^(4)` with `L_fixpt_k5 = 0.05 * (||h_hat^(5,clamped) - sg(h_hat^(4))||_2^2 + KL(z^(5) || sg(z^(4))))` to anchor `state^(4)` as a true fixed point of $F_3$ (`F_3(state^(4)) = state^(4)`) without disturbing `k=1..4`.
3. **Controlled 3-Seed Toy Ablations (`SU(2)+BoundedLLG+SympLLG` + `L_fixpt` + `Causal O(1) Ewald`):**
   - **Task B (Long-Range Discriminator, `L=128 -> 512` `4x` OOD, matched `68.1K` params within `0.12%`):** Both `Sliding-Window Looped-TF (W=32)` (`drift = -0.0229`, `recall@4x = 6.34%`) AND `Pure Local Decay SU(2)+Glial` (`drift = +0.0011`, `recall@4x = 6.03%`) expose the **local-receptive-field illusion** (near-zero `4x` local drift, dead `1/16 = 6.25%` chance on distant recall!). Adding our **Causal `O(1)` Reciprocal Fourier/Phasor Delta-Ewald Accumulator** (`ZERO` LayerNorm/RMSNorm/RoPE, `S_act = 1.732` vs TF `15.81`) lifts distant recall to **`100.00 ± 0.00%` at `1x` AND `100.00 ± 0.00%` at `4x` (`d ~ 475`, 3/3 seeds!)** while preserving `+0.0078` local drift and collapsing to `4.17%` on the shuffled-prefix decoy!
   - **Task A (Depth Extrapolation Mod-5 Eval, ID `1–6` -> OOD `7–10`, `K=6->10`, `97.2K` vs `93.9K` params):** `SU(2)-BoundedLLG + SympLLG` achieves **EXACT `0.000 ± 0.000 pp` strict `[-1, 1)` Q1.15 quantization drop** (weights + all loop activations!) and exact geometric ceiling `S_act = 1.732 = sqrt(3)` (`3.98x` below `Looped-TF`'s `6.90`), whereas `Looped-TF` collapses `-60.13 pp` ID under strict Q1.15 (`-21.28 pp` ID / `-16.35 pp` OOD even with power-of-2 block shift!). Honestly, in our `600`-step causal sequential formulation, `Looped-TF + L_fixpt` led raw OOD `7-10` (`44.32%` vs `Looped-TF` `42.18%`, `+2.14 pp`; `Depth-10` `27.23%` vs `26.17%`), while `SU(2)-BoundedLLG` showed lower ID (`69.98%`) with flatter ID-to-Depth-10 retention (`26.94%`, ratio `0.385` vs `0.284`) and an explicit **CFL stability boundary** (`dt=0.5, H_max=2.5` gives contracting `lambda_L = -0.048`, whereas `dt=0.7, H_max=3.0` flips expanding to `+0.158`).

---

## 1. Real Dory 2.0 4B `k = 1..8` Diagnostic (`dory2_lyapunov_k1_to_k8.py`)

**Anchor & Controls:** Checkpoint `$HOME/hf-releases/dory2-4b-crystalspec-stage1/` (`2.8405 GiB`), held-out Stage-1A corpora (`6×256` WT2 `1,530` toks, `4×256` Math `1,020` toks). Exact parity vs `Dory2Model.forward(k=4)`: `max_abs_diff = 0.00e+00`. Zero-kick control (`eps=0`): `0.0` exact across all 7 specs. `LPI-320` $O(d)$ rotation/mirror/2.3x-gain sphere invariance: `<= 1e-8`. Peak VRAM: `3,165.07 MiB`, teardown `0 B`, post-exit `nvidia-smi = 2 MiB`. Wall: `262.96 s`, NVML avg `73.70 W`, `5.38351 Wh` (*energy readings vary with thermal state, ambient temperature, fan curve, and dynamic power limits*).

### 1.1 Held-Out PPL Across `k = 1..8` and All Conditioning Schedules

| Schedule (`k > 4` handling) | Domain | `k=1` | `k=2` | `k=3` | `k=4` | `k=5` | `k=6` | `k=7` | `k=8` | `k8/k4` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`native_rescaled`** (`p=(t+1)/k, b=min(k,4)/4`) | WT2 | 11.63 | 11.02 | 10.81 | **10.68** | 12.63 | 12.82 | 14.54 | **13.89** | **1.300x** |
| **`native_rescaled`** (upstream default) | Math | 2.37 | 2.30 | 2.29 | **2.27** | 2.43 | 2.43 | 2.53 | **2.51** | **1.105x** |
| **`clamped_k4`** (`conds_k4[min(t, 3)]`) | WT2 | 19,884 | 14,773 | 5,664 | **10.68** | 13.72 | 23.02 | 36.10 | **50.73** | **4.749x** |
| **`clamped_k4`** (autonomous `F_3` iter) | Math | 682.8 | 479.4 | 219.5 | **2.27** | 2.51 | 2.98 | 3.54 | **4.11** | **1.810x** |
| **`wrapped_k4`** (`conds_k4[t % 4]`) | WT2 | 19,884 | 14,773 | 5,664 | **10.68** | 7,226 | 6,703 | 4,586 | **43.51** | **4.073x** |
| **`extrapolated_progress`** (`p=(t+1)/4, b=1`) | WT2 | 19,884 | 14,773 | 5,664 | **10.68** | 13.48 | 19.16 | 25.35 | **30.90** | **2.893x** |
| **`extrapolated_both`** (`p=(t+1)/4, b=k/4`) | WT2 | — | — | — | **10.68** | 21,323 | 55,995 | 173,712 | **269,681** | **25,246x** |

*Shuffled-token WT2 decoy control (`clamped_k4`):* `k=4` PPL = `1,495.89`, `k=8` PPL = `2,671.31` (collapses as required).

### 1.2 Loop State Geometry, Step Contraction & Outlier Ratio $S_{\mathrm{act}}$ (`clamped_k4` / `k=4` prefix)

| Loop `k` | `L2` Norm | `RMS` | `step_chord` $\|\hat{h}^{(k)}-\hat{h}^{(k-1)}\|_2$ | $\cos(h^{(k)}, h^{(k-1)})$ | `S_act` (tok mean) | `S_act` (global max) | Phase |
|---:|---:|---:|---:|---:|---:|---:|---|
| `k=0` | 17.02 | 0.307 | — | — | 22.77 | 724.37 | Input block output |
| `k=1` | 445.56 | 8.039 | **1.3064** | **0.1465** | 47.94 | 221.72 | `81.6°` entry jump into workspace |
| `k=2` | 437.23 | 7.889 | 0.1190 | 0.9891 | 48.62 | 240.65 | Workspace refinement |
| `k=3` | 397.73 | 7.176 | 0.2888 | 0.9477 | 53.89 | 275.61 | Workspace refinement (PPL `5,664`) |
| **`k=4`** | **118.55** | **2.139** | **1.1223** | **0.3630** | **24.05** | **717.84** | **`68.7°` exit rotation -> readout manifold!** |
| `k=5` | 214.67 | 3.873 | 0.5355 | 0.8542 | 18.85 | 555.99 | Off-manifold drift (`F_3(h^(4)) != h^(4)`) |
| `k=6` | 307.69 | 5.551 | 0.1421 | 0.9894 | 18.45 | 428.34 | Walking back toward `L2 ~ 450` |
| `k=7` | 388.38 | 7.007 | 0.0954 | 0.9953 | 18.15 | 352.40 | Walking back toward `L2 ~ 450` |
| `k=8` | 459.83 | 8.296 | 0.0758 | 0.9971 | 18.00 | 303.19 | Re-entered `L2 ~ 460` (WT2 PPL `50.73`) |

### 1.3 Empirical Loop Lyapunov Exponents $\lambda_L$ & Geodesic Kick Recovery (3 Seeds, `eps = 1e-2, 5e-2`)

| Schedule & Kick Window | $\lambda_L$ (`eps=1e-2`) | Recovery (`1e-2`) | $\lambda_L$ (`eps=5e-2`) | Recovery (`5e-2`) | $\lambda_L(6\to 8)$ (`1e-2`) | End Top-1 Flip (`5e-2`) |
|---|---:|---:|---:|---:|---:|---:|
| **`native_rescaled` `k=4` (`k0=2->4`)** | **`+0.9011`** | **`-506.4%`** | **`+0.9625`** | **`-589.2%`** | — | **19.15%** |
| **`native_rescaled` `k=8` (`k0=2->8`)** | **`+0.2526`** | **`-355.3%`** | **`+0.2612`** | **`-380.7%`** | `+0.491` | **13.20%** |
| **`native_rescaled` `k=8` (`k0=4->8`)** | **`+0.3419`** | **`-292.6%`** | **`+0.3503`** | **`-306.8%`** | `+0.558` | **10.91%** |
| **`clamped_k4` `k=8` (`k0=2->8`)** | **`+0.2218`** | **`-278.4%`** | **`+0.2526`** | **`-356.4%`** | `-0.0339` | **17.65%** |
| **`clamped_k4` `k=8` (`k0=4->8`)** | **`-0.0533`** | **`+19.2%`** | **`-0.1723`** | **`+49.8%`** | `-0.0043` (`k7->8`: `+0.0086`) | **3.86%** |
| **`wrapped_k4` `k=8` (`k0=4->8`)** | **`+0.1703`** | **`-97.6%`** | **`+0.0596`** | **`-26.9%`** | — | **7.25%** |
| **`extrapolated_progress` `k=8` (`k0=4->8`)** | **`-0.0763`** | **`+26.3%`** | **`-0.1779`** | **`+50.9%`** | `+0.0208` | **3.86%** |

**Why-Peel Summary (`SOP-25`):** Dory 2.0 4B's loop instability has TWO distinct mechanisms: (1) during `k=3 -> k=4`, the `progress=1.0` exit rotation amplifies perturbations `4.34x` (`lambda_step = +1.467`); (2) beyond `k=4`, `clamped_k4` IS weakly tangent-contractive (`-0.0533`), yet fails as an extrapolator because `F_3(h^(4)) != h^(4)` (its fixed point sits back near `L2 ~ 460`, NOT on the `L2 ~ 119` decoding manifold!).

---

## 2. Controlled 3-Seed Toy Ablations (`su2_llg_ewald_ablation.py`)

**Controls & Telemetry:** `LPI-320` $SO(3)$ rotation equivariance `3.1e-7`, Gilbert parity equivariance `0.0`, exact Cayley $S^2$ norm preservation `3.0e-7`, Task B Ewald causality `0.0`. Peak VRAM `1,646.9 MiB` (Task A+B) / `871.1 MiB` (converged Task A), `0 B` teardown, `2 MiB` post-exit `nvidia-smi`. NVML avg `39.21 W`, `1.58426 Wh` (Task A run).

### 2.1 Task A: Depth Extrapolation (Sequential Mod-5 Eval, Train `1–6` -> OOD `7–10`, `K=6->10`, 3 Seeds)

*Circuit-depth sanity check (`d6@k1`):* ALL arms score `18.98–20.08%` (`1/5 = 20%` chance) at `K=1`, proving zero 1-pass shortcut; shuffled-label decoy scores `19.22–20.42%` chance.

| Arm (`~95K` matched params) | Params | Val ID (`1–6`) | OOD `7–10` (`K=10`) | Depth-10 | `Lyap (6->8)` | Rec `6->8` | `S_act` (OOD) | Q1.15 Drop (ID / OOD) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Looped-TF` (RoPE+RMSNorm)** | 97,152 | **92.22 ± 6.83%** | 42.18 ± 10.32% | 26.17 ± 0.88% | -0.211 ± 0.012 | +34.5% | 6.90 ± 1.07 | — |
| **`Looped-TF + L_fixpt`** (`w=0.15, rho=0.75`) | 97,152 | 90.07 ± 7.97% | **44.32 ± 13.10%** | **27.23 ± 5.08%** | -0.171 ± 0.007 | +29.0% | 6.42 ± 1.63 | — |
| **`Looped-TF [Q1.15 pow2]`** (block-shifted) | 97,152 | 70.93 ± 8.06% | 25.84 ± 2.50% | 23.39 ± 0.91% | — | — | 6.33 | **-21.28 / -16.35 pp** |
| **`Looped-TF [Q1.15 strict]`** (`[-1,1)`) | 97,152 | 32.08 ± 2.99% | 20.56 ± 0.11% | 20.90 ± 0.98% | — | — | 1.02 | **-60.13 / -21.63 pp** |
| **`SU(2)-BoundedLLG + SympLLG`** (0 Norm/RoPE) | 93,860 | 69.98 ± 1.96% | 31.13 ± 5.25% | 26.94 ± 3.39% | -0.048 ± 0.025 | +9.1% | **1.732 ± 0.000** | — |
| **`SU(2)-BoundedLLG + SympLLG [Q1.15 strict]`** | 93,860 | **69.98 ± 1.96%** | **31.13 ± 5.25%** | **26.94 ± 3.39%** | — | — | **1.732 ± 0.000** | **`0.000 / 0.000 pp`!** |

*Honest `CS-06` CFL Finding on `SU(2)-BoundedLLG`:* In our intermediate `dt=0.7, H_max=3.0` sweep, `SU(2)-BoundedLLG` kept exact `S_act = 1.732` yet flipped from contracting to expanding (`lambda_L(6->8) = +0.158 ± 0.013`). Compact $(S^2)^M$ geometry guarantees outlier-free bounded activations (`|x| <= 1, S_act <= sqrt(3)`) unconditionally, **not** automatic $\lambda_L < 0$: contraction requires obeying the discrete Lipschitz/CFL bound $\alpha \Delta\tau > c_{\mathrm{lip}} H_{\max} \Delta\tau$.

### 2.2 Task B: Long-Range Discriminator (`L=128` Train -> `L=512` `4x` OOD, Matched `68.1K` Params, 3 Seeds)

| Arm (`< 0.13%` param spread) | Params | Local CE `1x` | Local CE `4x` | `4x` Drift | Recall `1x` (`d~90`) | Recall `4x` (`d~475`) | Shuffled Decoy (`4x`) | `S_act` (`4x`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Sliding-Window Looped-TF (W=32)`** | 68,080 | 0.9541 | 0.9312 | **-0.0229** | 6.42 ± 1.17% | **6.34 ± 0.74%** | 5.12% | 15.81 ± 2.31 |
| **`Pure Local Decay SU(2)+Glial`** | 68,164 | 0.6469 | 0.6480 | **+0.0011** | 6.25 ± 1.11% | **6.03 ± 0.15%** | 5.99% | **1.732 ± 0.000** |
| **`SU(2)+Glial + Causal O(1) Ewald`** | 68,125 | **0.6117** | **0.6195** | **+0.0078** | **100.00 ± 0.00%** | **100.00 ± 0.00%** | **4.17%** | **1.732 ± 0.000** |

---

## 3. `SOP-25 × SOP-27` Why-Peel, Adversarial Audit of `silc.png` & Cross-Pillar Mapping

### 3.1 Honest Steelman + Adversarial Check of Peer `silc.png` (`LPI-340`)
- **What is 100% REAL & REPRODUCED:**
  1. **Outlier-free compact-sphere geometry (`S_act` & `Q1.15` immunity):** Exact Cayley-LLG on $(S^2)^M$ algebraically eliminates LayerNorm/RMSNorm AND caps activation outlier ratio at $S_{\mathrm{act}} \le \sqrt{3} = 1.732$ (`3.98x` below Task A TF, `9.13x` below Task B TF, `130x–418x` below real Dory 2.0 4B's global `222–724`!), producing **`0.000 pp` strict `[-1, 1)` Q1.15 quantization loss** vs `-60.13 pp` collapse on RMSNorm TF.
  2. **Causal `O(1)` Ewald solves the local-receptive-field wall:** Adding an undamped reciprocal Fourier/phasor delta-rule channel (`M_t = M_{t-1} + beta_t (v_t - M_{t-1} phi(k_t)) phi(k_t)^T`, `||phi||_2 = 1`) bridges `4x` (`L=512`) associative recall from `6.0%` -> **`100.0%` (3/3 seeds)** in strict $O(1)$ state while retaining `S_act = 1.732` and zero Norm/RoPE!
  3. **Flatter depth-decay retention under zero-RoPE spin dynamics:** Even with lower ID accuracy on our short-step sequential Task A, `SU(2)` preserved `38.5%` of ID accuracy at Depth-10 vs `28.4%` for RoPE `Looped-TF`.
- **Adversarial Checks & Obstructions (`CS-06` — MUST NOT BE GLOSSED OVER):**
  1. **The `4x` WT2 Drift Illusion:** `silc.png`'s headline `M3 SU(2)+Glial` `+0.0008` `4x(1024)` drift vs `M1-Muon` `1.833 -> 4.405` is **structurally confounded by local receptive field**! Task B proves that *both* `Sliding-Window TF (W=32)` (`drift = -0.0229`) and `Pure Local Decay SU(2)+Glial` (`drift = +0.0011`) achieve near-zero `4x` local drift while scoring **dead chance (`6.0%–6.3%`)** on distant recall — AND `silc.png` itself pays a **`+0.275 bpb` in-dist penalty** (`2.108` vs `1.833`) at `1x(256)`! Pure Glial `O(T)` MUST be paired with Causal `O(1)` Ewald (or sparse NoPE) to earn genuine long-context credit.
  2. **Compact manifold $\ne$ automatic contraction:** `S^2` guarantees $\|m\|_2 = 1$, NOT $\lambda_L < 0$ (our `dt=0.7, H_max=3.0` run flipped $\lambda_L$ to `+0.158`). Contraction requires explicit damping-to-coupling CFL discipline ($\alpha > L_H$).
  3. **In-dist expressivity gap on short budgets:** Zero-Norm bounded-tanh `SU(2)` converged slower on ID (`70.0%` vs `92.2%` in `600` steps) than unconstrained RMSNorm+ReLU² TF; matching ID capacity requires either longer training, symplectic precession tuning, or hybrid spin-norm heads.

### 3.2 Exact Bare-Operator Mapping Across Our 3 Pillars

| Pillar | Bare Operator Transfer | Exact Math & Concrete Action |
|---|---|---|
| **(a) Dory 2.0 4B Stage-1B (`stage1b_train.py`)** | **Readout-Manifold Spherical Alignment + Optional `k=5` Fixed-Point Anchor** | **Never** penalize `||h_hat^(4)-h_hat^(3)||^2` (fights `68.7°` exit rotation!). Add **0-FLOP** `0.02 * ||h_hat^(k=1) - sg(h_hat^(k=4))||_2^2` into `objective()` (`stage1b_train.py:127`) alongside `0.50*sft + 0.35*speed + 0.15*aux`; if `k=5..8` test-time depth extrapolation is desired, add `25%`-step `k=5` clamped anchor `0.05 * (||h_hat^(5)-sg(h_hat^(4))||^2 + KL(z^(5)||sg(z^(4))))`. |
| **(b) `HoloSphere` / `Weft` / `SiliQuant`** | **Zero-Norm Compact $(S^2)^M$ Cayley-LLG** | Cayley map `m' = ((1-\|w\|^2)m + 2(w×m) + 2(w·m)w)/(1+\|w\|^2)` enforces `\|m'\|_2 \equiv 1` algebraically (`S_act <= sqrt(3) = 1.732` vs Dory 4B `S_act_global = 724.4` and `L10.down_proj` `2,838.7x` outlier!), yielding `0.000 pp` strict `Q1.15` drop and eliminating per-channel outlier pinning (`uniq_top6` W8) in future native `W4A4`/`Q1.15` pretrains. |
| **(c) Causal `O(1)` Ewald $\leftrightarrow$ Dory `GDP + NoPE` Duality** | **Real-Space Decay + Reciprocal Undamped Delta State** | Ewald split $K = K_{\mathrm{real}}(\text{Glial } e^{-\lambda \Delta t}) + K_{\mathrm{recip}}(\text{undamped Fourier/delta } M_t)$ is algebraically dual to Dory's damped `GDP` (`g_t < 1`) + global `NoPE` attention! Because `\|\phi(k_t)\|_2 = 1` and $\beta_t \in (0,1)$, the reciprocal operator $(I - \beta_t \phi \phi^\top)$ is strictly contractive ($\|\cdot\|_2 \le 1$) and replaces $O(T)$ `NoPE` KV cache with $O(1)$ associative memory (`100.0%` `4x` recall at `d~475`!). |

### 3.3 `SOP-22` Forward Unlocks (`U-1..U-5`)
- **`U-1` (Compositional):** Combine `stage1b_train.py`'s `k=1->4` self-distillation with zero-FLOP `L_fixpt_align` (`0.02`) + optional `k=5` clamped fixed-point anchor (`0.05`) -> unlocks BOTH lossless `75–85+ tok/s` (`k=1->4`) AND monotonic `k=4 -> 8` test-time compute scaling!
- **`U-2` (Param-Free):** Zero-parameter `Cayley-SU(2)` sphere projection on `HoloSphere` / `Weft` residual streams cuts `S_act` to `<= sqrt(3)` with zero normalization weights.
- **`U-3` ($N^*$ Crossover):** In Task B, `O(1)` Ewald state (`24×32` = `3 KB/sample`) crosses over below `NoPE` KV cache at sequence length $N^* \approx 48$ tokens while matching `100%` `4x` recall!
- **`U-4` (Dual `LOCK x KEY`):** Dory's `68.7°` `k=3->4` exit-rotation obstruction (`LOCK`) pairs directly with `k=5` clamped fixed-point anchoring (`KEY`), avoiding the Stage-1B collapse trap.
- **`U-5` (Depth-2):** Extending Dory's 3 recurrent `NoPE` layers (`19, 26, 33`) with an undamped (`g_t = 1`) Fourier-phasor Ewald delta channel tests whether `100%` NIAH (`8K`) can be preserved in `O(1)` state with `0` KV cache!

---

## 4. Reproducibility & File Index
- `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_lyap_su2_probe/dory2_lyapunov_k1_to_k8.py`
- `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_lyap_su2_probe/su2_llg_ewald_ablation.py`
- `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_lyap_su2_probe/DORY2_LYAP_SU2_RESULTS.json`
- `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_lyap_su2_probe/FINDINGS.md`
- `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_lyap_su2_probe/SHA256SUMS`
