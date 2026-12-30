# CLOUD-U15 — Door 26B: Lifted Kalman-Calibrated CSp(1)_{<=1} + Adjoint SO(3)/SO(4) Single-Pass Fused Triton Kernel

**Mandate:** You are running on `gpt-6.3-astra` at `ultra` effort on Codex Cloud. We JUST ran our live RTX 3080 Laptop GPU benchmark of Door 26 (`CSp(1)_{<=1}` single-pass SRAM-fused Triton chunked parallel scan) AND just received the `CLOUD-U7` synthetic architecture report. Your job is to **fuse both breakthroughs into Door 26B**, mathematically and practically **curing BOTH kill gates (`KG-3` & `KG-4`)** while preserving the **massive `3.79x` throughput and `3.77x` energy efficiency** on an 8 GB RTX 3080!

## Exact Verified Live RTX 3080 Measurements (Door 26, `2026-12-29`)
- **KG-1 PASS:** Triton vs PyTorch forward/backward exact parity (`< 1e-5` CPU / `< 1e-4` CUDA), zero causal leakage.
- **KG-2 PASS (MASSIVE WIN):** At `L=2048` on RTX 3080 Laptop GPU:
  - `CSp1_LogDet_Pure`: **`1,916,737 tok/s`** (`3.79x` RoPE Transformer `505,373 tok/s`) and **`24,010 tok/J`** (`3.77x` RoPE `6,364 tok/J`), `282 MiB` peak VRAM!
  - `CSp1_LogDet_Hybrid`: **`1,182,149 tok/s`** (`2.34x` RoPE) and **`14,816 tok/J`** (`2.33x` RoPE).
  - `L=1024`: `CSp1_LogDet_Pure` **`1,256,519 tok/s`** (`1.64x` RoPE), **`15,951 tok/J`** (`1.56x` RoPE).
- **KG-5 PASS:** `exit_allocated_bytes = 0`, valid NVML (`49.69 W` avg, `1.737 Wh`).
- **KG-3 KILL (EXACT DIAGNOSTIC):** On real WikiText-2 (3 seeds `2303, 2311, 2333`, trained at `L=128`, evaluated at `L=128, 512, 1024`):
  - `CSp1_LogDet_Pure` **crushed `Control_UnitarySU2`** by `-0.33` to `-0.37 bpb` at every seed/length (`3.077 vs 3.443` at `L=128`; `3.204 vs 3.550` at `L=1024`).
  - `CSp1_LogDet_Pure` **crushed `Control_RoPE_Transformer`** by `-0.21` to `-1.02 bpb` at every seed/length (`3.204 vs 4.219` at `L=1024`).
  - `CSp1_LogDet_Pure` **BEAT `Control_DiagLinearSSM` at `L=128` across ALL 3 seeds** (`3.077 vs 3.134`, `3.079 vs 3.140`, `3.099 vs 3.117`), matched at `L=512` (`+0.008..+0.049`), and ONLY missed `<= Diag + 0.05` at `L=1024` (`+0.076, +0.078, +0.113 bpb`) because `CSp1` drifted `+0.127 bpb` from `L=128 -> L=1024` while `DiagLinearSSM` stayed flat (`3.134 -> 3.128`)!
- **KG-4 KILL (EXACT DIAGNOSTIC):** On `S_4` and `2T` word composition (`L=256, 1024`), the known-rotation oracle achieved **`576/576 (100.0%)`**, proving the kernel has full expressivity, yet ALL 5 trained arms (`Pure, Hybrid, UnitarySU2, DiagLinearSSM, RoPE`) stayed at random `1/24 = 4.17%` (`loss 3.25 -> 3.18 = ln 24`) after 256 steps!

## CLOUD-U7 Breakthrough Equation (Just Derived)
In `CLOUD-U7`, a calibrated conformal quaternion observer admits a SINGLE associative parallel scan jointly propagating state $m_t \in \mathbb{H}$ and scalar posterior variance $p_t > 0$:
$$v_t = \rho_t^2 p_{t-1} + q_t,\qquad \beta_t = \frac{v_t}{v_t + r_t},\qquad p_t = (1-\beta_t)v_t,\qquad m_t = \rho_t(1-\beta_t)\,u_t \otimes m_{t-1} + \beta_t z_t.$$

## Your 5 Mandatory Deliverables
1. **Exact Root-Cause Mathematics of BOTH Kills (`KG-3` Length-Extrapolation Drift & `KG-4` Non-Abelian Cold-Start / Double-Cover Trap):**
   - Prove WHY bare `CSp1` drifted `+0.127 bpb` from `L_train=128` to `L_eval=1024` while `DiagLinearSSM` stayed flat (analyze steady-state gain $\sum \alpha^k$, variance explosion/collapse under unnormalized input injection $b_t$, single-scale vs multi-scale forgetting spectrum, and why CLOUD-U7's precision-calibrated gain $\beta_t = v_t/(v_t+r_t)$ with convex contraction $\rho_t(1-\beta_t)$ strictly bounds steady-state variance across arbitrary `L_eval / L_train -> infinity`!).
   - Analyze `KG-4`: separate (a) the representation obstruction ($S_4 \hookrightarrow \mathrm{SO}(3) = \mathrm{SU}(2)/\{\pm 1\}$ via adjoint $U_t x U_t^{-1}$ or $\mathrm{SO}(4) = (\mathrm{SU}(2)\times\mathrm{SU}(2))/\{\pm 1\}$ left-right sandwich vs left-only $\mathrm{SU}(2)$ double-cover sign ambiguity $\{\pm 1\}$ on $2O \to S_4$) from (b) the optimization trap (flat `L=256` end-of-word supervision vs prefix-wise / multi-length curriculum `L_train=4..16 -> L_eval=1024`, exact gradient-vanishing calculation for 256-step cold start).
2. **Exact Associative Monoid Law for the Lifted Kalman-Calibrated $\mathrm{CSp}(1)_{\le 1}$ + $\mathrm{SO}(3)/\mathrm{SO}(4)$ Sandwich Scan:**
   - Prove the exact associative composition operator for BOTH:
     - **Track A (LM / Length-Extrapolation Cure):** Precision-calibrated $\mathrm{CSp}(1)_{\le 1}$ observer scan with multi-timescale head log-decay priors (`log-uniform` across horizons) + exact variance-preserving injection (`(1 - \alpha_t)` or Kalman $\beta_t$). Can the Riccati variance recurrence $p_t = \frac{(\rho_t^2 p_{t-1} + q_t) r_t}{\rho_t^2 p_{t-1} + q_t + r_t}$ be written as an EXACT $2\times 2$ projective / Möbius associative matrix scan in `FP32` (with zero division overflow and $O(\log L)$ depth in single-pass SRAM Triton)? **PROVE IT EXPLICITLY** and bound numerical conditioning!
     - **Track B (Exact Non-Abelian `S_4` / `A_5` / `S_5` Group Composition Cure):** Compare (i) two-sided $\mathrm{SO}(4)$ quaternion sandwich $(L_t, R_t) \cdot h = L_t \otimes h \otimes \overline{R_t}$ (exact associative monoid $(L_2 L_1, R_2 R_1)$ with ONLY `2x` quaternion ops = 64 FLOPs!) vs (ii) pure-imaginary $\mathrm{SO}(3)$ adjoint $U_t \otimes h \otimes \overline{U_t}$ (`S_4` faithful, `A_5` faithful via binary icosahedral $2I \to A_5$!). Prove exact faithfulness on `S_4` AND `A_5` (unsolvable! `NC^1`-complete!) with ZERO $\{\pm 1\}$ sign ambiguity!
3. **Complete Self-Contained Python Reference + Exact Triton Kernel Code + Zero-Float Rational Verifier:**
   - Emit complete, copy-paste-ready Python + Triton (`@triton.jit`) forward & backward kernels for the **Möbius-Riccati Lifted $\mathrm{CSp}(1)_{\le 1}$ + Adjoint $\mathrm{SO}(3)/\mathrm{SO}(4)$ Sandwich Scan** (fits in 1 SRAM tile per chunk, `chunk=64`, zero HBM round-trips!).
   - Execute an exact Python R4 3/3 verification suite (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) in the cloud sandbox verifying:
     - Exact rational Möbius-Riccati associativity (`fractions.Fraction`, `0` error!) and `CSp(1)` / `SO(3)` / `SO(4)` monoid associativity!
     - Exact `L=128 -> L=2048` (`16x`!) synthetic length-extrapolation stability test comparing bare `CSp1` vs `Möbius-Kalman CSp1` vs `DiagLinearSSM`!
     - Exact `S_4` and `A_5` training & `L=1024` length-generalization CPU proof-of-concept showing `>= 99%` accuracy on `S_4` and `A_5` at `L=1024` after short-prefix training (`L_train <= 16`)!
4. **Drop-In RTX 3080 Benchmark Spec (`Door 26B`):**
   - Exact preregistered `KG-1..KG-5` thresholds, memory/FLOP/register-pressure budget for RTX 3080 `SM_86` (`8 GB VRAM`), and exact patch instructions against our Door 26 harness so we can execute `Door 26B` live on our RTX 3080 in `< 4 min` immediately!
5. **Honest Law 4 Accounting:** Clearly separate exact proved theorems (`N0`/`N1`), executed cloud CPU checks, and `UNTESTED_ON_CUDA` claims until our local RTX 3080 run completes.
