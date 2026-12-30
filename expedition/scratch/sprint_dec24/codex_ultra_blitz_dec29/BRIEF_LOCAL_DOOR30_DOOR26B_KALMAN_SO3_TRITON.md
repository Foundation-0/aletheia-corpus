# Local ULTRA Door 30 — Door 26B Live Patch (Kalman-Calibrated Conformal Quaternion Observer + SO(3)/SO(4) Adjoint Sandwich + Prefix Curriculum)

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door30_door26b_kalman_so3_triton`
**Target report:** `DOOR30_DOOR26B_KALMAN_SO3_TRITON_REPORT.md`
**Strict constraints:** CPU-only during build and tests (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch GPU (we will run live RTX 3080 right after this finishes). ZERO Claude mentions or calls. ZERO bare `assert` in verification scripts (R4 3/3: `-I -B`, `-I -O -B`, `-I -B -W error`).

## Context & Exact Root Causes From Door 26 + CLOUD-U7
1. **Door 26 live RTX 3080 result** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door26_csp1_fused_triton/`):
   - `CSp1_LogDet_Pure` already hit **1,916,737 tok/s (`3.79x` RoPE)** and **24,010 tok/J (`3.77x` RoPE)** at `L=2048` on RTX 3080, beat `Control_UnitarySU2` by `-0.33..-0.37 bpb` and `Control_RoPE_Transformer` by `-0.21..-1.02 bpb` on WikiText-2 across all 3 seeds × 3 lengths, and beat `Control_DiagLinearSSM` at `L=128` (`3.077 vs 3.134`).
   - **Two honest Stage-1 kills diagnosed via SOP-25:**
     - **Kill 1 (`KG-3` WikiText-2 `L=1024` extrapolation):** Missed `<= Diag + 0.05` ONLY at `L=1024` (`+0.076, +0.078, +0.113 bpb`) due to `+0.127 bpb` `8x` length-extrapolation drift from uncalibrated open-loop contraction `m_t = a_t * m_{t-1} + b_t`.
     - **Kill 2 (`KG-4` `S_4` and `2T` group composition):** Known-rotation oracle achieved `576/576 (100.0%)` at `L=256` and `L=1024`, while all 5 trained arms stayed at chance `~4.2%` due to (a) `2O -> S_4` `+-1` double-cover ambiguity under left-only multiplication `q * x` instead of the `SO(3)` adjoint sandwich `q * x * q_bar` (or `SO(4)` `(q_L, q_R)` double-sandwich), and (b) 256 cold-start full-length steps without a prefix curriculum (`L=4 -> 8 -> 16 -> 32 -> 64 -> 256`).
2. **Verified `CLOUD-U7` solution** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u7_nextgen_inference/tri_arch_deconv_graph_csp1.py` & `CLOUD_U7_REPORT.md`):
   - **Lifted Conformal Quaternion Kalman Observer** (still an associative monoid parallel scan!):
     `v_t = rho_t^2 * p_{t-1} + q_t`, `beta_t = v_t / (v_t + r_t)`, `p_t = (1 - beta_t) * v_t`,
     `m_t = rho_t * (1 - beta_t) * (u_t (x) m_{t-1}) + beta_t * z_t`.
   - Crucially, the exact closed-form Riccati variance `p_t` is a 1D positive Möbius/fractional-linear map `M_t(p) = (a_t p + b_t)/(c_t p + d_t)` in `PGL_2(R)` — associative under 2x2 matrix multiplication, so BOTH `p_t` (yielding `beta_t`) AND `m_t` (quaternion affine scan) execute in **O(log L) parallel prefix scan** inside a fused Triton kernel!

## Required Deliverables (All Self-Contained in Target Directory)
1. **Read** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door26_csp1_fused_triton/{triton_csp1_scan.py,csp1_models.py,door26_tasks.py,run_door26_gpu_bench.py}` AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u7_nextgen_inference/tri_arch_deconv_graph_csp1.py`.
2. **Build `triton_kalman_csp1_scan.py`**:
   - Fused Triton forward + backward kernels for the **Möbius-Riccati Kalman Conformal Quaternion Scan**:
     - Pass 1 (or fused chunked scan): 2x2 `PGL_2` Möbius scan computing exact `p_t` and optimal Kalman gain `beta_t = v_t / (v_t + r_t)` with guaranteed numerical stability (log-scale normalization of the 2x2 projective matrices so zero overflow/underflow at `L=4096+`).
     - Pass 2: Fused `CSp(1)` quaternion scan with effective contraction `alpha_t = rho_t * (1 - beta_t)` and input gain `beta_t`, supporting BOTH left-action `u_t * m_{t-1}` AND **gauge-invariant `SO(3)` adjoint readout** `Ad(m_t)(v) = m_t * v * conj(m_t) / (||m_t||^2 + eps)` (so `+-q` map to the EXACT same `SO(3)` rotation — eliminating the `2O -> S_4` sign ambiguity!).
   - Clean pure-PyTorch reference fallback for CPU unit testing AND exact analytic/autograd gradient parity checks (FP64 max grad error `< 1e-11`, FP32 parity `< 1e-4`, causal leak strictly `0.0`).
3. **Build `door30_models.py`, `door30_tasks.py`, `run_door30_gpu_bench.py`**:
   - **Matched-parameter arms** (same param budget as Door 26):
     1. `Kalman_CSp1_Adjoint` (Möbius-Riccati Kalman scan + `SO(3)` adjoint readout + prefix curriculum on group tasks)
     2. `Kalman_CSp1_Hybrid` (with 1 local sliding-window attention layer)
     3. `Control_Door26_OpenLoop_CSp1` (exact Door 26 baseline for direct A/B delta!)
     4. `Control_DiagLinearSSM`
     5. `Control_RoPE_Transformer`
   - **Ablations & Preregistered Kill Gates (`PREREG_DOOR30.md` + `PREREG_SHA256SUMS`):**
     - `KG-1`: Exact Möbius-Riccati `PGL_2` scan vs sequential Riccati parity (`< 1e-12` FP64), Triton vs PyTorch parity, `0.0` causal leak, `SO(3)` sign-invariance `Ad(-q) == Ad(+q)` exact.
     - `KG-2`: `L=2048` RTX 3080 throughput `>= 2.0x` RoPE and `tok/J >= 2.0x` RoPE with live NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), clean `memory_allocated() == 0` exit.
     - `KG-3`: WikiText-2 `L=128 -> L=1024` length-extrapolation drift cut by `>= 50%` vs `Control_Door26_OpenLoop_CSp1` AND `L=1024` bpb `<= Control_DiagLinearSSM + 0.02` across 3 seeds.
     - `KG-4`: `S_4` (`SO(3)` quotient) and `2T` (`SU(2)`) trained accuracy with prefix curriculum + adjoint sandwich reaches `>= 90%` at `L=256` and `>= 75%` zero-shot at `L=1024` (beating both `Control_DiagLinearSSM` and `Control_RoPE_Transformer` by `>= +50 pp`!), plus matched scrambled-input null `<= 10%`.
     - `KG-5`: Explicit **Negative Control**: turning OFF the `SO(3)` adjoint readout (reverting to left-action linear readout) OR turning OFF Kalman `beta_t` calibration degrades `S_4` / `L=1024` extrapolation cleanly as predicted.
   - **Must stay well inside RTX 3080 8 GiB VRAM and `< 6 min` total wall clock** when executed on GPU.
4. **Build `verify_door30_cpu.py`** (R4 3/3 compliant, zero bare asserts):
   - Exact rational (`fractions.Fraction`) test of the `PGL_2` Möbius-Riccati associative monoid law, exact `SO(3)` double-cover invariance `Ad(-q) = Ad(q)` on all 24 elements of `2T` and all 48 elements of `2O -> S_4`, exact `S_4` composition oracle (`100%`), FP64 autograd parity, causal leak `0.0`, and corruption tests (corrupted sign, broken associative order, causal peek, bad Riccati matrix) that MUST all fail.
   - Run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` using `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""`) and confirm 3/3 PASS + byte-identical outputs.
5. **Write `DOOR30_DOOR26B_KALMAN_SO3_TRITON_REPORT.md`** with exact equations, SHA-256 checksums, R4 3/3 CPU verification receipt, and exact one-line GPU launch command for RTX 3080.
