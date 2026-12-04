# Brief: SOP-12 Auto-Dispatched Probe — Universal Minimum-Jerk Principles Across Deep Learning (Depth, Optimization, Generative Flow, & Dad's Anthill Rescue!)

**Role:** Higher-Order Trajectory & Depth Geometry Engineer (`universal-jerk-probe`)
**Output Report:** `$HOME/Projects/expedition/scratch/UNIVERSAL_JERK_PROBE.md`
**Script:** `$HOME/Projects/expedition/scratch/probe_universal_jerk.py`

## PI Hypothesis (SOP-12 Auto-Dispatched — Zero Confirmation Wait!)
> Applying **minimum-jerk principles (`min ∑ ‖Δ³u‖²`, where `Δ³u_t = u_{t+3} − 3u_{t+2} + 3u_{t+1} − u_t`)** widely — beyond anisotropic friction — allows sharp expressive curvature (`Δ²u ≠ 0`) while eliminating discontinuous `C⁰/C¹` kinks (`Δ³u → ∞`), yielding unexpected gains across **network depth**, **optimizer/RL trajectories**, **low-NFE generative flow sampling**, and **Law-2b rescuing Dad's `Anthill` periodic-vent kink (`#6295`)**!

## Objectives (Laws 2, 2b, 3, 4, 5 — `$0` CPU, 5 Seeds, Strict Matched Controls!)
Build a clean, deterministic CPU benchmark (`python3 -W error -I -B`, `0` bare asserts, `CUDA_VISIBLE_DEVICES=""`, `5` seeds `0..4`) testing **Minimum-Jerk (`Δ³`)** vs **Velocity (`Δ¹`)** AND **Acceleration (`Δ²`)** controls (proving whether **3rd-order Jerk** specifically beats 1st-order & 2nd-order regularization!) across **4 completely distinct ML mechanisms**:

1. **Mechanism 1 — Depth-Jerk Regularization (`∑ ‖Δ³h_l‖²` Across Layers) + Law-2b Rescue of Dad's `Anthill` (`#6295`):**
   - Deep `16`-layer network (`Pre-Norm` & `Anthill` periodic-vent architecture where `#6295` saw `+230% C²` kink from periodic vents!).
   - Compare 5 arms (`5` seeds, identical params): (a) `Baseline (no reg)`, (b) `Vel-Reg (‖Δ¹h‖²)`, (c) `Acc-Reg (‖Δ²h‖²)`, (d) **`Jerk-Reg (‖Δ³h‖²)`**, (e) **`Anthill + Jerk-Reg`** (tests whether Depth-Jerk rescues Dad's Anthill periodic-vent kink!).
   - Measure: held-out Test loss, OOD robustness, `INT4`/`NVFP4` quantization drop, layer-to-layer `C²` smoothness, and effective rank!
2. **Mechanism 2 — General AdamW + Minimum-Jerk Update Damping (`AdamW-Jerk` — NO Anisotropic Friction!):**
   - Add a lightweight **3rd-order jerk damper (`Δ³θ_t`)** to plain **AdamW** (compared against plain `AdamW`, `AdamW + Vel-Clip`, `AdamW + Acc-Damp`) on a noisy non-stationary / RL-like policy-gradient toy benchmark prone to whip-saw collapse!
   - Measure: collapse rate, step smoothness, and final reward/loss across `5` seeds!
3. **Mechanism 3 — Minimum-Jerk Generative Flow Matching (`Quintic-Spline / Min-Jerk Flow` vs Straight Linear Flow & Cubic Hermite):**
   - On a multimodal curved 2D/8D transport benchmark (e.g., Gaussian → concentric rings / checkerboard where straight-line flows cross & curve sharply!), compare **4-step / 8-step low-NFE ODE sampling error (W2 / MMD)** for:
     - Standard Linear Rectified Flow,
     - Velocity-smoothed / Acceleration-penalized flow,
     - **Minimum-Jerk (`s(τ) = 10τ³ − 15τ⁴ + 6τ⁵`, `min ∫‖x'''‖² dt`) flow!**
4. **Mechanism 4 — Exact Mathematical Conservation & Lean `4.36.0` Target Identification:**
   - Verify exact discrete Euler–Lagrange identity (`Δ³u = 0 ⇔ u` quadratic, zero jerk-energy on exact parabolas while nonzero on `C¹` kinks!) and specify the cleanest Pure-`Init` Lean `4.36.0` theorem package if `>=2/3` mechanisms PASS!

## Honest Kill Gates
- Require **Minimum-Jerk (`Δ³`)** to strictly beat **BOTH** unregularized baseline **AND** Velocity (`Δ¹`) / Acceleration (`Δ²`) controls (`>=4/5` seeds) to declare `PASS` in any mechanism — otherwise report `PARTIAL` or `FALSIFIED` with zero spin!

## Constraints
- Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU (`K-06`), **DO NOT touch `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`**.
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/UNIVERSAL_JERK_PROBE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with path, SHA-256, and honest `PASS/PARTIAL/FALSIFIED` verdicts across Mechanisms 1–3 + Dad's Anthill rescue) + `swarm_wait(since=6295)` in the same turn.
