# Mission: ASTRA-9 — RTX 3080 GPU Verification of Signed Gyroscopic Preconditioning, Smooth Alignment-Tilted Equilibrium Loss, and Conformal Spin+(D,1) Möbius Retraction

Work strictly under Host Guard (`K-06`, exclusive RTX 3080 GPU window, zero Lean builds, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, verify `nvidia-smi < 50 MiB` at end!). Do NOT push to GitHub or modify weights of any published release (`WEIGHTS=0`).

## Primary T^0 Starting Point (Built by ASTRA-8)
Read targeted slices of `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra08_evaccorp_spinor_hexode/`:
- `ASTRA08_EVACCORP_SPINOR_HEXODE_REPORT.md` (specifically Priority 1 & Priority 2 GPU specs around lines 340–390, A1–A4 formulas, and baseline constraints)
- `stage2_pilot.py` (ready-to-run Priority 1 pilot specification!)
- `verify_evaccorp_operators.py` (exact rational & FP64 reference formulas)

## Scientific Hypotheses to Prove or Falsify on Real RTX 3080 Hardware (Strict Preregistration FIRST!)
BEFORE admitting the first GPU process, write and SHA-256-seal `./PREREGISTRATION.json` pinning all seeds, exact tolerances, control arms, NVML power telemetry method (`nvml_avg_power_w`, `energy_j_per_tok` / `energy_j_per_solve`, `energy_tok_per_j` / `energy_solves_per_j`, `energy_wh_run` + hardware disclaimer), and kill gates!

### Experiment 1 — Priority-1 Signed Gyroscopic Preconditioning & Adjoint-Sign Verification on RTX 3080 (`stage2_pilot.py` Scaled + Full VJP)
Remember ASTRA-8 proved two sharp facts on CPU:
1. The equilibrium cancellation adjoint requires the **corrected transpose sign** ($y' = B^\top(g - K^\top y)$), NOT the flipped sign published in external feedback!
2. Universal precession acceleration is **FALSE** — on non-normal couplings, one sign of $\gamma$ accelerates settling by `3.3x`, while the opposite sign slows it by `2.4x`!

Execute the full preregistered RTX 3080 GPU experiment:
- **Batch:** `4,096` non-normal coupled systems per seed across **seeds `17..21`** (`17–18` calibration, `19–21` locked held-out test!), randomized arm order, lower-causal-block jitter `0.15`, $\Delta t = 0.125$, implicit midpoint (no TF32; run BOTH FP64 and FP32!).
- **Arms:** $\gamma = 0$ (baseline), calibrated favorable signed $\gamma^*$ (selected ONLY on seeds `17–18`, NEVER peeking at `19–21`!), opposite-sign $-\gamma^*$ (matched adversarial control!), naive flipped-sign written integral (to verify its gradient error blows up or lags!), and explicit tangent Cayley control.
- **Checks:**
  * Compare implicit equilibrium adjoint gradient against both direct `linalg.solve` reference and long BPTT + central finite differences (require relative gradient error `< 1e-6` in FP64 on the corrected-sign adjoint!).
  * Measure last failure + 1 tick (`FP64 1e-9`, `FP32 1e-5`, censor at `384`), synchronized CUDA-event median recurrent time (9 runs after warmup), **setup-inclusive end-to-end wall time**, AND live **NVML power & energy (`W`, `J/solve`, `Wh`)**!
  * **Kill gate:** Clear promotion ONLY IF fixed signed $\gamma^*$ selected on seeds `17–18` achieves zero censored cases, `>= 20%` fewer worst-case ticks, AND lower median time on EACH of held-out seeds `19, 20, 21` vs $\gamma = 0$ in BOTH precisions (and report honestly whether setup-inclusive end-to-end time also wins or breaks even!).

### Experiment 2 — Curing the Antipodal Plateau on Real RTX 3080 $S^2/S^3$ Spinor Dynamics (Smooth Alignment Tilt vs $R_0$ vs Flat-Hemisphere $R_+$)
ASTRA-8 proved by Lagrange's identity that $\mathcal{R}_+(\mathbf{s},\mathbf{H}) = \|\mathbf{s}\times\mathbf{H}\|^2 + [\max(0,-\mathbf{s}\cdot\mathbf{H})]^2 \equiv \|\mathbf{H}\|^2$ has **zero tangent gradient across the entire negative hemisphere** (leaving `51/96` $S^2$ and `56/96` $S^3$ starts trapped!).
Test on a real RTX 3080 batched $S^2/S^3$ equilibrium spinor layer (`B=32, L=128, C=16` spins, depths `K=16, 32, 128` for `8x` depth extrapolation, paired initializations & matched synthetic non-Abelian / sequence targets + adversarial near-antipodal starts):
- **Arms (strictly paired):**
  1. Naive torque penalty $R_0 = \|\mathbf{s}\times\mathbf{H}\|^2$ (SpinorFlow baseline)
  2. Proposed $R_+ = \|\mathbf{s}\times\mathbf{H}\|^2 + [\max(0,-\mathbf{s}\cdot\mathbf{H})]^2$ (flat negative hemisphere)
  3. **Repaired Smooth Alignment Tilt:** $\mathcal{L}_{\mathrm{align}}(\mathbf{s},\mathbf{H}) = \|\mathbf{H}\|^\alpha (1 - \mathbf{s}\cdot\hat{\mathbf{H}}_\epsilon)$ (plus $\mathcal{R}_+$ as stopping diagnostic only!)
  4. **Repaired Conformal $\mathrm{Spin}^+(D,1)$ Zero-Square-Root Möbius Retraction** (boost caps `0.2`, `0.4`) vs standard tangent Cayley vs BAOAB!
- **Metrics:** Wrong-hemisphere trapping rate, `K=16 -> 128` (`8x`) depth-extrapolation logit drift, held-out task NLL, FP64-vs-FP32 max squared-norm defect (`< 1e-5` at 128 steps without re-normalization!), wall-clock throughput, peak VRAM (`MiB`), and live **NVML power/energy (`W`, `J/step`, `Wh`)**!
- **Controls & Kill Gates:** Report exact 95% paired bootstrap CIs across disjoint evaluation batches (zero seed-as-corpus inflation); kill any arm that fails `8x` drift, introduces NaN/norm blowup, or loses held-out NLL.

### Experiment 3 — Exact-Arithmetic (`3x R4`) Verifier & Clean Teardown
1. Write a standalone CPU-runnable exact verification script `verify_astra09_signed_spinor.py` checking all algebraic identities (signed adjoint transpose, Lagrange identity plateau vs smooth alignment gradient, rational Möbius $S^{D-1}$ norm preservation, and JSON receipt SHA-256 / tolerance bounds), with `>= 15` adversarial mutations rejected and `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, 0-byte stderr, byte-identical stdout).
2. Confirm clean GPU teardown (`torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`).
3. Write `SHA256SUMS` and a crisp, brutally honest report `./ASTRA09_SIGNED_PRECOND_ALIGN_GPU_REPORT.md` (with Law-4 verdicts `PASS`/`PARTIAL`/`FALSIFIED` per experiment, complete NVML power tables, and exact transfer patch spec for `Moissanite-Labs/{kernels,holosphere,weft-loom}`).
