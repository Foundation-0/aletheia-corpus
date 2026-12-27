# Frontier Breakthrough V3b — Breaking the Stellarator Quasisymmetry vs. Modular Coil Complexity Wall (Opus 5.6 xhigh — Continuation & Final Sealing)

Your previous 120-turn `claude-opus-5-6 --effort xhigh` run already performed the deep near-axis theory & 3D Biot-Savart coil optimizations in `work/` (`L_TS_*.pkl`, `PL_*.pkl`, `L_q3_*.pkl`, `L_h*.pkl`, `base2.py`, `base3.py`, `e8.py`, `e9.py`, `base23.log`, `e8.log`) and wrote `deliverable/independent_fieldline_verifier.py` (`11.4 KB`), timing out at 1860s right before finalizing the clean deliverable package!

## Your Mission Now (Finish Strong & Seal in <= 12 Minutes!)
Original prompt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3b_stellarator_coils/PROMPT_OPUS56_FRONTIER_V3B_STELLARATOR_COILS.md`
Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3b_stellarator_coils/deliverable/`
Work directory with your existing optimization runs: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3b_stellarator_coils/work/`

1. **Inspect `work/` (`e8.log`, `base23.log`, `e9.py`, and your saved `.pkl` coils) and export the winning invented coil family + apples-to-apples modular-coil baseline(s) as clean JSON files in `deliverable/`!**
2. **Package the three core scripts cleanly inside `deliverable/`:**
   - `near_axis_theory.py`: exact Garren-Boozer $O(\epsilon^2)$ solver + symbolic/exact rational (`SymPy`/`fractions.Fraction`) proofs of your structural invariants & obstruction bounds,
   - `coil_optimizer_and_biot_savart.py`: clean head-to-head coil geometry evaluation, quadrature convergence check (`2×` refinement), engineering metrics ($d_{\min}/R_0$, coil-to-coil clearance, $\kappa_{\max} R_0$, coil length), and Monte Carlo 3D manufacturing-perturbation robustness test,
   - `independent_fieldline_verifier.py`: ZERO-shared-code 3D Biot-Savart DOP853 field-line tracer reading ONLY raw coil JSON files to certify nested Poincaré flux surfaces, actual $\iota(r)$, magnetic well $V'' < 0$ (or honest magnetic-hill reporting!), and actual $|B|$ quasisymmetry residual $f_{\text{QS}}$ directly from traced 3D field lines!
3. **Write the formalization blueprint & crisp docs (strict Laws 3 & 4 honesty!):**
   - `deliverable/THEOREM_AND_LEAN_BLUEPRINT.md`: exact analytic Garren-Boozer & coil-complexity theorems + Lean 4 algebraic lemma blueprint ready for Round 2 independent verification & formalization!
   - `deliverable/FINDINGS.md` (`<= 40` lines: exact head-to-head quantitative table comparing invented topology vs baseline modular coils on $f_{\text{QS}}$, $\kappa_{\max} R_0$, $d_{\min}/R_0$, $V''$, $\iota$, tolerance survival; exact obstructions/scope boundaries; reproduction command; `SHA256SUMS` count).
   - `deliverable/README.md` (clean reader-facing docs, zero internal IDs, zero `/home/` paths, zero em-dashes `—`).
4. **Build `deliverable/run_all.py` & Seal `SHA256SUMS`:**
   - `run_all.py` must reproduce the full symbolic/near-axis verification + Biot-Savart evaluation + independent DOP853 field-line verification + tolerance Monte Carlo cleanly in `<= 120s` (use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES=""`, zero `__pycache__` left behind!).
   - Seal `deliverable/SHA256SUMS` covering every file in `deliverable/` and verify `sha256sum -c SHA256SUMS` passes 100%.
