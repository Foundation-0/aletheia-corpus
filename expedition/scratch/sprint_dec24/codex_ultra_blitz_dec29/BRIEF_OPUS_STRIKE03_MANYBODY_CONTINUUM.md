# Frontier Pure-Physics Ping-Pong Strike 3: Tightened Exact Rational Many-Body Quantum Thermodynamic-Limit SDP Bounds & Higher-Order Equilibrium-Resolution Inequalities

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike03_manybody_continuum`

## Mathematical Physics Objective (Quantum Many-Body Physics, Continuum Gravity & Non-Equilibrium Information Theory)
Two freshly completed studies give us exact certified springboards:
1. **Many-Body Thermodynamic-Limit Exact Rational SDP Brackets** (`../door80_manybody_thermodynamic_sdp/DOOR80_MANYBODY_THERMODYNAMIC_SDP_REPORT.md`):
   - Certified 19 exact rational thermodynamic-limit ground-state energy brackets across 2D Square Heisenberg (`[-0.68968807476, -0.624399842993]`), $J_1$-$J_2$ at $J_2/J_1=0.50$ (`[-0.53273969, -0.469097309363]`), Kagome (`[-0.46647072, -0.417722461190]`), Triangular (`[-0.59564451, -0.481852706824]`), and 2D Hubbard $U=8$ at $n=1$ (`[-0.76892250, -0.378240350597]`) and $n=7/8$ (`[-1.07248846250, -0.550794529233]`).
2. **Equilibrium, Charged Area & Finite-Resolution Entropy Obstructions** (`../meta05_equilibrium_continuum_physics/META05_EQUILIBRIUM_CONTINUUM_PHYSICS_REPORT.md`):
   - Proved the charged area-angular-momentum inequality $(8\pi J/A)^2 \le (1 + \lambda - s)(1 + \lambda/3 + s)$ with smooth constraint equality, AND strengthened discrete finite-resolution irreversibility to the quartic Pinsker bound $e_T^2/2 + e_T^4/36 \le D_T = D_0 + \sum_{t<T}(m_t - b_t)$ (sharp on 3 atoms).

**Your Mission (Two Concrete Breakthrough Deliverables):**
1. **Strictly Tighten Thermodynamic-Limit Exact Rational Quantum Lower Bounds (`Door 80` Extension)**:
   - Inspect how `Door 80` decomposes translation-invariant lattice Hamiltonians into overlapping finite cluster tiles and builds exact rational PSD (`LDL^T` / Cholesky / SOS) certificates.
   - Use **exact symmetry block-diagonalization** ($SU(2)$ total-spin / $S_z$ / spin-flip / lattice point-group irreps) and/or **stronger cluster-overlap / frustration-free Anderson–Kull–Barthel-style bond reweighting** to strictly tighten the certified exact rational thermodynamic-limit ground-state energy lower bound on AT LEAST **two** of the 5 flagship models (highest priority: 2D Square Heisenberg above `-0.68968807476`, Kagome above `-0.46647072`, $J_1$-$J_2$ ($0.50$) above `-0.53273969`, or 2D Hubbard $U=8, n=7/8$ above `-1.07248846250`)!
   - Every improved lower bound MUST be backed by an **exact rational (`fractions.Fraction` / `int`) positive-semidefinite certificate** (`H_tile - e_0 I = L D L^T` with strictly positive rational pivots $D > 0$ or exact rational SOS decomposition) verifiable independently with ZERO floating-point tolerance!
2. **Higher-Order Exact Equilibrium-Resolution & Charged-Area Theorems (`META-05` / `Foundation-0/continuum` Extension)**:
   - Prove the sharp **6th-order Pinsker / Vajda–Fedotov exact rational inequality** (or sharp multi-step reverse-conditional contraction bound) tightening $e_T^2/2 + e_T^4/36 \le D_T$, WITH explicit sharpness witness(es) AND explicit minimal counterexample showing where naive 6th-order constants fail!
   - Investigate the exact **multi-charge / electromagnetic + cosmological-constant extension** of $(8\pi J/A)^2 \le (1 + \lambda - s)(1 + \lambda/3 + s)$ (testing if equality holds under smooth axisymmetric maximal initial data and identifying exact sharpness obstructions!).
3. **Zero-Shared-Code Independent Verification + Pure-`Init` Lean 4.37.1 Formalization**:
   - Write an exact integer/rational Python verifier (`verify_opus_strike03_exact.py`) with comprehensive adversarial mutations (sign flips, shift lower bound by $+10^{-9}$, break symmetry/PSD pivot, perturb trajectories), passing 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, saved to `R4.txt`).
   - Write a pure-`Init` Lean 4.37.1 formalization (`ManyBodyContinuumBounds.lean`, `import Init` ONLY, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`) proving the core rational PSD-tile lower-bound soundness theorem + the new higher-order equilibrium-resolution & charged-area inequalities, verified under:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh ManyBodyContinuumBounds'`
4. Write `OPUS_STRIKE03_REPORT.md` with exact comparison tables vs `Door 80` and `META-05`, honest `N0`/`N1` tags, mutation counts, Lean theorem count, and `SHA256SUMS`.
