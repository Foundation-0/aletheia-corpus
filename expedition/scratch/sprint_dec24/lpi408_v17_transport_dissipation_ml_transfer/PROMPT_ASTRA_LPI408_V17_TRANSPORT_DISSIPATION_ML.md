# Stage-2 ML, Sampling & Optimization Transfer of Exact Transport, Dissipation, Gradient-Flow & Precision Bounds

You are executing a rigorous, preregistered Stage-2 ML / optimization / sampling transfer study derived strictly from the verified 616-theorem pure-math & statistical-physics formalisation at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/deliverable/`

Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi408_v17_transport_dissipation_ml_transfer`
Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi408_v17_transport_dissipation_ml_transfer/deliverable`

## Core Mandate (Exact-Operator Transfer — Zero Vocabulary Smuggling!)
First inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/deliverable/FINDINGS.md` and `deliverable/lean/EqTransport/*.lean`. Map its exact rational operators (NOT analogies!) across four ML / optimization / sampling domains, including explicit honest boundary & falsification stress arms:

1. **Pillar 1 — Exact Discrete Optimal Transport Duality (`weak_duality`, `optimal_iff_monotone`, `kantorovich_rubinstein`, `split_forced`, `exchanges_are_not_enough`, `one_potential_needs_triangle`) $\to$ MoE Expert Assignment, Token-Batch Matching & Dual Critics:**
   - Compare cyclic-monotone exact OT assignment vs greedy top-1 and 2-swap local search (explicitly testing 3-cycle rerouting gains where every 2-swap worsens cost!).
   - Compare single-potential ($W_1$ Lipschitz critic) tightness on metric costs vs strict certification gap on squared-distance ($W_2^2$) costs where triangle inequality fails (`one_potential_needs_triangle`).
   - Compare soft mass-splitting routing vs hard top-1 expert assignment (`split_forced` when source/target capacities force splitting, vs `pairing_suffices` honest boundary where balanced capacities gain zero from splitting!).
2. **Pillar 2 — Kolmogorov Detailed Balance vs Non-Reversible Steady Currents (`kolmogorov`, `dissipation_zero_iff`, `cycle_decomposition`, `entropy_gt_dissipation`, `always_balanced_iff_acyclic`, `triangles_are_not_enough`) $\to$ Reversible vs Non-Reversible MCMC & State-Graph Samplers:**
   - Compare balanced (detailed-balance / Metropolis) vs driven non-reversible cycle-current transition kernels with the exact same target stationary distribution on finite state graphs (rings, coupled loops, 4-cycles without triangles, and trees).
   - Measure exact mixing / lag-1 autocorrelation & asymptotic variance improvements from nonzero cycle current $J \neq 0$ alongside exact dissipation $S = \sum 2J^2/A$ and entropy production $\sigma > S$.
   - Explicitly test the honest **acyclic tree boundary** (`always_balanced_iff_acyclic`: zero non-reversible speedup is even algebraically possible on any tree!) and **4-cycle non-triangle boundary** (`triangles_are_not_enough`).
3. **Pillar 3 — Implicit/Proximal vs Explicit Euler `2/L` Wall & Hodge Curl Obstruction (`prox_descent`, `implicit_needs_convexity`, `euler_threshold`, `wall_needs_its_direction`, `hodge`, `no_periodic_orbit`, `monotone_is_not_gradient`) $\to$ Optimizer Step-Size Cliffs & Multi-Agent / Minimax Rotational Cycling:**
   - Compare explicit gradient descent vs proximal/implicit steps across curvature threshold $t < 2/L$, $t = 2/L$, and $t > 2/L$ along both top-curvature and orthogonal directions (`wall_needs_its_direction`), AND test the exact **non-convexity boundary** (`implicit_needs_convexity`: implicit steps can INCREASE energy on non-convex quadratic `-x^2/2`!).
   - Apply exact Hodge orthogonal decomposition (gradient + curl/circulation) to coupled minimax / bilinear / multi-agent game dynamics: show pure gradient-flow games obey `no_periodic_orbit`, whereas monotone rotational fields (like simultaneous GDA on bilinear games, `monotone_is_not_gradient`) cycle perpetually unless circulation is damped (e.g., extragradient / proximal damping), and verify where extragradient fails or slows on pure potential tasks!
4. **Pillar 4 — Thermodynamic Uncertainty Relation (`uncertainty_bound`: $V/m^2 \cdot S \ge 2$, `precision_tight_iff`, `dissipation_does_not_buy_precision`, `steps_beat_the_bound`) & Onsager Reciprocity (`reciprocity`, `driven_not_reciprocal`, `driven_but_reciprocal`) $\to$ Stochastic Current-Estimator Precision Floor & Coupled-Layer Response Symmetry:**
   - Test exact optimal current weighting ($w_e \propto J_e / A_e$ achieving exact TUR tightness `2`) vs unweighted/single-edge/blind estimators (`dissipation_does_not_buy_precision`: nonzero dissipation with zero signal!).
   - **Test the discrete-step ML loop bypass (`steps_beat_the_bound`):** verify that discrete-time stochastic updates can beat the continuous-time TUR bound of `2` (achieving $\le 9/5$)!
   - Test multi-terminal Jacobian/response symmetry in equilibrium vs driven coupled layers: 3-terminal measurement detects broken detailed balance (`driven_not_reciprocal`), whereas 2-terminal projection camouflages a driven non-equilibrium layer as symmetric (`driven_but_reciprocal` `-7/9` both ways!).

## Strict Engineering, Formal Verification & Scientific Rigor Standards
- **CPU-Only & Resource Cap:** Strictly CPU (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `OPENBLAS_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`). Zero GPU usage.
- **Preregistration First:** Write `deliverable/PREREGISTRATION.json` and `deliverable/PREREGISTRATION.sha256` BEFORE running the final paired-seed experiments (`16–20` preregistered contrasts across `16` paired seeds, exact two-sided sign test + exact rational Holm-Bonferroni correction using `fractions.Fraction`, including explicit honest stress/falsification arms!).
- **Lean 4.37.1 (`Init`-only) Formalisation (`deliverable/lean/`):**
  - Pin `lean-toolchain` to `leanprover/lean4:v4.37.1`.
  - Build a clean self-contained `Init`-only Lean 4 library (reusing core rational modules from `v17` cleanly as `Transfer/Source/` if helpful, AND proving **new genuine Stage-2 ML transfer theorems** in `Transfer/*.lean` & `Transfer.lean` — e.g., exact 3-cycle routing improvement over 2-swaps, squared-cost single-critic certification gap, tree no-speedup theorem for non-reversible samplers, explicit vs proximal curvature & non-convex failure theorem, bilinear curl work vs potential no-orbit theorem, optimal vs blind estimator TUR tightness & discrete-step `< 2` witness, and 2-terminal reciprocity camouflage theorem!).
  - Compile with `lake build --wfail` (RC=0, zero warnings/errors), verify with `$HOME/.local/bin/leanchecker --fresh` (NEVER pass `--help` to `leanchecker`!) plus independent `#print axioms` check confirming ZERO `sorry`, ZERO `admit`, ZERO `sorryAx`, ZERO custom axioms. Save `deliverable/lean_replay.txt` and `deliverable/lean/check.sh`.
- **Independent Exact-Rational Oracle & R4 3-Mode Parity:**
  - Write `study.py`, `replay.py`, `verify_exact_oracle.py`, and `check_modes.py` (exact `fractions.Fraction` / `int`, zero bare `assert` statements, deterministic seeded execution).
  - Verify ALL CSVs and `oracle_replay.txt` are byte-identical across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`mode_checks.json`).
- **Publication-Grade External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
  - Write `deliverable/FINDINGS.md` (`<= 2500 B`, crisp, dense, Raz's voice — include summary table of wins/ties/reversals + honest limits), `deliverable/TRANSPORT_DISSIPATION_ML_TRANSFER_REPORT.md` (full report with all preregistered contrasts, exact rational p-values, Lean theorem anchors, and honest limits), and `deliverable/README.md`.
  - **STRICT PROSE HYGIENE:** Zero internal tracking IDs (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero `/home/` paths, **zero em-dashes (U+2014)**, zero `.html` files, honest `N0`/`N1` tags!
  - Verify `0` failures and `0` warnings on ALL three markdown files via:
    ```bash
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/FINDINGS.md --dupes --strict
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/TRANSPORT_DISSIPATION_ML_TRANSFER_REPORT.md --dupes --strict
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict
    ```
- **Seal `deliverable/SHA256SUMS`:** Exclude `.lake/` and `__pycache__/`; verify `(cd deliverable && sha256sum -c SHA256SUMS)` exits 0 with 100% `OK`.
