# Door 38: Exact Symplectic & Energy-Preserving Geometric Integrators — Multi-Order Kepler/N-Body/Hamiltonian PDE Multiplier & Continuum Equilibrium Convergence

## Objective
Design, algebraically certify (exact rational / algebraic order conditions), and benchmark in compiled C11 (`-O3 -march=native`) + exact Python `mpmath`/`Fraction` verification a **civilization-grade geometric-integration compute multiplier** for long-horizon Hamiltonian mechanics, celestial/orbital N-body dynamics, molecular/spin dynamics, and continuum wave/NLS/KdV PDEs — directly strengthening `Foundation-0/physics0`, `Foundation-0/continuum`, and `Moissanite-Labs` spinor/BAOAB dynamics!

### Specific Targets
1. **Exact Force-Gradient & Modified-Potential Processing Symplectic Integrators (Orders 4, 6, 8):**
   - Construct exact algebraic / closed-form (and verified high-precision `>= 50`-digit + exact algebraic equation residuals `< 1e-48`) **processed (corrector-kernel) force-gradient symplectic integrators** and **splitting schemes** tailored to separable Hamiltonians $H(q, p) = T(p) + V(q)$ AND non-separable / spinor / magnetic-field Hamiltonians ($S^2 / SO(3)$ Landau–Lifshitz–Gilbert + symplectic BAOAB / Lie–Poisson splitting on $\mathfrak{so}(3)^*$)!
   - Specifically investigate whether **kernel + symplectic corrector (processing) + single force-gradient evaluation** beats Yoshida 4th/6th, Blanes–Moan SRKN (S6/S11), and Omelyan PEFRL/FR at matched force-evaluation cost (`n_evals / step`), targeting **`>= 8x`–`100x` lower long-horizon energy error AND phase error** at equal wall-clock time on:
     1. **Eccentric Kepler problem** ($e = 0.5, 0.9, 0.99$, $10^4$–$10^5$ orbits — measuring BOTH max relative energy error $|\Delta E / E_0|$, Runge–Lenz eccentricity vector precession, and exact wall-clock `us/orbit`!).
     2. **Outer Solar System 5-body / 6-body N-body problem** ($10^5$ years, exact energy + angular momentum conservation + matched-cost accuracy!).
     3. **Rigid-body / Coupled $SO(3)$ / $S^2$ Spin-Lattice Dynamics** (exact Casimir $\|\mathbf{s}_i\|^2 = 1$ preservation to machine epsilon, exact symplectic energy drift over $10^5$ steps — connecting directly to our `Kalman_CSp1_Adjoint` & SpinorFlow $S^2/S^3$ architectures!).
     4. **1D Nonlinear Schrödinger (NLS) / Sine-Gordon Hamiltonian PDE** (spectral split-step processed 4th/6th order vs standard Strang splitting at matched FFT cost — measuring exact $L^2$ norm conservation, Hamiltonian energy error, and soliton phase accuracy!).
2. **Exact Algebraic Order-Condition Certification (Zero Hand-Waving — Laws 3 & 4):**
   - Formulate the complete **Baker–Campbell–Hausdorff (BCH) / Lyndon-word free Lie algebra order conditions** up to order 6/8 (using exact `fractions.Fraction` / rational arithmetic where coefficients are rational, and exact algebraic polynomial residuals over $\mathbb{Q}(\alpha)$ / 60-digit certified intervals via `Decimal`/`Fraction` where irrational roots occur!).
   - Verify the **exact commutator identity** for the force-gradient operator $[V, [T, V]] = -2 (\nabla V)^\top M^{-1} (\nabla V)$ (and its exact Lie–Poisson / $SO(3)$ generalization on coadjoint orbits!).
   - Explicitly test **Shadow / Modified Hamiltonian convergence** and **exact time-reversibility** ($\Phi_{-h} \circ \Phi_h = \mathrm{Id}$ to $< 10^{-15}$).
3. **Continuum Equilibrium & Resolution-Limited Entropy Bridge (`Foundation-0/continuum`):**
   - Connect directly to our PI's principle: **global Hamiltonian/symplectic determinism (Liouville volume = 1, zero fine-grained entropy growth) vs coarse-grained / resolution-limited local entropy**!
   - Measure quantitatively on the coupled $N$-spin / FPUT-$\beta$ / NLS chain how non-symplectic integrators (RK4) manufacture **spurious numerical entropy / energy drift** that destroys the fine-grained reversible equilibrium, whereas exact processed symplectic integrators preserve the true symplectic invariant ($|\Delta H| \sim O(h^p)$ bounded for $10^5+$ steps) while letting coarse-grained spatial/spectral resolution cleanly reveal the reversible-vs-apparent-entropy crossover!
   - Inspect `Foundation-0/continuum` open PRs (`#101`, `#102`, `#104` if accessible via local git or `gh` read-only — DO NOT modify any remote repo) ONLY to ensure exact mathematical alignment and honest `N0/N1/N2` attribution (cite Yoshida 1990, Blanes–Moan 2002, Chin 1997, Omelyan–Mryglod–Folk 2002, Wisdom–Holman–Touma 1996, Hairer–Lubich–Wanner accurately!).
4. **Zero-Shared-Code Exact Verification + R4 3/3 + C11 Benchmarks:**
   - Independent Python verifier `verify_door38_symplectic.py` (ZERO bare `assert`s; R4 3/3 PASS under `-I -B`, `-I -O -B`, `-I -B -W error`) verifying:
     - BCH free-Lie-algebra order conditions to exact algebra / $< 10^{-45}$ residual,
     - Exact empirical convergence slope $p \in \{4, 6, 8\}$ on Kepler/N-body/Spin/NLS,
     - Exact time-reversibility & Casimir conservation,
     - Adversarial mutation test (perturbing any single coefficient by $10^{-6}$ breaks the order condition AND collapses convergence slope from $p$ to $2$!).
   - Compiled C11 benchmark (`bench_door38.c`, `-O3 -march=native -lm`) measuring matched wall-clock cost (`work-precision Pareto frontier`: exact accuracy vs wall-clock `ms` across RK4, Leapfrog, Yoshida-4/6, PEFRL, Blanes–Moan SRKN, and our Processed Force-Gradient / Lie–Poisson integrators!).

## Hard Operational Constraints
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`) and ZERO Lean (`lake build`).**
- Keep RAM `< 2 GiB`, single-threaded pinned C11 benchmarks.
- Strict Law 4 honesty: cite prior art (`Blanes-Moan`, `Chin`, `Omelyan`, `Yoshida`, `Wisdom-Holman`) accurately and tag every scheme `N0`/`N1`/`N2`.
- Seal all artifacts with `SHA256SUMS`.

## Required Deliverable
Write the complete technical report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door38_symplectic_continuum/DOOR38_SYMPLECTIC_CONTINUUM_REPORT.md`
containing work-precision Pareto tables across all 4 physical systems, exact BCH/Lyndon-word order-condition proofs, Lie–Poisson $SO(3)$ spin-lattice generalization, Continuum fine-grained vs coarse-grained entropy experiment, R4 3/3 receipts, SOP-27 Why-Peel, and PR staging plan for `Foundation-0/physics0` & `Foundation-0/continuum`.
