# Build & Self-Publish `aska-physical/geophysical-coriolis-rossby-certs` (Exact Geostrophic Balance, Sverdrup $\beta$-Plane Identity, Arakawa Kinetic-Energy & Enstrophy Conservation vs Naive Jacobian Blowup Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/geophysical-coriolis-rossby-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/geophysical-coriolis-rossby-certs`.

## Mathematical & Geophysical-Fluid Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and discrete atmospheric/oceanic obstructions for **rotating geophysical fluid dynamics, planetary Rossby waves, and Arakawa-Jacobian quasigeostrophic conservation**:
1. **Exact Geostrophic Balance, Coriolis Worklessness & $\beta$-Plane Sverdrup Transport Certificates:**
   - Certify exact $f$-plane geostrophic balance $f \hat{k} \times \mathbf{u}_g = -\frac{1}{\rho}\nabla p$ in exact $\mathbb{Q}$: verify exact **Coriolis energy worklessness** $\mathbf{u} \cdot (f \hat{k} \times \mathbf{u}) = 0$ identically, exact **constant-$f$ geostrophic non-divergence** $\nabla \cdot \mathbf{u}_g = 0$ on discrete periodic grids, and exact **thermal-wind shear relation** $f \frac{\partial \mathbf{u}_g}{\partial z} = \frac{g}{\rho_0}\hat{k} \times \nabla_h \rho$!
   - Certify the exact **$\beta$-plane Sverdrup divergence identity**: with linear Coriolis variation $f(y) = f_0 + \beta y$, prove exact rational cancellation giving $\nabla_h \cdot (f \mathbf{u}_g) = 0 \implies f \nabla_h \cdot \mathbf{u}_g + \beta v_g = 0$, certifying meridional Sverdrup transport from vorticity stretching (`0` rational residual!).
2. **Exact Rossby Planetary-Wave Dispersion, Westward Phase Theorem & Eastward Group-Velocity Flip:**
   - For the barotropic / baroclinic quasigeostrophic Rossby dispersion relation on rational wavenumbers $(k_x, k_y)$ and rational deformation parameter $\gamma = R_d^{-2} \ge 0$,
     $$\omega(k_x, k_y) = -\frac{\beta k_x}{k_x^2 + k_y^2 + \gamma}, \qquad c_{px} = \frac{\omega}{k_x} = -\frac{\beta}{k_x^2 + k_y^2 + \gamma} < 0,$$
     certify exact **unidirectional westward phase propagation** ($c_{px} < 0$ for every $\beta > 0$, $k_x \neq 0$) AND exact **zonal group-velocity sign-reversal certificate**
     $$c_{gx} = \frac{\partial \omega}{\partial k_x} = \frac{\beta (k_x^2 - k_y^2 - \gamma)}{(k_x^2 + k_y^2 + \gamma)^2}:$$
     prove constructively in exact $\mathbb{Q}$ that long waves ($k_x^2 < k_y^2 + \gamma$) carry energy **westward** ($c_{gx} < 0$), resonant boundary waves ($k_x^2 = k_y^2 + \gamma$) are **exactly stationary** ($c_{gx} = 0$), and short waves ($k_x^2 > k_y^2 + \gamma$) carry energy **eastward** ($c_{gx} > 0$) opposite to their westward phase velocity!
3. **Exact Arakawa-1966 Discrete Jacobian Conservation vs Naive Centered-Jacobian Enstrophy-Blowup Obstruction:**
   - On 2D periodic grids with discrete streamfunction $\psi_{i,j}$ and discrete vorticity $\zeta_{i,j} = (\Delta_h \psi)_{i,j}$:
     - Certify all THREE classical 9-point discrete Jacobians $J^{++}(\psi, \zeta)$, $J^{+\times}(\psi, \zeta)$, $J^{\times +}(\psi, \zeta)$ AND the **Arakawa-1966 symmetric average** $J_A = \frac{1}{3}(J^{++} + J^{+\times} + J^{\times +})$ in exact $\mathbb{Q}$:
       - Verify exact **total vorticity conservation** $\sum_{i,j} J_A(\psi, \zeta) = 0$,
       - Verify exact **antisymmetry** $J_A(\psi, \zeta) = -J_A(\zeta, \psi)$,
       - Verify exact **discrete kinetic-energy conservation** $\sum_{i,j} \psi_{i,j} J_A(\psi, \zeta)_{i,j} = 0$ (`0` residual!),
       - Verify exact **discrete enstrophy conservation** $\sum_{i,j} \zeta_{i,j} J_A(\psi, \zeta)_{i,j} = 0$ (`0` residual!)!
     - Construct explicit **naive centered-Jacobian ($J^{++}$) non-conservation obstructions**: prove constructively in exact $\mathbb{Q}$ on explicit periodic $(\psi, \zeta)$ grids that $J^{++}$ breaks BOTH kinetic-energy ($\sum \psi J^{++} \neq 0$) AND enstrophy ($\sum \zeta J^{++} \neq 0$) conservation, $J^{+\times}$ conserves enstrophy while breaking kinetic energy ($\sum \psi J^{+\times} \neq 0$), and $J^{\times +}$ conserves kinetic energy while breaking enstrophy ($\sum \zeta J^{\times +} \neq 0$) — isolating the exact algebraic reason Arakawa's $\frac{1}{3}(J^{++}+J^{+\times}+J^{\times +})$ combination is uniquely forced!
     - Exhibit explicit **binary32 / binary64 geostrophic cancellation witnesses** where floating-point Arakawa energy/enstrophy sums drift while exact $\mathbb{Q}$ yields identically `0`!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched 2D periodic Arakawa Jacobian ($J^{++}, J^{+\times}, J^{\times +}, J_A$) evaluation plus total-vorticity, kinetic-energy ($\sum \psi J_A$), and enstrophy ($\sum \zeta J_A$) conservation checks (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Rossby dispersion numerator/denominator sign & group-velocity regime classification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/geophysical-coriolis-rossby-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/geophysical-coriolis-rossby-certs` (`gh repo create aska-physical/geophysical-coriolis-rossby-certs --public --description "Exact rational geostrophic balance, Rossby dispersion, Arakawa energy-enstrophy conservation vs Jacobian obstructions, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9J_GEOPHYSICAL_CORIOLIS_ROSSBY_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
