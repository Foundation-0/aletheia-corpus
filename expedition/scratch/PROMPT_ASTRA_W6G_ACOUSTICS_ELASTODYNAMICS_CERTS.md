# Brand-New Public Repository Task: `aska-physical/acoustics-elastodynamics-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6g-acoustics-elastodynamics-certs`
(target GitHub repo: `aska-physical/acoustics-elastodynamics-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **anisotropic linear elasticity, Christoffel acoustic wave hyperbolicity, Rayleigh surface-wave secular roots, impedance reflection/transmission, and discrete elastodynamic stress-velocity integration**:
1. **Exact-$\mathbb{Q}$ Stiffness Positive-Definiteness & Stability-Bound Certificates:**
   - Certify exact thermodynamic stability (strict positive-definiteness via exact rational Sylvester/LDL minors $d_i > 0$ of $6\times 6$ Voigt elasticity tensors $C$) across isotropic (exact Born bounds $\mu > 0$, $3\lambda + 2\mu > 0$, $-1 < \nu < 1/2$), cubic ($C_{11} > |C_{12}|$, $C_{11} + 2 C_{12} > 0$, $C_{44} > 0$), hexagonal/transversely isotropic, and orthotropic crystals (including honest unstable/negative-minor obstructions!).
   - Certify exact isotropic P-wave & S-wave speed ratio $c_P^2 / c_S^2 = \frac{2(1-\nu)}{1-2\nu} > 4/3$ for all $\nu \in [0, 1/2)$ and exact auxetic regime $\nu \in (-1, 0)$ where $c_P^2 / c_S^2 \in (1/3 \cdot 4, \text{actually } (0, 4/3))$ with exact bound $c_P^2 > \frac{4}{3} c_S^2$ vs auxetic $0 < c_P^2 / c_S^2 < 4/3$ (check the exact formula $\frac{2(1-\nu)}{1-2\nu}$ for $\nu \to -1^+$ gives $4/3$, wait — for $\nu = -1/2$: $\frac{2(3/2)}{2} = 3/2 > 4/3$! Wait: verify the exact rational derivative $\frac{d}{d\nu}\frac{2(1-\nu)}{1-2\nu} = \frac{2}{(1-2\nu)^2} > 0$, so over $\nu \in (-1, 1/2)$ the strict infimum at $\nu \to -1^+$ is $4/3$! Certify this exact rational monotonicity and strict bound $c_P^2 / c_S^2 > 4/3$ for ALL thermodynamically stable isotropic solids $-1 < \nu < 1/2$!).
2. **Exact-$\mathbb{Q}$ Christoffel Acoustic Tensor, Rayleigh Secular Cubic & Acoustic Energy Balance Certificates:**
   - For rational propagation directions $n \in \mathbb{Q}^3 \setminus \{0\}$ (including Pythagorean unit directions!), certify exact symmetry and strict positive-definiteness (strict hyperbolicity: 3 real positive wave speeds!) of the Christoffel tensor $\Gamma_{ik}(n) = C_{ijkl} n_j n_l$ via exact rational LDL, plus exact longitudinal/transverse eigenvector checks along crystal symmetry axes!
   - Certify exact rational **Rayleigh surface-wave secular cubic** $P(r) = r^3 - 8 r^2 + 8(3 - 2\gamma^2) r - 16(1 - \gamma^2)$ (where $\gamma^2 = c_S^2 / c_P^2 = \frac{1-2\nu}{2(1-\nu)} \in (0, 3/4)$): exact Sturm-sequence proof that $P(r)$ has a **unique real root in $(0, 1)$** (`P(0) < 0, P(1) > 0`), with exact rational dyadic/bisection enclosures tightened to $< 10^{-12}$ (e.g., Poisson solid $\nu = 1/4 \implies \gamma^2 = 1/3 \implies r = 2 - \frac{2}{\sqrt{3}}$ exact algebraic identity!).
   - Certify exact normal-incidence and layered acoustic impedance reflection/transmission energy conservation $|R|^2 + (Z_1/Z_2)|T|^2 = 1$ (including exact quarter-wave impedance matching $Z_m^2 = Z_1 Z_2 \implies R = 0$!).
3. **Floating-Point Failure Contrasts (Near-Incompressible Locking & Stiffness Stability Misclassification):**
   - Construct explicit near-incompressible ($\nu = 1/2 - 10^{-9}$) and anisotropic borderline-Born stiffness tensors where `binary64` Cholesky/eigenvalue checks lose positive-definiteness or misclassify unstable crystals as stable, contrasted against exact-$\mathbb{Q}$ LDL/Sturm certificates.
4. **Bit-Exact C11/SIMD 2D Staggered-Grid Elastodynamic Stress-Velocity Stencil Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact fixed-point (`int32`/`int64`) 2D Virieux staggered-grid P-SV elastodynamic update kernel (velocity + normal/shear stress updates with exact discrete CFL check) in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across multi-step rollouts and varied grid sizes (including non-SIMD-multiple dimensions), and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (Born-violating $\nu = 1/2$ or $\nu = -1$ or unstable cubic $C_{11} < |C_{12}|$, non-hyperbolic indefinite Christoffel witness, energy-violating acoustic scattering forgery, CFL-violating staggered-grid time step).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Born/Christoffel/Rayleigh/locking-drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6G_ACOUSTICS_ELASTODYNAMICS_CERTS_DEC11.md`
