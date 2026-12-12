# Brand-New Public Repository Task: `aska-physical/fluid-vortex-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6b-fluid-vortex-certs`
(target GitHub repo: `aska-physical/fluid-vortex-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **incompressible vortex dynamics, discrete Helmholtz–Hodge fluid kinematics, potential-flow lift, and hydrodynamic stability**:
1. **Exact-$\mathbb{Q}$ Point-Vortex Hamiltonian Invariants & 3-Vortex Collapse Certificates:**
   - Certify exact conservation invariants for planar $N$-vortex configurations with rational circulations $\Gamma_i \in \mathbb{Q}$ and rational positions $(x_i, y_i) \in \mathbb{Q}^2$: total circulation $\Gamma = \sum \Gamma_i$, linear impulse $(P_x, P_y) = (\sum \Gamma_i y_i, -\sum \Gamma_i x_i)$, angular impulse $I = \sum \Gamma_i (x_i^2 + y_i^2)$, and exact pairwise distance-squared invariants.
   - Certify exact **self-similar 3-vortex collapse criteria** (Aref / Novikov–Sedov exact rational algebraic conditions: harmonic-sum $\sum_{i<j} \Gamma_i \Gamma_j = 0$, zero-virial $\sum_{i<j} \Gamma_i \Gamma_j r_{ij}^2 = 0$, and non-collinear signed-area $\Delta \neq 0$ certifying finite-time collapse vs non-collapsing controls!).
   - Certify Thomson regular $N$-vortex polygon equilibrium & exact linear stability threshold ($N \le 6$ stable, $N = 7$ marginal, $N \ge 8$ unstable via exact rational stability eigenvalues!).
2. **Exact-$\mathbb{Q}$ Discrete MAC-Grid Helmholtz–Hodge Decomposition & Circulation Certificates:**
   - On staggered 2D MAC grids, certify exact discrete incompressibility ($\nabla_h \cdot u = 0$), exact discrete Helmholtz–Hodge orthogonal splitting $u = \nabla_h \phi + \nabla_h^\perp \psi + h$ with exact rational inner-product orthogonality $\langle \nabla_h \phi, \nabla_h^\perp \psi \rangle = 0$ and exact discrete Stokes/Kelvin circulation $\oint_{\partial \Omega} u \cdot dl = \iint_\Omega \omega \, dA$ over $\mathbb{Q}$.
3. **Exact-$\mathbb{Q}$ Potential-Flow Milne–Thomson / Kutta–Joukowski & Channel-Flow Stability Certificates:**
   - Exact rational verification of planar cylinder/doublet potential flow boundary tangency ($u \cdot n = 0$ at rational Pythagorean boundary points!), exact Kutta–Joukowski circulation-lift identity, exact Hagen–Poiseuille / plane-Poiseuille velocity-profile PDE & wall-shear-stress balance, plus Rayleigh inflection-point ($U''(y_c) = 0$) necessary-condition certificates and exact non-inflectional stability controls.
   - **Floating-Point Failure Contrasts:** Construct explicit ill-conditioned / near-cancelation vortex-impulse and discrete-Poisson/Hodge systems where `binary64` loses divergence-free exactness or reverses collapse-virial sign, while exact-$\mathbb{Q}$ recovers the true invariant.
4. **Bit-Exact C11/SIMD Discrete Staggered-Grid Divergence / Curl / Biot–Savart Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact fixed-point (`int32`/`int64`) 2D discrete vorticity/divergence/circulation stencil and pairwise integer-scaled vortex interaction kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied grid sizes (including non-SIMD-multiple dimensions), and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-collapsing 3-vortex triple violating virial/harmonic condition, non-orthogonal fake Hodge split, unstable $N=8$ Thomson polygon witness, compressible nonzero-divergence velocity field).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, collapse/Thomson/Hodge/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6B_FLUID_VORTEX_CERTS_DEC11.md`
