# Brand-New Public Repository Task: `Foundation-0/spectral-pde-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6d-spectral-pde-certs`
(target GitHub repo: `Foundation-0/spectral-pde-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **discrete Sturm–Liouville operators, finite-difference/spectral PDE stability (von Neumann / CFL / Lax–Richtmyer), energy-conserving symplectic & Crank–Nicolson integrators, and discrete maximum principles**:
1. **Exact-$\mathbb{Q}$ Discrete Sturm–Liouville & Energy-Conservation Certificates:**
   - Certify exact self-adjointness, discrete Green-by-parts summation-by-parts (SBP), strict positive-definiteness (exact rational LDL/Cholesky minors $d_i > 0$), and Rayleigh–Ritz / Gershgorin / Sturm-sequence eigenvalue enclosures for discrete 1D/2D Dirichlet, Neumann, and periodic Laplacians and variable-coefficient Sturm–Liouville operators $-\nabla_h \cdot (a \nabla_h u) + q u$.
   - Certify exact **discrete maximum principle (M-matrix)** conditions (non-positive off-diagonals, strictly positive row-sum / inverse $A^{-1} \ge 0$ verified via exact rational inverse $A A^{-1} = I$ with every entry $\ge 0$!) and explicit **non-M-matrix violation witnesses** (high-Péclet centered advection-diffusion oscillations where $A^{-1}$ has strictly negative entries!).
2. **Exact-$\mathbb{Q}$ CFL / von Neumann Stability & Unitary/Symplectic Time-Stepping Certificates:**
   - Certify exact amplification-factor rational bounds $|g(\theta)|^2 \le 1$ (via exact rational SOS / Chebyshev-polynomial positivity certificates over $s = \sin^2(\theta/2) \in [0, 1]$!) for:
     - 1D/2D explicit FTCS heat equation ($\nu = \alpha \Delta t / \Delta x^2 \le 1/(2d)$ exact threshold vs explicit unstable mode $|g(\pi)| > 1$ at $\nu = 1/(2d) + 1/1000$!).
     - Lax–Friedrichs, upwind advection, and leapfrog wave equation exact CFL threshold $|c \Delta t / \Delta x| \le 1$.
     - **Crank–Nicolson & Cayley Schrödinger Unitarity:** For $U = (I - \tfrac{i\Delta t}{2} H)^{-1} (I + \tfrac{i\Delta t}{2} H)$ over $\mathbb{Q}(i)$, certify exact $U^* U = I$ and exact discrete $L^2$-norm conservation $\|u^{n}\|_2^2 = \|u^0\|_2^2$ over `100+` exact rational steps!
     - **Störmer–Verlet / Symplectic Wave-Equation Shadow Hamiltonian:** Certify exact discrete modified-energy preservation for harmonic/linear wave stencils vs explicit Euler exponential energy blowup witness!
3. **Floating-Point Failure Contrasts (Catastrophic Boundary Instability & Energy Drift):**
   - Construct explicit borderline-CFL / high-condition-number / long-horizon Crank–Nicolson & discrete-Laplacian inversion systems where `binary64` exhibits spurious amplification, non-unitary norm drift, or wrong positivity sign while the exact-$\mathbb{Q}$ certificate recovers exact stability/unitarity.
4. **Bit-Exact C11/SIMD Discrete 2D 5-Point / 9-Point Laplacian & Advection-Diffusion Stencil Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact fixed-point (`int32`/`int64`) 2D discrete Laplacian / Helmholtz / heat-step stencil kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied grid sizes (including non-SIMD-multiple dimensions and multi-step rollouts), and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (CFL-violating FTCS/upwind unstable mode, high-Péclet centered scheme violating discrete maximum principle with negative $A^{-1}_{ij}$, explicit Euler energy growth witness, non-unitary forged Crank–Nicolson operator).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Sturm-Liouville/CFL/CN-unitarity/M-matrix/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6D_SPECTRAL_PDE_CERTS_DEC11.md`
