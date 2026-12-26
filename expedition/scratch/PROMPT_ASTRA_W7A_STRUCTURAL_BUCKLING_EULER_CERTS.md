# Brand-New Public Repository Task: `aska-physical/structural-buckling-euler-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7a-structural-buckling-euler-certs`
(target GitHub repo: `aska-physical/structural-buckling-euler-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Structural Mechanics, Euler–Bernoulli Beams, Castigliano/Betti–Maxwell Energy Reciprocity, Euler Column Buckling & Timoshenko Shear-Locking Obstructions**:

1. **Exact-$\mathbb{Q}$ Euler–Bernoulli Beam Bending, Castigliano & Betti–Maxwell Reciprocity Certificates:**
   - Certify exact rational Hermite finite-element stiffness matrices $K_e = \frac{EI}{L^3}\begin{pmatrix}12&6L&-12&6L\\6L&4L^2&-6L&2L^2\\-12&-6L&12&-6L\\6L&2L^2&-6L&4L^2\end{pmatrix}$, global assembled $K u = f$ equilibrium, shear/moment/deflection solutions for Cantilever, Simply-Supported, Fixed-Fixed, and Propped-Cantilever beams under point & uniform loads with exact zero residual over $\mathbb{Q}$.
   - Certify **Betti–Maxwell Reciprocal Work Theorem** ($f_1^\top u_2 = f_2^\top u_1$) and **Castigliano's Strain-Energy Theorem** ($\frac{\partial U}{\partial P_i} = u_i$, $U = \frac{1}{2} u^\top K u = \frac{1}{2} f^\top u$) over $\mathbb{Q}$.
2. **Exact-$\mathbb{Q}$ Euler Column Buckling, Geometric Stiffness & Discrete Rayleigh-Quotient Certificates:**
   - Certify exact rational geometric stiffness matrix $K_G$ and generalized buckling stability certificate $K - \lambda K_G \succ 0$ ($\lambda < \lambda_{\mathrm{cr}}$ via exact LDL$^\top$ inertia!) vs post-buckling instability ($\lambda > \lambda_{\mathrm{cr}}$, negative pivot witness!).
   - Certify exact continuum effective-length ratios $K \in \{2, 1, 1/\sqrt{2}, 1/2\} \implies P_{\mathrm{cr}} \propto 1/K^2$ (`1 : 4 : 8 : 16` exact rational ratio invariance across Free-Fixed, Pinned-Pinned, Fixed-Pinned, Fixed-Fixed columns) and exact algebraic Rayleigh-quotient upper bounds alongside exact Sturm-sequence lower bounds bracketing the true critical buckling load!
3. **Obstruction & Floating-Point Failure Contrasts (Timoshenko Shear Locking & Mechanism Singularities):**
   - Certify the exact **Timoshenko Linear-Element Shear-Locking Obstruction**: explicit rational derivation showing full-integration linear Timoshenko stiffness scales as $O((L/h)^2)$ in the thin-beam limit $h/L \to 0$ (producing orders-of-magnitude under-deflection!) vs selective-reduced-integration exact convergence to Euler–Bernoulli deflection.
   - Certify explicit **Rigid-Body Mechanism Obstruction** (under-constrained beam with exact nullspace rigid translation/rotation vector $v \neq 0, K v = 0$) and `binary32` ill-conditioning drift at high slenderness ratios $L/h \ge 1000$.
4. **Bit-Exact C11/SIMD Banded Beam Stiffness & Rayleigh/Buckling Margin Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point banded beam stiffness-vector product ($K u$, $K_G u$) and exact discrete strain-energy / Rayleigh-quotient numerator-denominator evaluator.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied mesh sizes, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (post-buckling negative pivot, rigid-body mechanism nullspace, Timoshenko shear-locking blowup, broken Betti reciprocity under asymmetric forged stiffness).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, beam/Castigliano/buckling/shear-locking/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7A_STRUCTURAL_BUCKLING_EULER_CERTS_DEC11.md`
