# Brand-New Public Repository Task: `aska-physical/orbital-celestial-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6w-orbital-celestial-certs`
(target GitHub repo: `aska-physical/orbital-celestial-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Celestial Mechanics, Exact Keplerian/Runge–Lenz Invariants, Symplectic Area Preservation & CR3BP Lagrange Equilibrium Stability**:

1. **Exact-$\mathbb{Q}$ Keplerian Conic, Vis-Viva & Laplace–Runge–Lenz Vector Certificates:**
   - Using rational Pythagorean 3D state vectors $(r, v)$ with exact rational radii $\|r\| \in \mathbb{Q}_{>0}$, certify exact rational invariants:
     1. Specific angular momentum $h = r \times v$, vis-viva energy $E = \frac{\|v\|^2}{2} - \frac{\mu}{\|r\|}$, and semi-major axis $a = -\frac{\mu}{2E}$ (for elliptic orbits $E < 0$).
     2. **Laplace–Runge–Lenz (LRL) vector** $A = v \times h - \mu \frac{r}{\|r\|}$, exact orthogonality $A \cdot h = 0$, and exact algebraic eccentricity identity $\|A\|^2 = \mu^2 + 2 E \|h\|^2 = \mu^2 e^2$ across elliptic ($e < 1$), parabolic ($e = 1, E = 0$), and hyperbolic ($e > 1, E > 0$) conic families.
     3. Exact rational Kepler 3rd Law ratio invariance $T_1^2 a_2^3 = T_2^2 a_1^3$ and Hohmann transfer exact rational $\Delta v^2$ energy-budget bounds.
2. **Exact-$\mathbb{Q}$ Symplectic Integrator Jacobian & Non-Symplectic Drift Obstructions:**
   - Certify exact symplectic condition $J^\top \Omega J = \Omega$ and $\det J = 1$ over $\mathbb{Q}$ for Störmer–Verlet / Velocity-Verlet and 2-stage / 4th-order Ruth–Forest–Yoshida rational-coefficient symplectic steps (on polynomial/harmonic and linearized Kepler kicks/drifts).
   - Certify explicit **Explicit-Euler Symplectic Obstruction**: exact $\det J_{\text{Euler}} = 1 + \omega^2 \Delta t^2 > 1$ proving monotonic phase-space area expansion and secular energy blowup, contrasting directly with Störmer–Verlet bounded shadow-Hamiltonian energy oscillation.
3. **Exact-$\mathbb{Q}$ CR3BP Jacobi Constant & Gascheau–Routh $L_4/L_5$ Stability Boundary:**
   - Certify exact rational CR3BP Jacobi integral conservation on exact rotating-frame equilibria and exact triangular equilateral $L_4/L_5$ force balance, plus the exact algebraic Gascheau–Routh stability discriminant $1 - 27\mu(1 - \mu) > 0$ with exact rational witnesses strictly below (stable, e.g. Earth–Moon / Sun–Jupiter rational proxies) and strictly above (unstable, $\mu = 1/20, 1/10$) the critical mass-ratio boundary $\mu_R = \frac{1}{2}(1 - \sqrt{23/27})$.
4. **Bit-Exact C11/SIMD Symplectic Störmer–Verlet & Antisymmetric Pairwise-Force Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact fixed-point integer Störmer–Verlet / leapfrog symplectic propagator (harmonic lattice + pairwise central-force antisymmetric $F_{ij} + F_{ji} \equiv 0$) conserving total linear momentum to **0 bits** across thousands of steps.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle, plus throughput/speedup benchmark vs scalar C and Python.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (Explicit-Euler $\det J > 1$ area blowup, forged LRL vector violating $\|A\|^2 = \mu^2 + 2E\|h\|^2$, Gascheau–Routh unstable $\mu > \mu_R$ mass ratio, asymmetric pairwise force breaking momentum conservation).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, LRL/symplectic/Gascheau-Routh/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6W_ORBITAL_CELESTIAL_CERTS_DEC11.md`
