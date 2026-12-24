# Brand-New Public Repository Task: `aska-physical/heat-diffusion-cranknicolson-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7s-heat-diffusion-cranknicolson-certs`
(target GitHub repo: `aska-physical/heat-diffusion-cranknicolson-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Parabolic Heat & Diffusion PDEs, Discrete Maximum Principle, Parabolic CFL $r \le 1/2$ Stability, Unconditional Backward-Euler / Crank–Nicolson $L^2$-Dissipation, Neumann Mass Conservation & Crank–Nicolson Positivity-Violation Obstructions**:

1. **Exact-$\mathbb{Q}$ 1D/2D FTCS Parabolic CFL, Discrete Maximum Principle & Neumann Mass-Conservation Certificates:**
   - Certify exact rational **FTCS (Forward-Time Centered-Space)** updates $u_j^{n+1} = r u_{j-1}^n + (1 - 2r) u_j^n + r u_{j+1}^n$ (and 2D 5-point stencil $r_x + r_y \le 1/2$!):
     1. Under $0 \le r \le 1/2$ (1D) and $r_x + r_y \le 1/2$ (2D), certify the **Exact Discrete Maximum & Minimum Principle** ($\min_j u_j^0 \le u_j^n \le \max_j u_j^0$ at every step!), exact **Monotone $L^2$ Energy Dissipation** ($\|u^{n+1}\|_2^2 \le \|u^n\|_2^2$), and exact **Total Thermal Mass Conservation** ($\sum_j u_j^n \equiv \sum_j u_j^0$ with zero residual over $\mathbb{Q}$ under periodic or discrete Neumann boundary conditions!).
     2. Certify exact **Discrete Eigenmode Amplification Factors** $G_{\text{FTCS}}(\theta) = 1 - 4 r \sin^2(\theta/2)$ on exact rational grid modes ($\theta \in \{0, \pi/2, \pi\}$ giving $\sin^2 \in \{0, 1/2, 1\}$!).
2. **Exact-$\mathbb{Q}$ Implicit Backward-Euler & Crank–Nicolson Tridiagonal M-Matrix / Unconditional $L^2$-Stability Certificates:**
   - Certify exact rational tridiagonal linear solves $(I + r L) u^{n+1} = u^n$ (Backward Euler) and $(I + \frac{r}{2} L) u^{n+1} = (I - \frac{r}{2} L) u^n$ (Crank–Nicolson) via exact fraction-free / rational Thomas algorithm with zero residual over $\mathbb{Q}$!
   - Certify that Backward Euler's $(I + r L)$ is a **strictly diagonally dominant M-matrix** preserving positivity ($u^0 \ge 0 \implies u^n \ge 0$) and the Discrete Maximum Principle for **arbitrary** $r > 0$ (even $r = 100$!), AND certify Crank–Nicolson's unconditional $L^2$ energy contraction $\|u^{n+1}\|_2^2 \le \|u^n\|_2^2$ for ALL $r > 0$ via exact rational amplification factor $|G_{\text{CN}}| = \left|\frac{1 - 2r\sin^2(\theta/2)}{1 + 2r\sin^2(\theta/2)}\right| \le 1$!
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **FTCS Parabolic CFL Blowup** at $r = 3/5 > 1/2$ (highest-frequency mode amplification $G = 1 - 4(3/5) = -7/5$, exploding exponentially in 12 steps and violating both positivity and max principle!), (b) **Crank–Nicolson Positivity / Maximum-Principle Violation Obstruction** (even though Crank–Nicolson is unconditionally $L^2$-stable, at $r = 2 > 1$ a nonnegative impulse develops strictly **negative temperatures** $u_j^1 < 0$ — proving $L^2$ stability does NOT imply positivity!), (c) **Boundary-Flux Leak Obstruction** (broken Neumann ghost weight losing thermal mass!), and (d) **`binary32` Long-Horizon Mass Drift** breaking $\sum u_j^n = \sum u_j^0$ across thousands of steps vs bit-exact integer conservation!
4. **Bit-Exact C11/SIMD Fixed-Point 1D/2D Diffusion Stencil Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point dyadic-CFL ($r = 1/4, 1/8$) 1D & 2D heat-diffusion stepper conserving discrete total mass to **0 bits** and preserving discrete min/max bounds across thousands of steps.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied grid sizes and step counts, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses for every failure class above.
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, FTCS/CFL/Backward-Euler/CN-negativity/mass-conservation highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7S_HEAT_DIFFUSION_CRANKNICOLSON_CERTS_DEC11.md`
