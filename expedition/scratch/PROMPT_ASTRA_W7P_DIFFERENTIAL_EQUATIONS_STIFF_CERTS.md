# Brand-New Public Repository Task: `Foundation-0/differential-equations-stiff-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7p-differential-equations-stiff-certs`
(target GitHub repo: `Foundation-0/differential-equations-stiff-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Stiff ODE Numerical Integration, Exact Padé Rational Stability Functions, A-Stability / L-Stability / B-Stability, Butcher Order Conditions & Dahlquist Barrier Obstructions**:

1. **Exact-$\mathbb{Q}$ Runge–Kutta Butcher Tableau, Order Conditions & Padé Stability-Function Certificates:**
   - Certify exact rational **Butcher Tableaux** $(A, b, c)$ and exact algebraic order conditions ($\sum b_i = 1$, $\sum b_i c_i = 1/2$, $\sum b_i c_i^2 = 1/3$, $\sum b_i a_{ij} c_j = 1/6$, through order 4) across Explicit Euler, Midpoint, Heun, Classical RK4, Implicit Backward Euler, Implicit Midpoint (1-stage Gauss), Trapezoidal (Crank–Nicolson), Radau IIA (2-stage, order 3), and Lobatto IIIC!
   - Certify exact rational **Stability Functions** $R(z) = 1 + z b^\top (I - z A)^{-1} \mathbf{1} = \frac{P(z)}{Q(z)}$ matching the exact Padé approximants to $e^z$ (e.g. $R_{\text{BE}}(z) = \frac{1}{1-z}$, $R_{\text{CN}}(z) = \frac{1 + z/2}{1 - z/2}$, $R_{\text{Radau2}}(z) = \frac{1 + z/3}{1 - 2z/3 + z^2/6}$), with exact polynomial Taylor remainder coefficients!
2. **Exact-$\mathbb{Q}$ A-Stability, L-Stability, Algebraic/B-Stability & Dahlquist Second-Barrier Certificates:**
   - Certify exact **A-Stability** over the entire left half-plane $\operatorname{Re}(z) \le 0$ via the exact algebraic **E-polynomial criterion** $E(y) = |Q(iy)|^2 - |P(iy)|^2 \ge 0$ for all $y \in \mathbb{R}$ (verified by exact nonnegative even-polynomial coefficients / SOS over $\mathbb{Q}$!) plus Hurwitz pole location ($\operatorname{Re}(\text{roots of } Q) > 0$ via Routh–Hurwitz)!
   - Certify exact **L-Stability** ($\deg P < \deg Q \implies \lim_{z \to -\infty} R(z) = 0$) for Backward Euler and Radau IIA, contrasting explicitly with **Trapezoidal / Crank–Nicolson Non-L-Stable Stiff Oscillation** ($R_{\text{CN}}(z) \to -1$ as $z \to -\infty$, producing persistent sign-flipping $(-1)^n$ parasitic ringing on stiff modes!).
   - Certify **Burrage–Butcher Algebraic Stability** ($B = \operatorname{diag}(b) \ge 0$ and $M = B A + A^\top B - b b^\top \succeq 0$ via exact LDL$^\top$!) for Gauss & Radau IIA methods, alongside exact linear multistep **BDF1/BDF2 zero-stability & Dahlquist root condition** vs **BDF7 Zero-Instability Obstruction** (explicit root with $|\zeta| > 1$!).
3. **Obstruction & Floating-Point Stiffness Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **Explicit Euler & RK4 Stiff Stability Blowup** at $z = -100$ ($|R_{\text{Euler}}(-100)| = 99 > 1$, $|R_{\text{RK4}}(-100)| = 40{,}016{,}567/1 > 1$ exploding exponentially in 4 steps while Backward Euler and Radau IIA decay smoothly!), (b) **Crank–Nicolson Parasitic Stiff Ringing** ($z = -1000 \implies R_{\text{CN}}(-1000) = -499/501$ alternating sign without damping!), (c) **BDF7 Root-Condition Violation** proving zero-instability, and (d) **`binary32` Stiff Newton/Linear-Solve Catastrophic Cancellation** when stiffness ratio $\lambda_2 / \lambda_1 = 10^8$ destroys the slow-mode solution!
4. **Bit-Exact C11/SIMD Fixed-Point Linear-System Padé/Radau/BDF2 Batch Stepper & Stability-Margin Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point rational-multiplier stiff-decay propagator (comparing Backward Euler, Crank–Nicolson, and Radau IIA exact rational steps across stiff spectral ensembles) and E-polynomial nonnegativity verifier.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied ensemble sizes and step counts, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Butcher/E-poly/L-stability/BDF7/stiff-blowup highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7P_DIFFERENTIAL_EQUATIONS_STIFF_CERTS_DEC11.md`
