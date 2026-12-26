# Brand-New Public Repository Task: `Foundation-0/dynamical-chaos-lyapunov-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7m-dynamical-chaos-lyapunov-certs`
(target GitHub repo: `Foundation-0/dynamical-chaos-lyapunov-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Discrete Dynamical Systems, Exact Period-Doubling & Sharkovsky Orbits, Arnold's Cat Map Hyperbolic Torus Automorphisms, Topological Conjugacy & Floating-Point Orbit-Collapse Obstructions**:

1. **Exact-$\mathbb{Q}$ Logistic, Tent & Dyadic Bernoulli Shift Conjugacy Certificates:**
   - Certify exact rational fixed points, 2-cycles, and period-doubling bifurcation stability thresholds ($r = 1, 3, 1+\sqrt{6}$ bracketed over $\mathbb{Q}$) of the logistic map $x_{n+1} = r x_n (1 - x_n)$ and exact rational superstable/periodic orbits on the piecewise-linear tent map $T(x) = \min(2x, 2 - 2x)$ and Bernoulli doubling map $D(x) = 2x \bmod 1$ (certifying exact rational periodic points $p/(2^k - 1)$ with exact period $k$ and exact instability multiplier $2^k$!).
   - Certify **Sharkovsky Period-3 Witness** on the tent map (explicit rational 3-cycle $2/7 \to 4/7 \to 6/7 \to 2/7$ and $2/9 \to 4/9 \to 8/9 \to 2/9$ alongside certified orbits of periods $1, 2, 4, 5, 6, 7, 8$!) and exact algebraic **Ulam–von Neumann Topological Conjugacy** at $r = 4$ ($h(y) = \sin^2(\frac{\pi}{2} y)$ verified via exact rational Chebyshev polynomial recursion $L_4(x) = 4x(1-x) \iff T_2(1-2x) = 1 - 2 L_4(x)$ over $\mathbb{Q}$!).
2. **Exact-$\mathbb{Z}$ Arnold's Cat Map ($SL(2,\mathbb{Z})$) Area Preservation, Poincaré Recurrence & Hyperbolic Splitting Certificates:**
   - Certify exact symplectic/area-preserving torus automorphism $A = \begin{pmatrix}2&1\\1&1\end{pmatrix} \in SL(2,\mathbb{Z})$ ($\det A = 1$, exact inverse $A^{-1} = \begin{pmatrix}1&-1\\-1&2\end{pmatrix}$): exact **Pisano-Mod-$N$ Poincaré Recurrence Periods** on $\mathbb{Z}_N^2$ (exact $A^{P(N)} \equiv I \pmod N$ across $N \in \{2..64\}$!), exact golden-ratio hyperbolic eigenvalue identity $\lambda_1 \lambda_2 = 1, \lambda_1 + \lambda_2 = 3$ (certifying exact Lyapunov exponent sum $\ln \lambda_1 + \ln \lambda_2 = 0$!), and exact Baker's map measure-preserving partition bijection!
3. **Obstruction & Floating-Point Chaos-Collapse Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **Dyadic Bernoulli `binary64` Catastrophic Collapse to Zero** (after just `53` iterations of $x \mapsto 2x \bmod 1$, ANY IEEE `binary64` representation of the exact period-3 rational $x_0 = 1/7$ collapses identically to `0.0` forever, whereas exact $\mathbb{Q}$ preserves the 3-cycle $1/7 \to 2/7 \to 4/7 \to 1/7$ for `10,000+` steps!), (b) **Logistic $r=4$ `binary32`/`binary64` Reordering Divergence** ($4x(1-x)$ vs $4x - 4x^2$ diverging to $O(1)$ error within ~40 steps despite algebraic identity over $\mathbb{Q}$!), (c) forged non-area-preserving torus map $\det A \neq \pm 1$ failing invertibility on $\mathbb{Z}_N^2$, and (d) false period claim failing minimal-period divisor check.
4. **Bit-Exact C11/SIMD Modular Arnold Cat Map & Exact Symbolic-Shift Trajectory Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact modular $SL(2,\mathbb{Z})$ Arnold Cat Map batch stepper (`(x, y) mod N`) and exact rational-denominator modular Bernoulli/tent symbolic-itinerary generator (`p_n = (2 p_{n-1}) mod q`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` oracle across thousands of steps and grid sizes, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Sharkovsky/Ulam-Chebyshev/Arnold-Cat/binary64-collapse highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7M_DYNAMICAL_CHAOS_LYAPUNOV_CERTS_DEC11.md`
