# Brand-New Public Repository Task: `Foundation-0/linear-programming-simplex-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7r-linear-programming-simplex-certs`
(target GitHub repo: `Foundation-0/linear-programming-simplex-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Linear Programming Strong Duality, Farkas & Unboundedness Rays, Complementary Slackness, Total Unimodularity (Hoffman–Kruskal) & Beale-Cycling / Floating-Point Feasibility Obstructions**:

1. **Exact-$\mathbb{Q}$ Strong Duality, Complementary Slackness & Trichotomy Certificates:**
   - Certify the complete **LP Fundamental Trichotomy** over exact $\mathbb{Q}$ for $\max \{c^\top x : A x \le b, x \ge 0\}$ with zero tolerance:
     1. **Optimal Primal–Dual Pair:** explicit $(x^*, y^*)$ satisfying $A x^* \le b, x^* \ge 0, A^\top y^* \ge c, y^* \ge 0$, zero duality gap $c^\top x^* = b^\top y^*$, AND exact complementary slackness $(b - A x^*)_i y^*_i = 0$ and $(A^\top y^* - c)_j x^*_j = 0$!
     2. **Primal Infeasibility (Farkas Certificate):** explicit ray $y \ge 0$ satisfying $A^\top y \ge 0$ and $b^\top y < 0$ proving no feasible $x \ge 0$ exists!
     3. **Primal Unboundedness (Recession-Ray Certificate):** explicit feasible $x_0$ plus recession direction $d \ge 0$ with $A d \le 0$ and $c^\top d > 0$ proving objective $\to +\infty$!
2. **Exact-$\mathbb{Q}$ Total Unimodularity (TU), Bland's Anti-Cycling & Klee–Minty Cube Certificates:**
   - Certify **Hoffman–Kruskal Total Unimodularity** on incidence / network / interval matrices (every square submatrix has $\det \in \{-1, 0, +1\}$, verifying all basic feasible vertices are exact integers!), paired with an explicit **Non-TU Fractional Vertex Obstruction** (odd-cycle / Petersen-type constraint yielding strict rational fractional optimum $1/2$!).
   - Certify **Beale's Classic 1955 Degenerate Cycling Tableau**: prove explicitly that Dantzig's most-negative-reduced-cost pivot rule enters an infinite period-6 cycle at objective `0` on Beale's exact rational LP, whereas **Bland's Smallest-Index Rule** exits degeneracy and reaches the exact global optimum in finite steps!
   - Certify exact **Klee–Minty Cube** vertex-path witness (exact $2^d$ vertices visited by Dantzig's rule in $d = 3, 4, 5$).
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **Ill-Conditioned Hilbert/Scaled-Constraint `binary32`/`binary64` False-Feasibility / Basis-Collapse Witness** where a floating-point LP solver accepts an infeasible primal point or reports finite optimum on an unbounded ray, (b) **Forged Complementary Slackness Witness** where $x, y$ are feasible yet $c^\top x < b^\top y$ (strict positive duality gap!), (c) **Beale Cycling Infinite-Loop Witness**, and (d) forged Farkas ray with $b^\top y \ge 0$ or violated sign constraint.
4. **Bit-Exact C11/SIMD Exact Integer/Fixed-Point Dual-Slack, Feasibility & Tableau-Pivot Verifier Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` fixed-point primal/dual constraint residual ($b - Ax$, $A^\top y - c$), complementary-slackness dot product, and integer fraction-free (Bareiss-style) simplex tableau row-pivot verifier.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied LP dimensions, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, trichotomy/TU/Beale-cycling/Klee-Minty/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7R_LINEAR_PROGRAMMING_SIMPLEX_CERTS_DEC11.md`
