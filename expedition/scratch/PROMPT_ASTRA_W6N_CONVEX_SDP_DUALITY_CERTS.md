# Brand-New Public Repository Task: `Foundation-0/convex-sdp-duality-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6n-convex-sdp-duality-certs`
(target GitHub repo: `Foundation-0/convex-sdp-duality-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **semidefinite programming (SDP) primal-dual optimality, Slater-condition failure & nonzero duality gap obstructions, Goemans–Williamson Max-Cut & Lovász-theta SDP certificates, and exact Sum-of-Squares (SOS) vs Motzkin non-SOS separations**:
1. **Exact-$\mathbb{Q}$ SDP Primal-Dual Zero-Gap & Slater-Failure Obstruction Certificates:**
   - Certify exact primal-dual SDP optimality ($\langle C, X \rangle = b^\top y$, primal feasibility $\mathcal{A}(X) = b$, $X \succeq 0$, dual slack $S = C - \mathcal{A}^*(y) \succeq 0$, complementary slackness $X S = 0$) where PSD-ness is certified via **exact rational $L D L^\top$ decompositions with $d_i \ge 0$ in `Fraction`** (zero floating point!).
   - Certify famous **exact rational SDP pathologies (where Slater's condition fails!)**:
     1. **Nonzero finite duality gap SDP:** explicit $3\times 3$ SDP instance (Vandenberghe–Boyd / Ramana-style!) where primal optimum strictly differs from dual optimum ($p^* = 1 > 0 = d^*$) with exact algebraic feasibility proofs of both bounds!
     2. **Unattained primal infimum SDP:** explicit $2\times 2$ SDP ($\min x_{11}$ subject to $\begin{pmatrix} x_{11} & 1 \\ 1 & x_{22} \end{pmatrix} \succeq 0$) certifying infimum $0$ is approached by $x_{11} = 1/k, x_{22} = k$ yet **strictly unattained** ($x_{11} = 0$ forces principal minor $-1 < 0$!).
     3. **Ramana / Facial-Reduction exact certificate** restoring zero gap on a non-Slater instance!
2. **Exact-$\mathbb{Q}$ Combinatorial SDP Relaxations (Goemans–Williamson Max-Cut & Lovász Theta):**
   - Certify exact rational primal-dual Goemans–Williamson Max-Cut SDPs on $C_3$, $C_5$ (exact value $\frac{5(5+\sqrt{5})}{8}$ rational quadratic-field witness & exact dual eigenvalue bound!), $K_4$, $K_{3,3}$, Petersen graph, and exact integrality-gap witnesses (where SDP optimum strictly exceeds integer Max-Cut!).
   - Certify exact rational **Lovász Sandwich Theorem** ($\alpha(G) \le \vartheta(G) \le \chi(\overline{G})$) primal-dual SDP witnesses on $C_5$ ($\alpha = 2 < \vartheta = \sqrt{5} < \chi(\overline{C_5}) = 3$, certified over $\mathbb{Q}(\sqrt{5})$ / exact rational Gram + dual!), Petersen graph ($\alpha = 4 = \vartheta < \chi(\overline{P}) = 5$), and odd holes!
3. **Exact-$\mathbb{Q}$ SOS Gram-Matrix Positivity & Motzkin Non-SOS Separation Certificates:**
   - Certify exact rational SOS decompositions $p(x) = v(x)^\top Q v(x)$ with $Q = L D L^\top \succeq 0$ over $\mathbb{Q}$ (univariate quartics/sextics, bivariate/trivariate quartics, Hilbert $n=3, d=4$!).
   - Certify the **Motzkin polynomial** $M(x, y) = x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1$:
     1. **Exact non-negativity proof** via AM-GM / exact rational-multiplier SOS certificate $(x^2 + y^2) M(x, y) = \sum c_i q_i(x, y)^2$ (exact Artin / Hilbert 17th Problem rational SOS certificate!), AND
     2. **Exact non-SOS obstruction proof** certifying why NO PSD Gram matrix $Q \succeq 0$ in the Newton-polytope monomial basis $\{1, x y, x^2 y, x y^2\}$ can represent $M(x, y)$ (exact diagonal-zero forcing $Q_{xy, xy} \ge 0$ vs $-3$ coefficient contradiction — `0` residual exact proof!).
4. **Floating-Point Failure Contrasts & Bit-Exact C11/SIMD Exact Integer/Q-Format PSD-Cone & Complementary-Slackness Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Construct explicit borderline-PSD and ill-conditioned SDP instances where `binary64` Cholesky/eigenvalue solvers falsely accept an indefinite matrix (negative minor $-10^{-14}$) or violate complementary slackness, contrasted against exact-$\mathbb{Q}$ $L D L^\top$.
   - Implement an exact `int64` / `__int128` batch symmetric-matrix congruence, trace inner-product $\langle C, X \rangle$, and Bareiss/Sylvester leading-principal-minor PSD screener in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle, and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/CVXPY/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (indefinite fake PSD factor, nonzero complementary slackness $X S \neq 0$, forged zero-gap claim on Slater-failure nonzero-gap SDP, forged SOS Gram for Motzkin polynomial).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Slater-gap/Goemans-Williamson/Lovasz/Motzkin-non-SOS/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6N_CONVEX_SDP_DUALITY_CERTS_DEC11.md`
