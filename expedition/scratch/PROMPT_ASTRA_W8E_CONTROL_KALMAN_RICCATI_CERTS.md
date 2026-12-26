# Build & Self-Publish `aska-physical/control-kalman-riccati-certs` (Exact Discrete Kalman Filter, Joseph-Form Covariance PSD Preservation, DARE/LQR & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/control-kalman-riccati-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/control-kalman-riccati-certs`.

## Mathematical & Physical Core (Zero-Shared-Code Exact Rational Certificates + Floating-Point Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and floating-point obstructions for **discrete-time Kalman filtering, Riccati equations, and linear-quadratic control**:
1. **Exact Kalman Update Equivalence & Joseph-Form PSD Guarantee:**
   - Given exact rational prior covariance $P \succ 0$, measurement matrix $H$, and measurement noise $R \succ 0$, compute the exact innovation covariance $S = H P H^\top + R$, optimal Kalman gain $K = P H^\top S^{-1}$, and certify exact algebraic equality in $\mathbb{Q}$ between:
     - Standard form: $P^+_{\mathrm{std}} = (I - K H) P$,
     - Symmetric subtraction form: $P^+_{\mathrm{sub}} = P - P H^\top S^{-1} H P$,
     - **Joseph stabilized form**: $P^+_{\mathrm{Jos}} = (I - K H) P (I - K H)^\top + K R K^\top$,
     - **Information-matrix (precision) update**: $(P^+)^{-1} = P^{-1} + H^\top R^{-1} H$ (Woodbury matrix identity verified with exact `0` residual!).
   - Certify Sylvester's criterion (all leading principal minors strictly positive in exact $\mathbb{Q}$) proving $P^+ \succ 0$ and exact **trace/Loewner decrease** $0 \prec P^+ \preceq P$ (`P - P^+` PSD!).
   - Certify exact **suboptimality / orthogonality principle**: for ANY perturbed gain $K' = K + \Delta K$, prove exact algebraic identity
     $$P^+_{\mathrm{Jos}}(K') - P^+_{\mathrm{Jos}}(K) = \Delta K\, S\, (\Delta K)^\top \succeq 0$$
     with strict trace increase whenever $\Delta K \neq 0$!
2. **Exact Binary32 / Binary64 Naive $(I - KH)P$ Asymmetry & Negative-Eigenvalue Obstruction:**
   - Construct ill-conditioned high-precision-sensor witnesses ($R \ll H P H^\top$, e.g. $R = 10^{-8}$ or $10^{-12}$) where IEEE-754 binary32 and binary64 evaluation of naive $(I - K H) P$ loses symmetry ($P^+_{ij} \neq P^+_{ji}$) and/or develops **strictly negative diagonal / negative determinant (indefinite covariance!)**, whereas exact $\mathbb{Q}$ and Joseph-form evaluation remain strictly symmetric positive definite!
3. **Exact Discrete Algebraic Riccati Equation (DARE), Controllability/Observability & LQR Bellman Certificates:**
   - Certify exact rational fixed points of the DARE $P = Q + A^\top P A - A^\top P B (R + B^\top P B)^{-1} B^\top P A$ for $2\times 2$ and $3\times 3$ mechanical/oscillator/double-integrator plants, exact closed-loop Schur stability ($|\lambda(A - B K)| < 1$ via Jury/bilinear Routh–Hurwitz cleared-denominator criteria!), and exact **Kalman rank condition** ($\operatorname{rank}[B, AB, \dots, A^{n-1}B] = n$) vs exact **uncontrollable / unobservable rank-drop obstructions** where stabilizing feedback fails to exist!
4. **Exact Rauch–Tung–Striebel (RTS) Smoother Variance Reduction:**
   - Certify exact rational RTS backward smoothing across multi-step trajectories, proving $0 \prec P_{k|N} \preceq P_{k|k} \preceq P_{k|k-1}$ at every step (`P_{k|k} - P_{k|N}` PSD in exact $\mathbb{Q}$!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` cleared-denominator batched Joseph-form covariance update $M P M^\top + K R K^\top$ and batched quadratic-form / bilinear prediction $A P A^\top + Q$ across 2×2 / 4×4 state-space filters (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched innovation residual & observability Gramian accumulation (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/control-kalman-riccati-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/control-kalman-riccati-certs` (`gh repo create aska-physical/control-kalman-riccati-certs --public --description "Exact rational, Joseph-form PSD, DARE, and AVX-512F certificates for discrete Kalman filtering and LQR control"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8E_CONTROL_KALMAN_RICCATI_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
