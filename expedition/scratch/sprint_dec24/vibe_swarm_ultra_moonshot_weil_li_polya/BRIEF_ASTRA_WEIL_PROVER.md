# Role: `astra-weil-prover` (Frontier Analytic Number Theory & Spectral Positivity Prover — `gpt-6.3-astra --thinking ultra`)
Workspace: current directory. DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python only (zero bare `assert`s, zero floats in exact claims).

## GRAND CHALLENGE #9: Exact Finite-Rank Weil Positivity, Li-Coefficient & Pólya–Schur / Turán Spectral Obstruction Theory!
This mission uniquely leverages `gpt-6.3-astra --thinking ultra` on exact algebraic/spectral positivity criteria underlying the Riemann Hypothesis, function-field zeta functions over $\mathbb{F}_q$, and non-normal spectral stability!

### Three Rigorous Frontier Theorems to Prove (EXACT FINITE ALGEBRA — ZERO HEURISTIC FLOATS!)
1. **THEOREM 1 (Exact Finite-Field Weil Positivity & Li-Coefficient Rationality / Sharp Off-Line Failure Threshold):**
   - For explicit smooth projective curves $C / \mathbb{F}_q$ (elliptic curves over $\mathbb{F}_p$ with $|a_p| \le 2\sqrt{p}$, genus-2 hyperelliptic curves, and exact Frobenius polynomials $P(T) = \prod_{j=1}^{2g}(1 - \alpha_j T) \in \mathbb{Z}[T]$), derive the **EXACT RATIONAL LI COEFFICIENTS** $\lambda_n(P) = \sum_{j=1}^{2g} \big(1 - (1 - 1/\rho_j)^n\big)$ (via exact Newton power-sum recurrences in $\mathbb{Q}$!) and the exact **Finite-Rank Weil–Toeplitz / Hankel Positivity Matrix** $W_N(P)$!
   - Prove rigorously:
     (a) When all reciprocal roots lie on $|\alpha_j| = \sqrt{q}$ (Weil RH), $\lambda_n(P) \ge 0$ for all $n \ge 1$ and the exact hermitian Weil form is positive semidefinite with explicit exact rational lower bounds;
     (b) **EXACT SHARP OFF-LINE OBSTRUCTION:** When ANY reciprocal pair splits off the critical circle ($|\alpha_1| = \sqrt{q}\,e^{\delta}$, $|\alpha_2| = \sqrt{q}\,e^{-\delta}$, $\delta > 0$, preserving the functional equation!), compute the **EXACT FIRST NEGATIVE LI INDEX** $n^*(\delta, \theta)$ and **EXACT MINIMAL NEGATIVE PRINCIPAL MINOR** of $W_N$ (comparing with a non-normal Sylvester-ratchet destabilization criterion!) — verified with exact `Fraction` witnesses over explicit rational-radius perturbations!
2. **THEOREM 2 (Exact Jensen Polynomial / Turán Hyperbolicity & Pólya–Schur Multiplier Sharpness):**
   - For exact finite Taylor sequences $(a_k)_{k=0}^D \subset \mathbb{Q}_{>0}$ (including exact rational Bernoulli/zeta-moment proxies & finite Euler-product Dirichlet polynomials!), define the Jensen polynomials $J^{d,n}(X) = \sum_{j=0}^d \binom{d}{j} a_{n+j} X^j \in \mathbb{Q}[X]$.
   - Prove an exact **Sturm / Hermite–Sylvester Exact Hyperbolicity & Barrier Theorem**: characterize precisely when $J^{d,n}$ is hyperbolic (all real roots, verified via exact rational Hermite/Bezoutiant quadratic-form principal minors — ZERO floating-point root finding!), construct an explicit **exact rational sequence passing ALL degree-2 Turán inequalities ($a_k^2 \ge a_{k-1}a_{k+1}$) AND passing degree-3 Jensen hyperbolicity while FAILING degree-4 Jensen hyperbolicity** (sharp separation between finite-degree tests!), and prove the exact perturbation radius before hyperbolicity breaks!
3. **THEOREM 3 (Finite Euler-Product Truncation vs Global $\zeta(s)$ — Exact `NO_FORCED_LINK` Horizon!):**
   - Prove explicitly with exact rational arithmetic that finite Euler products $P_X(s) = \prod_{p \le X} (1 - p^{-s})^{-1}$ satisfy exact finite algebraic identities yet **FAIL** the global functional equation and have strictly different positivity behavior from completed $\xi(s)$ — marking with razor precision the exact `NO_FORCED_LINK` boundary separating finite-rank / function-field Weil positivity from the global Riemann Hypothesis over $\mathbb{Q}$!

### Deliverables (in CWD, PR-ready)
- `WEIL_LI_POLYA_SPECTRAL_OBSTRUCTIONS.md` (complete self-contained proofs of Theorems 1–3, exact rational Li/Hankel/Hermite formulas, sharp off-line & degree-4 separation counterexamples, strict `NO_FORCED_LINK` horizon)
- `RECURSIVE_WHY_PEEL_WEIL_LI_POLYA.md` (mandatory T1–T4 false-bedrock sieve)
- `verify_weil_li_polya.py` (standalone stdlib exact `int`/`Fraction`, zero bare `assert`s, zero floats in exact claims, exact Newton-power-sum Li recurrence, exact Hermite/Sylvester minor hyperbolicity checker, sharp degree-3-pass / degree-4-fail witness, matched negative controls, 3-mode byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`)
- `SHA256SUMS.txt` (`sha256sum -c` PASS) + `WEIL_LI_POLYA_RECEIPT.md` (`<= 20L`).
Ping-pong relentlessly with `@astra-weil-adversary`, fix every flaw, freeze `SHA256SUMS.txt`, and post `[FINAL_SEAL]`!
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
