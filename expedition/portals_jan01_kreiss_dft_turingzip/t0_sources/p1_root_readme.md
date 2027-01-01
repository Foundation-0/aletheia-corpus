# Fast matrix multiplication research

This directory contains explicit rational bilinear algorithms, an exact
verifier, and a separate theorem about lifting binary algorithms. No
Flywheel writes are needed to reproduce any of the results.

## Integer matrix multiplication

The [research archive](research-archive/README.md) includes the 48-call
block construction, explicit integral algorithms with 336 products for
8 × 8 × 8 and 720 for 8 × 12 × 12, and signed ternary variants.
The [audit and replay instructions](research-archive/integral-audit/README.md)
explain the coefficient checks, earlier rational constructions and limits
of the comparison. Priority and optimality remain open.

The working directories under `astra-research/branches` include exploratory
and incomplete experiments. [LARGE-FILES.sha256](LARGE-FILES.sha256)
records local artifacts above the repository's 5 MB file limit.

## Research index

- [Exact dimension exponent in the Hilbert-space Kreiss matrix theorem](results/exact-hilbert-kreiss-exponent/README.md).
  Determines the exact fixed-$K$ growth exponent $\beta(K) = 1 - 1/(K + \sqrt{K^2 - 1})^2$
  for every $K > 1$ in both matrix dimension $N$ and power index $n + 1$:
  $e^{-5K}(N/4)^{\beta(K)} \le M_2(N, K) \le C_K N^{\beta(K)} (1 + \log N)^{3 - \beta(K)}$,
  and $\Vert T^n\Vert \le C_K L^{\beta(K)} (1 + \log L)^{3 - \beta(K)}$ with
  $L = \min(\deg m_T, n + 1)$ for every Hilbert-space operator $T$ with
  $K(T) \le K$. Establishes the smooth square-root onset $\beta(1 + h) \sim 2\sqrt{2h}$
  near $K = 1$, proves $1 - \beta(K) \sim 1/(4K^2)$ as $K \to \infty$ (ruling
  out any $O(1/K)$ saving), and determines the exact Kreiss constant
  $K(S) = (2 - b)/(2\sqrt{1 - b})$ of the canonical weighted shift
  $w_j = \sqrt{1 + b/j}$ as well as the critical $\ell^q$ sampling exponent
  $q_{\mathrm{crit}} = 2(K + \sqrt{K^2 - 1})^2$ (full Lean 4 + Mathlib formalization in
  [formalization/exact-kreiss-exponent](formalization/exact-kreiss-exponent/README.md):
  11 submodules, 9,356 lines, 6,337 Lake jobs, 22 exported theorems, 0 `sorry`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only; plus `verify.py`).
- [Unconditional Lean 4 formalization of exponential LP and SDP extension complexity for binary matroids](formalization/binary-matroid/README.md).
  Discharges both external hypotheses (`GarciaStichtenoth` and
  `PelleritiPokuttaThm31`) from the earlier conditional proof of
  [results/binary-matroid-exponential-extension-complexity](results/binary-matroid-exponential-extension-complexity/README.md),
  yielding the parameter-free unconditional Lean 4 theorem
  `BinaryMatroid.binary_matroid_exact` (and full approximation version
  `BinaryMatroid.binary_matroid_exponential`, plus a curve-free
  `BinaryMatroid.binary_matroid_reed_solomon` bound): `20,873` Lake jobs,
  `38,475` audited declarations, 0 `sorry`, standard axioms
  `[propext, Classical.choice, Quot.sound]` only.
- [Sublinear dimension growth in the Kreiss matrix theorem and sharp continuous-time leading constant](results/nikolski-sublinear-kreiss-and-continuous-constant/README.md).
  Resolves Nikolski's (2013) sublinear dimension growth conjecture for
  arbitrary matrices (no diagonalizability or spectral restriction) in every
  uniformly convex and superreflexive Banach space (including Euclidean/$L^p$/
  Schatten norms), proving $\sup_n \Vert A^n\Vert \le 142 K^2 m^{1-\sigma(K)/317}$
  in minimal polynomial degree $m$ (with a $37\times$ sharper Hilbert exponent
  $\eta\approx 1/(267 K^2)$ for both $T^k$ and $e^{tA}$); determines the sharp
  continuous-time leading constant $\lim C_+(n)/n = \lim C_{+,2}(n)/n = e$
  ($en - O(\sqrt{n\log n})$ in every norm sequence, improving the classical
  $(2n-1)/(\pi+1)$ bound); and establishes the exact arbitrary-norm attainment
  threshold $K = 4/e$ (full Lean 4 + Mathlib formalization of `NIKOLSKI.md` in
  [formalization/nikolski-kreiss](formalization/nikolski-kreiss/README.md): 9
  modules, 15 exported theorems, 0 `sorry`, standard axioms only;
  `CONTINUOUS.md` verified by `verify_continuous.py`).
- [Asymptotic Reed's conjecture with a log-free O(sqrt(Delta)) error in the linear clique regime](results/reed-asymptotic-log-free/README.md).
  Proves $\chi(G) \le \lceil(D+w)/2\rceil + 21\min\lbrace D/\sqrt{w}, D^{2/3}\rbrace$
  for every finite simple graph of maximum degree $\le D$ and clique number
  $\le w$ (removing the logarithmic factor in the linear clique regime
  $w \ge cD$ to give $21\sqrt{D/c}$, and $37\sqrt{g/c}$ in the gap $g$ via
  King's theorem) through a chain-end joint clique bound and quadratic
  recursion (full Lean 4 + Mathlib formalization of Theorem 1, linear-clique corollary,
  asymptotic Reed, and $C_5$ sharpness in
  [formalization/reed-log-free](formalization/reed-log-free/README.md): 7
  modules, 22 exported theorems, 0 `sorry`, standard axioms only).
- [Deterministic exact integer determinant at the matrix-multiplication bit rate](results/deterministic-mm-rate-determinant/README.md).
  Gives a deterministic $\widetilde O(n^a (B+1))$-bit algorithm for the exact
  signed determinant of any $n \times n$ integer matrix of entry bit length $B$
  (including singular inputs) for every bit-effective square matrix-multiplication
  exponent $a > 2$, matching the randomized Las Vegas bit rate by combining the
  deterministic Birmpilis-Labahn-Storjohann 2-massager, a short $\{0, 1\}$
  unimodular PLU inverse lift, and Villard's nested projected Hankel compression
  specialized to a literal mod-2 cyclic integer matrix with exact centered moment
  recovery at adaptive 2-adic precision before each block halving.
- [General complex Schur and diagonalization at matrix-multiplication work and logarithmic precision](results/nonnormal-mm-log-precision/README.md).
  Computes both a backward-stable Schur factorization and a polynomially
  conditioned full backward eigensystem $A \approx V D V^{-1}$ for arbitrary
  complex contractions (including defective and highly nonnormal matrices) in
  Las Vegas $n^{a + o(1)} \operatorname{polylog}(n/(\epsilon p))$ bit work and
  $O(\log(n/(\epsilon p)))$ working precision bits per grid word via
  bounded-grid inverse/sign kernels, two-complement polar range extraction, and
  triangular recursive reference resetting with strictly additive backward error.
- [Exact integer characteristic polynomial and Frobenius invariant factors at matrix-multiplication bit complexity](results/integer-charpoly-invariant-factors/README.md).
  Gives a uniform bounded-error randomized $\widetilde O(n^a (B+1))$-bit
  algorithm for the characteristic polynomial and all monic integer Frobenius
  invariant factors of any $n \times n$ integer matrix (including noncyclic,
  singular, and nonsemisimple inputs), combining unit-safe PM-basis nested block
  compression at adaptive integer height with local derivative-based Schur-complement
  Hensel lifting of discarded small invariant factors.
- [Universal arithmetic lower bounds for secant equations](results/universal-secant-equation-arithmetic-barrier/README.md).
  Proves degree-independent, type-separated $\Omega(r^{3/2})$ straight-line
  rational DAG lower bounds over $\mathbb{C}$ for every nonzero polynomial
  vanishing on rank-$r$ three-mode tensors: $h^3 < 2 q + 1$ nonscalar
  multiplication/division gates (when $r \ge 3 h^2$, linear operations free)
  and $h^3 < s$ binary addition/subtraction gates (when $r \ge 1 + 3 h^2$,
  products and divisions free), via a linear rank-bounded section theorem
  (`projection_cover`) and complex log-scaling inverse function argument
  (standalone 100% unconditional Lean 4 + Mathlib formalization in
  [formalization/secant-arithmetic](formalization/secant-arithmetic/README.md):
  4 modules, 355 audited declarations, 7 exported axiom checks, 0 `sorry`,
  zero warnings, standard axioms only).
- [Random Krylov Ritz matrices: normal obstruction and unitary guarantee](results/krylov-ritz-normal-unitary/README.md).
  Settles both sides of the qualitative boundary for Simons Workshop Problem 3.5:
  constructs deterministic unit-condition complex and real dyadic normal
  matrices whose exact Krylov Ritz compressions from ordinary i.i.d. Gaussian
  starts have eigenbasis condition at least $\exp(\Omega(k \sqrt{\log k}))$ and
  an $\exp(-\Theta(k \sqrt{\log k}))$-pseudospectral disk of radius $2^{-k-1}$
  with probability $\ge 0.9$ (ruling out any $\operatorname{poly}(n)\varepsilon^\beta$
  expected pseudospectral area bound for every $\beta > 0$), while proving a
  simultaneous $128 n^5 / \eta^2$ eigenbasis condition guarantee for every
  complex unitary matrix regardless of spectral clustering.
- [Sharp slice-width boundary for ordinary tensor rank over finite fields](results/sharp-slice-rank-threshold/README.md).
  Establishes the exact closed-form ordinary tensor rank
  $R_K(P) = m + n - r + \max(b, \lceil D/q \rceil)$ and an
  $\widetilde O(N^a \operatorname{polylog} q)$ algorithm for every rectangular
  two-slice tensor over every finite field $\mathbb{F}_q$ (arbitrary regular and
  singular Kronecker blocks), paired with NP-completeness of ordinary tensor
  rank already at fixed width three over every fixed finite field of
  characteristic two.
- [Deterministic near-linear exact sparse recovery from ordinary Hall graphs](results/certified-gap-hall-recovery/README.md).
  Constructs a uniformly explicit binary linear sketch with $\widetilde O(k)$
  measurements, polylogarithmic column sparsity, and deterministic
  $\widetilde O(k)$ decoding over arbitrary additive abelian groups using
  ordinary Hall graphs and unequal local proposal/verification radii, together
  with a product-Hall lemma yielding a single-call $\widetilde O(\sqrt{S})$
  two-sided matrix-product sketch and removing the fixed positive-power recovery
  slack in degree-free nested sparse matrix multiplication.
- [Quasipolynomial geometric cycle-subrank stabilization](results/geometric-cycle-quasipolynomial-stabilization/README.md).
  Lowers the all-field sufficient arity for geometric border-subrank
  stabilization of width-$q$ cyclic matrix-product tensors from factorial
  $(q+1)!$ ([unrestricted-geometric-matrix-cycle-subrank](results/unrestricted-geometric-matrix-cycle-subrank/README.md))
  to quasipolynomial $2^{O(\log^2 q)}$ via balanced double-filtration path
  refinement and discrete-valuation lattice gluing, and proves a
  characteristic-zero barrier showing degree-$(q+1)$ equations cannot achieve
  subfactorial onset.
- [Sharp Kreiss matrix theorem in every dimension](results/sharp-kreiss-matrix-theorem-all-dimensions/README.md).
  Proves the exact universal arbitrary-norm Kreiss matrix constant
  $C(n) = n^n/(n-1)^{n-1}$ ($4, 27/4, 256/27, \dots$) for every dimension
  $n \ge 2$ and every norm on $\mathbb{C}^n$ (strictly improving Spijker's
  1991 / van Dorsselaer-Kraaijevanger-Spijker's 1993 $en$ bound in every
  dimension and matching the van Dorsselaer-Kraaijevanger-Spijker /
  Kraaijevanger / Nikolski lower bound) via a direct, computer-free proof
  combining a sharper half-shifted Spijker arc-length inequality
  ($\pi(n+m)\max|g|$ for $\deg P \le m \le n$) with a zero-weighted Poisson
  loss inequality; isolates $k = n-1$ with explicit uniform gap
  $\delta_n = (6n-11)/(66n(2n-1))$, determines the exact attainment threshold
  $K \ge K_0(n) = 4(n/(n+1))^{n+1}$ (if and only if), proves strict inequality
  for all differentiable norms including the Euclidean operator norm, and
  proves the continuous-time bound
  $\sup_{t \ge 0} \Vert e^{tA}\Vert \le e(n - 1/2 - 1/(16n)) K_+(A) < C^*(n) K_+(A)$
  (full Lean 4 + Mathlib formalization in [formalization/kreiss](formalization/kreiss/README.md): 38 modules, 23 exported theorems, 0 `sorry`, standard axioms only).
- [Radau IIA spectral disk through stage 300 and all-stage factor structure (IE-27)](results/radau-iia-spectral-disk-and-factor-structure/README.md).
  Certifies OpenProblemsInNLA IE-27 (Axelsson-Dravins-Neytcheva Conjecture 1:
  $\rho((I + \mu L_q^{-1})^{-1}(U_q - I)) \le \|U_q - I\|_2 < 1$ for every real
  $\mu > 0$) across all 299 consecutive stage numbers $2 \le q \le 300$ with no
  gaps (extending the prior 66 stages $2..64, 80, 96, 128$) via exact integer
  sign-change node bracketing, 288-bit fixed-point Crout LU recovery, and a
  shift-free perturbed Loewner-order certificate (tightest overlap ratio
  $0.2561 < 1$); and proves four all-stage ($q \ge 2$) algebraic theorems: a
  hidden strictly upper triangular stochastic matrix $P = -V^{-1}(U_q - I)V$
  with exact corner pivot $(L_q)_{qq} = q^2$, Hermite-polynomial factor
  representation with exact checkerboard sign patterns, $\liminf_{q\to\infty}\|U_q - I\|_2 \ge 1$
  via dyadic Radau weight separation, and a uniform-in-$\mu$ real-eigenvalue
  bound using only accretivity of $A_q^{-1}$.
- [Matrix-multiplication-optimal polynomial approximations of the sign function (Simons Problems 6.3, 6.4, and 6.5)](results/simons-63-65-matrix-sign-polynomials/README.md).
  Completely resolves Simons Workshop 2026 Problem 6.4 in the negative for
  every $m \ge 1$ and $\delta \in (0, 1)$ via a universal affine Virial
  obstruction ($e(1)^2 + e(-1)^2 < 2 E^2$ strictly), exact rational disproofs
  for $m = 1, 2$ and all symmetric discrete $\ell^2$ grids, and non-existence
  in unclosed $\Pi_{2^3}^*$; establishes sharp two-regime asymptotics for
  Problem 6.3 ($\log_2(1/\delta) + \log_2\log(1/\epsilon) - O(1) \le m^*(\delta, \epsilon) \le 1.09072\log_2(1/\delta) + 1.37757\log_2\log(1/\epsilon) + O(1)$
  via symmetry-breaking rational and Krawczyk-certified schemes reaching order
  56 in 8 matmuls); and resolves Problem 6.5 with exact Bottcher asymptotics of
  cubic composition, doubly-exponential separation at equal budget
  ($\ge c(\delta)(1.36778)^T$), the unconditional universal bound
  $T^*(m, \delta) \le m$ for every $m \ge 1$ and $\delta \in (0, 1)$, and tight
  linear scaling $T^*/m \in [0.7259, 1]$ (high accuracy) and $[0.6656, 0.7260]$
  (burn-in), certified in pure-stdlib exact rational and 45-digit integer
  interval arithmetic.
- [Exact unit Hlawka constant for noncommuting matrices in Schatten norms near p = 2 (MI-25)](results/schatten-hlawka-exact-unit-constant-interval/README.md).
  Proves $C_p = 1$ on the explicit two-sided interval $p \in [1.98, 2.01]$ for
  OpenProblemsInNLA MI-25 (establishing Hlawka's inequality
  $\|X+Y\|_p + \|X+Z\|_p + \|Y+Z\|_p \le \|X\|_p + \|Y\|_p + \|Z\|_p + \|X+Y+Z\|_p$
  for arbitrary noncommuting complex matrices of every dimension, the first
  non-trivial exponents away from $p = 2$), via a scale-free convexity
  reduction eliminating the smallest matrix norm, uniform convexity in
  $\tilde{x} = \hat{x}^{[p/2]}$, and thin-strip complex interpolation between
  $p = 2$ and $p_0 \in \{1, 4\}$ with dimension-free quadratic far-side error
  control and outward-rounded interval certificates (4,697 stdlib checks).
- [Sparse linear systems with spectral outliers: doubly-exponential Chebyshev and Loewner-Heinz ridge chains (KE-01 / Simons Problem 2.5)](results/ke01-sparse-outliers-chebyshev-and-lowner-heinz-chains/README.md).
  Advances OpenProblemsInNLA KE-01 (Simons Workshop 2026 Problem 2.5) in exact
  Real-RAM arithmetic (no square roots, transcendentals, or Gaussian samplers):
  proves an unconditional sub-$O(N k)$ arbitrary-sparsity primal-dual solver
  $\widetilde{O}(k^{\omega_0} + \kappa\sqrt{n}\,N^{3/4} + \kappa\sqrt{n}\,k^{3/2})$
  with no degree or flat-tail restriction; eliminates the $n^{o(1)}$ overhead
  and $\kappa = O(1)$ / polynomial-$\kappa_2(A)$ restrictions of
  Liu-Nguyen-Peng-Yang (2026) via a doubly-exponential fixed-operator rational
  Chebyshev ridge chain ($O(\log\log n)$ depth, $O(\log^4 n)$ overhead) with
  static-index query-lazy active vectors; introduces an implicit $p$-th power
  Loewner-Heinz ridge endpoint with exact rational Poisson-summation quadrature
  for $x^{-1/p}$ reducing the endpoint call factor to $\kappa(n/k)^{1/(2p)}$;
  and closes KE-01 $\widetilde{O}(k^{\omega_0} + N)$ completely for all
  bounded-degree matrices (every $\omega_0 > 2$) and across 100% of the
  uniform-sparsity $(d, k)$ exponent plane for every $\omega_0 \ge 2.4$ (while
  cutting the $\omega_0 = 2.371339$ worst-case excess by $14.8\times$ to
  $0.00897$).
- [Bernoulli subset lift and factorization barrier for Gaussian tensor sums (TR-18)](results/tensor-type2-bernoulli-subset-lift-and-factorization-barrier/README.md).
  Halves the STOC 2025 threshold $p \ge 2r$ of OpenProblemsInNLA TR-18
  (Randomstrasse101 Conjecture 16) to $p \ge 2\lceil r/2\rceil$ for all
  nonnegative tensors and two-block admissible signed factorizations via a
  truncated Bernoulli subset-transition matrix dilation with context-decomposed
  operator norm and hypercontractive trace moments; proves the optimal target
  exponent $d^{1/2 - 1/p}\sqrt{\log(2d)}$ for arbitrary signed real matrices
  across all $p \ge 2$ via diagonal $\ell_{p/(p-2)}$ separation; establishes
  exact Carathéodory polynomial compression of the summand count $N$; and proves
  a sharp $d^{(\lceil r/2\rceil - 1)/2}$ polynomial obstruction against
  extending two-block admissible factorizations to arbitrary signed tensors
  alongside Fano-plane Steiner, slice, tensor-square, and interpolation checks
  (11,320 deterministic stdlib checks across 31 categories).
- [HODLR matvec query complexity: universal nonlocal split and fourth-moment peeling (RE-03)](results/hodlr-matvec-query-universal-split-and-peeling/README.md).
  Proves a nonadaptive proper-HODLR upper bound
  $q_*(n, k, \varepsilon) \le 10^{16}\min\{n, k L \log_2 L + k L / \varepsilon + k / \varepsilon^2\}$
  for OpenProblemsInNLA RE-03 (SODA 2025 Problem 1.1), completely eliminating
  the $k L / \varepsilon^2$ term with no $\log(1/\varepsilon)$ loss via a
  residual-independent nonlocal Sion minimax split (using a capped tree
  potential $\phi_d$ and spectral layer-cake integration) and doubly-exponential
  fourth-moment peeling in the Ky Fan $(k, 2)$ norm; combined with Holden's
  lower bound, closes RE-03 up to universal constants for every
  $\varepsilon \le 1/\log_2 L$ ($q_* = \Theta(\min\{n, k L/\varepsilon + k/\varepsilon^2\})$),
  collapses the all-$\varepsilon$ ratio to $C(1 + \varepsilon \log_2 L)$, and
  proves the constant-accuracy reduction
  $q_*(n, k, \varepsilon) \le 3 q_*(n, k, 1/4) + C(k L/\varepsilon + k/\varepsilon^2)$
  for all $\varepsilon \le 1/4$ (43,864 stdlib assertions).
- [Two-stage projection bound for critical real phase retrieval (FR-04)](results/real-phase-retrieval-two-stage-projection-bound/README.md).
  Proves an unconditional universal polynomial deterioration bound
  $\omega(A) \le C L(A) n^{-2 - 1/1000}$ (and adjacent maximal-minor ratio at
  least $c n^{1 + 1/1000}$) for every real $(2n-1) \times n$ matrix
  (OpenProblemsInNLA FR-04 / Balan-Wang Conjecture 5.1), improving the exponent
  gain by a factor of 32 over the December 2026 baseline via a two-stage
  projection architecture that generates the rare paired slab event in
  dimension 3 (paying only $P_3 \lesssim K^2$), tests it in dimension 25 with a
  Lipschitz hinge mark and shell average at the critical moment $q = h - 1 = 24$,
  strengthens the dual-array singular-value tail to $K^2 a^{1/5}$, and
  compresses back to the original row norm via a logarithmic-derivative barrier;
  includes exact $\mathbb{Q}(\sqrt{p})$ certification of Paley conference orbits
  and 4,174,175 three-term Plücker identities at $n = 3, 7, 9$, singular
  null-vector proofs at $n = 5, 13$, and witness checks at $n = 15, 19$.
- [Tight forward-only matvec query complexity for the largest eigenvalue of nonnormal matrices (Simons Problem 3.9)](results/simons-39-nonnormal-largest-eigenvalue-forward-query-complexity/README.md).
  Resolves Simons Workshop 2026 Problem 3.9 in the randomized forward-only
  query model with a supplied condition bound $K \ge \kappa_V$: proves an
  $O(\varepsilon^{-1}\log(n K / \delta))$ forward-only algorithm using a single
  random start, one power sequence, and a rotated geometric-average power filter
  (with finite-bit randomness, peripheral cover, and $O(\log(n K / (\delta\varepsilon)))$-bit
  precision and Arnoldi budgets); proves a matching $\Omega(\varepsilon^{-1}\log(n K))$
  lower bound for arbitrary adaptive randomized forward queries in an explicit
  large-dimension regime via Haar-unitary Krylov Gram reduction, a complex-Wishart
  translation TV bound, and a weighted-cycle Gram right inverse; and proves an
  $\Omega(n^{1/5})$ expected-query obstruction to universally correct adaptive
  stopping without a supplied condition bound even on inputs with $\kappa_V \le 2$.
- [Real GTZ conjecture: fourth-moment improvement, bounded-gadget real scalar lift obstruction, and weighted closure (RA-18)](results/real-gtz-fourth-moment-and-scalar-lift-obstruction/README.md).
  Proves the first general all-$(r, n)$ real improvement strictly below the
  classical 1997 Goreinov-Tyrtyshnikov-Zamarashkin bound $\sqrt{p m + 1}$
  (OpenProblemsInNLA RA-18): $t(r, n)^2 \le m + 1 + (p - 1)\sqrt{m(m+1)/2} < p m + 1$
  for all $p = \min(r, n - r) \ge 2$, $m = n - p$, and
  $\limsup_{p \to \infty} t(r, n)/\sqrt{p m} < 6879/10000$ uniformly over
  $m \ge p$ via fourth-power minor sampling, the real Plücker relation, and a
  downward spectral-compression recurrence; proves via a quantitative
  Gram-Schmidt cone decomposition and odd-map Borsuk-Ulam argument that every
  real scalar lift $T(U) = [U \otimes a, I_n \otimes C]$ has leading factor
  $A \le d$, ruling out Holden-style unbounded growth for arbitrary varying
  gadgets of bounded size $d \le D$; establishes a sharp weighted block-closure
  theorem covering unrestricted iteration of gadgets with rank or corank at
  most $2$; and reduces any weighted rank-three failure to six rows with
  simultaneous positive-definite primal/dual constraints.
- [Sharp large-p asymptotics and noncommutative lower bounds for Schatten-norm Hlawka constants (MI-25)](results/schatten-hlawka-large-p-asymptotics-and-noncommutative-separation/README.md).
  Determines the exact large-$p$ leading behavior of the dimension-independent
  Schatten-norm Hlawka constant $C_p$ for arbitrary noncommuting complex
  matrices (OpenProblemsInNLA MI-25; Audenaert and Kittaneh 2012, §8.2,
  Problem 7): proves $C_p \le p/(3\ln 2) + 34\sqrt{p}$ for all $p \ge 2$ and
  $C_p \ge K_p \ge p/(3\ln 2) - (\ln p)/4 - 1$ for all $p \ge 8$, establishing
  $\lim_{p\to\infty} C_p / p = 1/(3\ln 2)$ and $\lim_{p\to\infty} C_p / K_p = 1$
  via Hermitian doubling, Audenaert's trace inequality, a smooth spectral-cutoff
  opposite-sign bound, operator convexity of $u^q$, and a three-vertex harmonic
  balance; narrows the $p \to 1^+$ blow-up to
  $\frac{2}{3 s(\ln(1/s) + 2)} \le C_p \le \frac{2p}{p-1}$ ($s = p - 1 \in (0, 2/3]$);
  and proves strict noncommutative separation
  $C_p \ge \frac{2}{6 - \sqrt{6}\,2^{1/p}} > 1 = K_p$ for all
  $1 < p < \frac{2\ln 2}{\ln(8/3)} \approx 1.4134$ via a threefold-symmetric
  rank-one complex $2 \times 2$ triple.
- [Symmetric square-root upper bounds, improved rank-3 lower bounds, and structural barriers for TR-03 (Simons Workshop 2026 Problem 4.7)](results/volume-sampling-worst-spectrum-symmetric-root-and-rank3-bounds/README.md).
  Closes the strongly unbalanced upper-bound regime $n - k \ll k$ left open by
  Holden (14 September 2026) on OpenProblemsInNLA TR-03 / Simons Problem 4.7 by
  proving the symmetric all-spectrum bound
  $R_{n,k} \le \min\{k + 1,\, n - k,\, 24{,}192\, e^{94}\sqrt{\min(k, n - k)}\}$
  for every $n \ge 4$, $2 \le k \le n - 2$, and positive spectrum (cutting the
  universal constant by $1076.8$ orders of magnitude relative to $2^{34} e^{2560}$
  via a direct finite-spectrum Regime I proof using strengthened capped-tail
  counting, real-DFT zero-mean precision blocks, and a non-commuting regularized
  trace-inverse comparison); proves the 10-line rank-3 Plücker-square Johnson-graph
  bound $\mathcal{F}(n, r) \le \frac{2}{3} r(n - r) + \frac{4}{3} r$ (strictly
  improving Holden's $m + \frac{5}{6} k m$ for every $n \ge 5, 2 \le k \le n - 2$
  and raising the universal asymptotic lower bound from $6/5$ to $3/2$); settles
  the exact $m = 2$ bound $\mathcal{F}(n, 2) \le \frac{4}{3} n$ (sharp on
  $h$-fold Mercedes-Benz frames), the sharp weighted $(m+1, m)$ Jensen bound,
  and the exact $(4, 2)$ value $\mathcal{F}(4, 2) = 3 + \sqrt{5}$; and
  establishes the GTZ barrier and a finite-$L$ Cauchy-interlacing rectangular
  transfer criterion.
- [Sharp critical exponents in every order for classes of generalized doubly nonnegative matrices (MF-15)](results/gdn-critical-exponent-unicyclic-graft-and-scalar-barrier/README.md).
  Introduces a cycle-free walk comparison lemma for the rational Stieltjes
  kernel $K_m(A) = A^{m+1}(A + sI)^{-1}$ and proves four sharp all-order
  results on OpenProblemsInNLA MF-15 (Han-Johnson-Paparella 2017, Question 4.7):
  (1) exact all-order critical exponent $2n - 4$ (and $2n - 5$ on reducible
  members) for every $n \ge 3$ on the class of GDN matrices whose irreducible
  blocks have order $\le 4$, are diagonally symmetrizable, or are unicyclic;
  (2) all-order reducible-to-irreducible reduction for the rational level form,
  yielding exact reducible $7 \times 7$ critical exponent $9$ when combined
  with Ye's order-5 and Lu's Lean-verified order-6 level theorems; (3) exact
  all-order optimality $T \le 2n - 4$ (sharp at $g = 3$) of Barritz's
  path-plus-cycle graft construction on its own support; and (4) an all-order
  counterexample already at $n = 4$ showing that scalar diagonal first-return
  positivity alone yields no finite critical exponent threshold.
- [Improved nonadaptive matvec query complexity for HODLR approximation via a two-sided block estimator (RE-03)](results/hodlr-matvec-query-two-sided-estimator/README.md).
  Proves a nonadaptive proper-HODLR upper bound $q_*(n, k, \varepsilon) \le 2 \times 10^{12} \min\{n, kL \log_2 L + kL/\varepsilon^2\}$
  for OpenProblemsInNLA RE-03 (Chen et al., SODA 2025, Problem 1.1), eliminating
  the $kL^2/\varepsilon$ term of Holden (September 2026) and collapsing the
  constant-accuracy gap from $L$ to $\log_2 L$ (with concentrated-tail bound
  $O(kL \log_2 L + kL/\varepsilon + k\nu_0/\varepsilon^2)$), via a gap-free
  rank-truncation lemma under operator-norm noise, a log-free and
  dimension-free two-sided block estimator combining forward and transpose
  Gaussian sketches across dyadic orthogonal increments, and a non-HODLR
  dyadic-masked multiscale pilot.
- [Trace-norm endpoint, all-width diagonal convexity, and two-operator extension for Audenaert's two-row Schatten compression conjecture (MI-01)](results/audenaert-schatten-compression-trace-norm-and-diagonal-convexity/README.md).
  Settles three major components of Audenaert's 2007 two-row Schatten
  norm-compression conjecture (OpenProblemsInNLA MI-01): (1) proves the full
  noncommutative trace-norm endpoint $p = 1$, $\|T\|_1 \ge \|C_1(T)\|_1$, for
  arbitrary complex $2 \times N$ block matrices and all $N \ge 1$ via a closed-form
  polar-cancellation dual contraction (upgrading Zhang 2026 Theorem 6.4's
  weaker $\|C_1(T)\|_2 \le \|T\|_1$ bound and overcoming Audenaert 2008 §2.2's
  negative-entry obstruction); (2) proves Audenaert 2008 §5's convexity/concavity
  conjecture for $g_p(B) = \|B^{\circ 1/p}\|_p^p$ on $M_{2, N}(\mathbb{R}_{\ge 0})$
  for every $N \ge 1$ ($1 \le p \le 2$ convex, $2 \le p < \infty$ concave) via an
  exact rank-$1$ Daleckii-Krein Hessian reduction, matrix Cauchy-Schwarz,
  eigenbasis-angle cancellation, and hyperbolic positivity, establishing MI-01
  for all $1 \le p < \infty$ and all $N \ge 1$ on all unitarily simultaneously
  diagonalizable $2 \times N$ blocks; (3) combines Theorem 2 with Heinävaara's
  tracial joint spectral measure theorem (arXiv:2310.03227v1, Theorem 1.4) to
  prove MI-01 for all $1 \le p < \infty$ on noncommuting two-operator $2 \times N$
  families $M_1 \otimes X + M_2 \otimes Y$ (generalizing matrix Hanner to all
  $N$); and (4) establishes a Sion minimax signed dual-lifting equivalence for
  $1 \le p \le 2$ together with concrete counterexamples ruling out four
  intermediate proof routes.
- [Infinite mean condition number for tensor decomposition in perfect formats, bounded ranks, and mode-splitting regimes (TR-05)](results/tensor-mean-condition-number-perfect-and-bounded-rank/README.md).
  Proves the Beltrán-Breiding-Vannieuwenhoven (FoCM 2023) divergence
  conjecture $\mathbb{E}_\mu[\kappa(A)] = \infty$ without their smaller-format
  identifiability assumption for every identifiable perfect format ($D = N$,
  via a Galois real-structure transition proof requiring no collision rank),
  every format with $r \le \max_j n_j$, a general mode-splitting criterion
  reaching unbounded ranks beyond $\max_j n_j$, every admissible rank
  $r \le 25$ (unbounded order and mode sizes, via 696 exact $\mathbb{F}_{127}$
  minimal witnesses and monotonicity), and every ambient dimension $N \le 512$
  (543 maximal witnesses covering 5,456 pairs above $\max_j n_j$).
- [Strict polynomial-time improvement for tree tensor network approximation and an SSE barrier](results/tree-tensor-approximation-strict-improvement-and-sse-barrier/README.md).
  Resolves Simons Workshop 2026 Problem 6.1 on every nontrivial $m$-node tree
  tensor network (Tensor Train, Tucker, and general trees) via a deterministic
  polynomial-time pair-contraction algorithm achieving squared-error factor
  $(m-1) - \lfloor (m-1)/2 \rfloor / (R+1) < m - 1$ (and polynomial-bit rational
  Jacobi implementation keeping at least half the saving), accompanied by a
  conditional Small Set Expansion barrier excluding rank-independent
  improvements $p - \epsilon$ (for indexed stars at all $p \ge 2$ and ordinary
  unindexed-core Tucker at $p \ge 5$) and a $421 k$-matvec companion HSS
  recovery theorem for a single unknown sibling level.
- [Deterministic diagonal separation for Hermitian tridiagonal matrices via a triangular two-particle certificate](results/deterministic-tridiagonal-separation-triangular-certificate/README.md).
  For every Hermitian tridiagonal contraction $A \in \mathbb{C}^{n \times n}$ ($n \ge 2$) and $\delta > 0$, deterministically finds a real dyadic diagonal $0 \le E \le \frac{1}{2} I$ with $\operatorname{gap}(A + \delta E) > \delta / (256 n^4)$ (improving Zhu and Nie's November 2026 $\delta^2 n^{-12}$ bound to linear in $\delta$ and $n^{-4}$), in $O(n L^5)$ bounded-word operations and $O(n L^7)$ bit operations at $O(L)$ bits per scalar via a triangular two-particle restriction, trace-norm pinching, and balanced arrowhead fast Cauchy sums; also proves a one-parameter scalar random tail bound $\Pr\{\operatorname{gap}(A + tX) \le \epsilon\} \le \min(1, 8 n^4 \epsilon / \delta)$ and an exact $3 \times 3$ bandwidth-2 obstruction.
- [Independent three-channel lower bound for SP-07](results/normal-spectral-matching-three-channel/README.md).
  A certificate from [@legallydav1dpro](https://x.com/legallydav1dpro) proves
  $C_{\rm normal}>1.0374128$ by a separate finite construction. The
  four-channel bound below is larger.
- [SP-07 unitary flow and four-channel construction](results/normal-spectral-matching-unitary-flow/README.md).
  Proves $1.03756<C_{\rm normal}\le 1.43$ and $C_w\le 1.88026$.
  Includes a finite transfer argument, a rational matrix certificate,
  and checks of the transition and Fourier tails.
- [Universal normal spectral matching below 1.49 (below pi/2) and sharp parity-lattice constants for SP-07](results/normal-spectral-matching-below-one-point-four-nine/README.md).
  Breaks through the $373/200 = 1.865$ nonradial scalar relaxation barrier and
  passes below $\pi/2$ to prove $d_\infty(A, B) < 1.48999\, J(A - B) \le 1.48999 \Vert A - B \Vert$
  for all finite-dimensional complex normal matrices ($C_{\rm normal} \le 1.48999$,
  cutting Bhatia-Davis-McIntosh 1983 by $48.7\%$), via full-unitary Schur
  filtering ($\sigma_{\min}(M) > 10^{-5}$), joint planar derivative energy
  $J(E)^2 = \Vert (\operatorname{Re} E)^2 + (\operatorname{Im} E)^2 \Vert$, and
  an exact integer tridiagonal SDP certificate over $43,200$ intervals in both
  elimination orders; also proves the sharp parity-lattice constants $\sqrt{2}$
  for intersecting subspaces ($w, J, \Vert \cdot \Vert$) and $\pi/\sqrt{2}$ for
  simultaneous compressed Sylvester differences even with a Hall deficit and
  $d_\infty = 1$.
- [Strictly subcubic deterministic backward Schur and QZ at finite precision](results/deterministic-subcubic-nonnormal-schur-and-qz/README.md).
  Unconditional deterministic backward Schur decomposition for arbitrary complex
  contractions and QZ decomposition for arbitrary (including singular or zero)
  complex pencils in strictly subcubic bit work $\widetilde O(n^{2.702})$
  using pre-2026 matrix multiplication (Alman et al. 2024) and
  $\widetilde O(n^{73/28 + \eta})$ (e.g. $\widetilde O(n^{2.608})$) using 2026
  tensor bounds (Amanov, van den Berg and Zuiddam 2026), at $\log^{O(1)}(n/e)$
  working bits per scalar with no conditioning promise or randomization, via
  compressed $k$-dimensional subtree-average search with simultaneous recovery,
  block simultaneous transversality with decoupled martingale signs and 3-of-4
  monotone planar-curve quadtrees over a balanced binary tree, and exponent-1
  low-rank circle repair.
- [Two-term 32/17 upper bound and sharp 373/200 nonradial scalar relaxation barrier for SP-07](results/normal-spectral-matching-scalar-barrier-and-two-term-bound/README.md).
  Proves $d_\infty(A, B) < (32/17) w(A - B)$ via a two-term elementary radial
  test and second-order coupled dynamic program ($64,000$ cells, $238$ states),
  and proves the sharp barrier $373/200 = 1.865 \le C_{\rm sc} < 32/17$ for the
  full nonradial planar scalar overlap relaxation even restricted to finite
  trigonometric sums (certified via a 141-radius Bessel ODE and Sonin tail plus
  exact duality and $\operatorname{sinc}^2$ torus periodization), narrowing the
  combined relaxation bracket with the companion 1.882 bound to $[1.865, 1.882]$.
- [The sharp order-three normal spectral matching constant C_3 = sqrt(28/27)](results/normal-spectral-matching-exact-order-three/README.md).
  Resolves Tang's Question 2 by proving the exact order-three normal spectral
  matching constant $C_3 = \sqrt{28/27}$ with complete rigidity classification
  of all extremal pairs and extension to arbitrary-dimension two-value Hall
  obstructions $\delta \le \sqrt{28/27} \Vert A - B \Vert$.
- [Elementary half-integer upper bound, tight relaxation sandwich, and exact 2x2 realization for SP-07](results/normal-spectral-matching-tight-sandwich/README.md).
  Improves the universal complex normal spectral matching bound to
  $C_{\rm normal} \le C_w \le 941/500 = 1.882$ via an 11-term elementary
  half-integer Rodrigues kernel ($(1 - |z|^2)^{3/2}$ and $(1 - |z|^2)^{5/2}$)
  with exact collected $1/t^r$ cancellation, sharp $2/(\pi T)$ average-cosine
  tails, spherical Sonin-Polya derivative control, and exact angle-stepped
  midpoint quadrature; tightens the smooth planar speed relaxation barrier from
  $100/61$ to $C_{\rm planar} \ge 7/4 = 1.75$; proves a new 1D angular-speed
  relaxation barrier $C_{\rm angular} \ge 73/40 = 1.825$ (sandwiching the
  entire 1D angular relaxation in $[1.825, 1.882]$) using a 4-tier Sonin-Polya
  Lyapunov envelope; and gives an exact $2 \times 2$ normal pair attaining
  $d_\infty(A, B) / w(A - B) = \sqrt{2}$.
- [Deterministic cubic Schur and QZ at O(log(n) log(n/e)) working precision](results/deterministic-cubic-logn-log-precision-schur-and-qz/README.md).
  Unconditional deterministic backward Schur decomposition for all complex
  contractions and QZ decomposition for arbitrary (including singular) complex
  pencils in $\widetilde O(n^3)$ bit work using only $O(\log(n)\log(n/e))$
  working bits per real component (collapsing the precision from
  $O(\log^{24}(n/e))$ bits and making it linear in $\log(1/e)$ for fixed $n$),
  via single-conditioning-loss tree error insertion, base-load condensation
  with one cutoff inverse, raw dependent cores with free-endpoint control,
  exact dyadic binomial filter weights, bottom-up two-site spectral
  projectors, and dimension-scaled resolvent inheritance.
- [Deterministic integer determinant, Smith form and Hermite form in soft-O(n^2.589 h)](results/deterministic-integer-smith-wide-screening/README.md).
  Deterministic signed integer determinant (including singular inputs), largest
  invariant factor, complete Smith normal form, reduced massager, mutually
  inverse quotient maps, and (via Labahn and Storjohann 2026) square Hermite
  normal form in $\widetilde O(n^{2.589} h)$ (limiting exponent
  $(13 - \sqrt{7})/4 + \varepsilon$ using Amanov, van den Berg and Zuiddam
  2026 / Uznański 2026 rectangular bounds) and $\widetilde O(n^{2.670} h)$
  using only Vassilevska Williams et al. 2024 bounds, via wide base residue
  screening with binary delivery, level-wise delayed triangular actions,
  truncated top-$s$ joins, single-batch terminal panel, and nested-modulus
  bucket products.
- [Compulsory five-step degeneration and cohomology obstruction at rectangular width sixteen](results/rectangular-width-sixteen-five-step-obstruction/README.md).
  Over an algebraically closed field of characteristic $0$ or $> 3$, reduces
  $\underline{R}(\langle 2, 2, 16 \rangle) = 48$ to the single defect tuple
  $(1, 1, 0, 0)$, forces a compulsory fifth extension layer $A^3 \oplus Z_5$
  from the square linear generic presentation and ratio-$3$ semistability,
  proves uniqueness and failure of global generation for $Z_4, Z_5$, and
  establishes $h^1(E(-1)) = h^2(E(-1)) = 2$ for every extension with these
  components.
- [Deterministic cubic-time Schur and QZ at polylogarithmic precision](results/deterministic-cubic-polylog-precision-schur-and-qz/README.md).
  Unconditional deterministic backward Schur decomposition for all complex
  contractions and QZ decomposition for arbitrary (including singular) complex
  pencils in $\widetilde O(n^3)$ bit operations using $O(\log^{24}(n/e))$
  working bits per real component (plus an intermediate
  $\widetilde O(n^{a+2/a})$ bound and a self-contained elementary derivation of
  $a = 12/5$ square integer matrix multiplication), via simultaneous trimmed
  radius compression, fixed base endpoint maps, one-shot augmented cores, and
  bottom-up all-site load condensation.
- [Deterministic integer determinant, Smith form and Hermite form in soft-O(n^2.687 h)](results/deterministic-integer-smith-adaptive-triangular/README.md).
  Deterministic $\widetilde O(n^\tau h)$ singularity testing and fixed-prime
  Smith valuations, plus $\widetilde O(n^{2.687} h)$ signed determinant, full
  integer Smith invariant factors, reduced massagers, two-way quotient maps,
  and (via Labahn and Storjohann 2026) square Hermite normal form, eliminating
  all full-solve banks via adaptive bounded-inverse oracles, geometric
  promotion and a compressed triangular presentation $S = H^{-1} L$.
- [Finite two-line transfer, a 1.89 universal upper bound, and a planar speed barrier for SP-07](results/normal-spectral-matching-two-line-and-barrier/README.md).
  Proves $1.0373054176426 < C_{\rm normal} \le C_w \le 1.89$ and $C_w \ge \sqrt{2}$
  for complex normal spectral matching across all finite dimensions, transferring
  Holden's stationary phase model to an explicit finite algebraic pair, improving
  the universal upper bound from $200/103$ via a 12-term signed radial test, and
  certifying a planar speed relaxation barrier at $100/61 > \pi/2$.
- [Short epochs for deterministic integer Smith form, determinant and Hermite form](results/deterministic-integer-smith-short-epochs/README.md).
  Deterministic $\widetilde O(n^{2.832} h)$ bit operations for signed integer
  determinant (including singular inputs), nonsingular integer Smith invariant
  factors, reduced massagers, compact quotient maps, and (via Labahn and
  Storjohann 2026) square Hermite normal form, improving the base
  $\widetilde O(n^{\tau + 1/2} h)$ bound via online interval-tree balancing,
  dual-row batch certification and rectangular matrix multiplication.
- [Deterministic Schur and QZ at the multiplication rate under pseudospectral confinement](results/deterministic-confined-nonnormal-schur-and-qz/README.md).
  Deterministic $\widetilde O(n^a)$ bit work at $O(b)$ precision for nonnormal
  Schur and QZ (including pencils with both coefficients singular) under
  pseudospectral confinement, with certified fallback to the unconditional
  $\widetilde O(n^{a+1})$ solver and a linear continuous-menu and low-rank
  confinement obstruction.
- [Deterministic subcubic integer Smith form, determinant and Hermite form](results/deterministic-subcubic-integer-smith-and-hermite/README.md).
  Deterministic $\widetilde O(n^{\tau + 1/2} h)$ bit operations for nonsingular
  integer Smith factors, signed determinant, reduced massagers, two-way
  quotient maps and square Hermite form.
- [Deterministic logarithmic-precision Schur and QZ by reversing implicit squaring](results/deterministic-logarithmic-precision-nonnormal-schur-and-qz/README.md).
  Unconditional deterministic $O(\log(n/\epsilon))$-bit algorithms for arbitrary
  complex contractions and pencils: one approximate eigenpair or pencil witness
  in $\widetilde O(n^a)$ bit work, and full Schur and QZ in $\widetilde O(n^{a+1})$.
- [Actual cactus rank of rectangular and square matrix products](results/actual-cactus-matrix-products/README.md).
  The full $\langle 2,2,t\rangle$ tensor has actual cactus and smoothable
  rank $\lceil 7t/2\rceil$ in all characteristics. A one-point scheme for
  square multiplication has length at most $7n^2/2+O(n)$.
- [A slope obstruction for rectangular border rank](results/rectangular-slope-obstruction/README.md).
  The lower bound $3t+1$ holds through width 15 outside characteristic
  three and through width 11 in characteristic three. The method uses
  elementary modifications and an obstruction on the double quadric.
- [Width-eight matrix multiplication has border rank at least 25](results/rectangular-width-eight-lower/README.md).
  A failed quotient lift produces a new family with the same generic
  fiber. For the last possible four-point defect, its special fiber is
  explicit and gives a contradiction over every field.
- [Exact border ranks through rectangular width seven](results/short-rectangular-all-fields/README.md).
  The full two-by-width by width-by-two tensor has geometric and
  Laurent border rank $3t+1$ for every field and $1\le t\le 7$.
  Paired quotient limits exclude saturation at widths four and six.
  An integral eleven-product corner formula covers the small characteristics.
- [Five tensor constructions in Lean 4](formalization/integral-tapes/README.md).
  Over every field, the geometric and Laurent border ranks above drop to
  $3t-1$ for $1\le t\le 4$ when the first left entry is deleted. The proofs
  also establish that the minimum tensor rank of an exact binary crossing
  catalyst is four. They cover two disjoint W tensors, signed crossings
  and a Gram scheme with 16 general products and 40 Gram products.
- [A 42-cube border certificate for the skew CW4 square](results/skew-cw4-square/README.md).
  A finite-field Jacobian of full row rank proves the bound for all
  symmetric tensors on the same 24 support orbits in characteristic
  zero and two. The verifier also lifts the signed equations modulo 16.
- [Exact border ranks of twisted Coppersmith-Winograd tensors](results/twisted-coppersmith-winograd/README.md).
  The two formulas cover arbitrary matrix twists over algebraically
  closed fields in every characteristic. They include all permutation
  twists and the skew little tensor at every even width. A simultaneous
  commutator argument distinguishes two possible little ranks.
- [Ordinary tensor rank of the four Severi cubics](results/severi-cubic-tensor-rank/README.md).
  The unrestricted complex ranks of the symmetric and generic cubic
  determinants are 11 and 18. The same argument gives lower bounds of
  32 for the cubic Pfaffian and 60 for the Cartan cubic. The manuscript
  specifies the field hypotheses and includes exact coefficient checks.
- [Flip-graph PSPACE-completeness, exponential diameter, and near-Strassen hardness](results/flip-graph-connectivity/README.md).
  Fixed-level two-product flip connectivity and reachable reduction are
  PSPACE-complete over every finite field and strict ternary integers,
  including modulo physical symmetries, with explicit $2^{\Omega(n)}$
  shortest paths
  ([DIAMETER.md](astra-research/branches/ultra-six-packet-budget/two-flip-review/DIAMETER.md),
  [ALL-FIELDS.md](astra-research/branches/ultra-six-packet-budget/two-flip-review/ALL-FIELDS.md),
  [REACHABLE-REDUCTION.md](astra-research/branches/ultra-six-packet-budget/two-flip-review/REACHABLE-REDUCTION.md)),
  near-Strassen product counts $7^{\log_2 n}+O(n)$
  ([NEAR-STRASSEN.md](astra-research/branches/ultra-six-packet-budget/near-strassen-review/NEAR-STRASSEN.md)),
  and bounded-coefficient NP-completeness
  ([SMALL-INTEGER-REACHABILITY.md](astra-research/branches/ultra-six-packet-budget/finite-reach-review/SMALL-INTEGER-REACHABILITY.md)).
- [Worst-case robust list decoding of matrix multiplication](astra-research/branches/ultra4-square-robust-decoder/README.md).
  Polynomial-time list recovery under arbitrary two-marginal errors of rank
  $r<n$ ([WORST-CASE-LIST-DECODER.md](astra-research/branches/ultra4-square-robust-decoder/WORST-CASE-LIST-DECODER.md))
  and linear-in-cycle-length affine continuation
  ([AFFINE-LIST-DECODER.md](astra-research/branches/ultra4-trace-list-recovery/AFFINE-LIST-DECODER.md)).
- [Mixed-DAG viscosity PDE for recursive exponents and six-cycle rank-11 mask](astra-research/branches/ultra-five-square-lifting/integral-lita/mixed-dag-pressure/review/MIXED-DAG-PRESSURE.md).
  Exact Hamilton-Jacobi viscosity characterization for multi-exit template
  recursions
  ([ENTROPY-SHAPE-LAW.md](astra-research/branches/ultra-five-square-lifting/integral-lita/mixed-dag-pressure/review/ENTROPY-SHAPE-LAW.md))
  and exact all-field/integer rank 11 on the six-cycle output mask
  ([cycle-mask-review](astra-research/branches/ultra-five-square-lifting/integral-lita/synchronized-pencils/cycle-mask-review/README.md)).
- [144-branch local Brent scheme at a 6 by 6 rank-153 portal](astra-research/branches/ultra-two-square/portal9-six-germ-review/README.md),
  [coupled multislice refund commutants](astra-research/branches/ultra1-square-seven/multislice-commutants/review-packet/README.md),
  and [exact shared-leg carriers at widths three and four](astra-research/branches/ultra-three-square-composition/exact-carriers/README.md)
  ([walsh-carriers](astra-research/branches/ultra-three-square-composition/walsh-carriers/README.md),
  [pass-asynchronous](astra-research/branches/ultra-three-square-composition/pass-asynchronous/README.md)).
- [Low-precision prefix invariance, erasure and program routing](research/low_precision_causality_and_routing/CAUSAL.md).
  Sharp precision laws for output prefix invariance in ternary and rank-seven
  recursive formulas ($p_{\max}=7+L$, mean $7+5L/7+o(1)$), finite BF16/FP16
  whole-row erasure and append-only repair bounds on the 248-term 7 by 7
  scheme ([ERASURE.md](research/low_precision_causality_and_routing/ERASURE.md)),
  and product-versus-selection-bit tradeoffs
  ([ROUTING.md](research/low_precision_causality_and_routing/ROUTING.md),
  [TRADEOFF.md](research/low_precision_causality_and_routing/TRADEOFF.md),
  [PREFIX-ROUTING.md](research/low_precision_causality_and_routing/PREFIX-ROUTING.md)).
- [Independent mathematical reviews](research/independent_reviews/astra-five.md).
  Independent verification and prior-art check for the seven-format tensor
  catalyst theorem ([astra-five-literature.md](research/independent_reviews/astra-five-literature.md))
  and scope assessment for deterministic componentwise subcubic multiplication
  ([astra-four-assessment.md](research/independent_reviews/astra-four-assessment.md)).
- [Universal matrix-vector fault protection](research/fault_tolerant_matmul/universal-matvec/UNIVERSAL-MATVEC.md).
  All-ring signed-cube protection at the $(m+1)n + o(n)$ leading bound, plus
  the [Lane 1 checkpoint](astra-research/branches/ultra1-fault-correction/RESUME.md).
- [Integral one-slice speedups and sharp Strassen paid width](astra-research/branches/ultra1-square-seven/integral-speedup/CHECKPOINT.md).
  Integer Laurent degeneration over $\mathbb{Z}((t))$, Strassen spectral
  duality over the integers, and exact paid-width boundaries for Strassen
  and small CW dyads.
- [Quadratic-unit division-free recursion and coefficient-lattice descent](astra-research/branches/ultra-three-square-composition/QUADRATIC-UNIT-EXACT-RECURSION.md).
  Two-unit compensation over $\mathbb{Z}[u]/(u^2-(4-d)u+1)$ with optimality
  ([QUADRATIC-UNIT-CUBE-OPTIMALITY.md](astra-research/branches/ultra-three-square-composition/QUADRATIC-UNIT-CUBE-OPTIMALITY.md)),
  primitive affine unit specialization
  ([UNIT-DENOMINATOR-SPECIALIZATION.md](astra-research/branches/ultra-three-square-composition/UNIT-DENOMINATOR-SPECIALIZATION.md)),
  and local-global descent
  ([coefficient-lattice/CHECKPOINT.md](astra-research/branches/ultra-three-square-composition/coefficient-lattice/CHECKPOINT.md)).
- [Exact exterior compiler capacity and semisimple companion banks](astra-research/branches/ultra-six-exterior-compiler/THEOREM.md).
  Sharp triangle-free filler capacity theorem
  ([CHECKPOINT.md](astra-research/branches/ultra-six-exterior-compiler/CHECKPOINT.md))
  and the degree-2 vs degree-3 P/NP-completeness dichotomy for semisimple
  companion banks
  ([SEMISIMPLE-BANKS.md](astra-research/branches/ultra-six-semisimple-banks/SEMISIMPLE-BANKS.md)).
- [P4 correlated cross-layer routing](astra-research/branches/ultra-five-square-lifting/integral-lita/p4-directional-cross/CHECKPOINT-INDEX.md)
  and updated local obstructions for 6 by 6
  ([SIX-THREEBANK-GEOMETRY.md](astra-research/branches/ultra-two-square/SIX-THREEBANK-GEOMETRY.md),
  [SIX-RANK154-TRACE-ESCAPE.md](astra-research/branches/ultra-two-square/SIX-RANK154-TRACE-ESCAPE.md))
  and 8 by 8
  ([ultra4-square-circuit-eight](astra-research/branches/ultra4-square-circuit-eight/README.md),
  [ultra4-square-sector-lift](astra-research/branches/ultra4-square-sector-lift/README.md)).
- [Astra A through F, 20 December 2026](astra-research/2026-12-20.md).
  Matched masked products, a sharp 2-adic obstruction in a five-parameter
  family, rational lower-bound arguments and the scope of the replays.
- [Nine Flywheel contributions and attachment hashes](publication/FLYWHEEL.md).
  The [original packages](publication/packages/) are grouped by contribution.
- [Product count and first-order stability](astra-research/branches/neon-continuation/FRONTIER.md).
  For bilinear circuits with Frobenius inputs and spectral output,
  $R D \ge N^3$. The exponent is attained for work exponents from
  $2.391117680725$ to $3$, including Strassen's product budget.
  This existence proof uses
  [exact aggregation](astra-research/branches/neon-continuation/AGGREGATION.md)
  and [uniform random orientations](astra-research/branches/neon-continuation/UNIFORM.md).
- [Uniform deterministic selection](astra-research/branches/neon-continuation/DYADIC.md).
  At Strassen's budget the optimal Frobenius-input, spectral-output
  exponent can also be attained with dyadic coefficients and deterministic
  selection in polynomial time in the bit length of the matrix size.
  This is asymptotic and the finite searches can be enormous.
- [Sharp tradeoffs for a range of norms](astra-research/branches/neon-continuation/TRADEOFF.md).
  The unrestricted result covers bilinear work exponents from $2.74$ to
  $3$ on a range of Schatten balls. With each product's three operator
  norms multiplying to at most one, the result covers every test triple
  between nuclear and Frobenius.
  [Coding the active indices](astra-research/branches/neon-continuation/CODING.md)
  supplies the required low-rank factors.
- [Finite roundoff and higher orders](astra-research/branches/neon-continuation/ROUNDING.md).
  At Strassen's product budget the sharp spectral exponent also holds for
  actual independent errors of size at most $N^{-0.097}$ on Frobenius inputs.
  A [general block rotation theorem](astra-research/branches/neon-continuation/ROTATIONS.md)
  gives the optimal first-order exponent of any fixed formula under
  orthogonal changes of the matrix indices at block boundaries.
- [Sharp stability for mixed product budgets](astra-research/branches/neon-continuation/HYBRID.md).
  In seven-product recursion with classical fallback, allowing a vanishing
  extra fraction of bilinear products lowers the optimal Frobenius-input,
  spectral-output derivative exponent from $1$ to $0.678224648377\ldots$.
  The proof also gives a threshold rule for every finite product budget.
- [Sharp Schatten error exponents](astra-research/branches/neon-continuation/SCHATTEN.md).
  For recursive real rank-seven trees with independent relative perturbations,
  the optimal first-order exponent is $3/2$ in Frobenius norm and $2$ in
  spectral norm. One deterministic family attains both up to logarithmic
  factors. The lower bound allows a different exact formula at each node.
- [Choosing Strassen signs](astra-research/branches/neon-continuation/SIGNING.md)
  bounds the optimal first-order base between $2+2\sqrt2$ and $4.964$.
  A [deterministic construction](astra-research/branches/neon-continuation/DETERMINISTIC.md)
  prepares one infinite tree for all inputs and depths with polylogarithmic
  preparation through any given matrix size.
  The proof reduces the infimum to four scalar tests on unsigned supports.
  Run `python3 -B signing.py` from the linked directory for the exact local checks.
- [Adversarial Strassen error](astra-research/branches/neon-continuation/ADVERSARIAL.md):
  stationary Strassen has exact first-order base $4+4\sqrt2$ under
  independent relative perturbations. The six-level controller has
  first-order base strictly between 6.286228 and 6.444402. The proof
  also covers fixed unit roundoff with balanced output sums.
- [Six-level Strassen stability](astra-research/branches/neon-continuation/README.md):
  the leading max-entry error base is below 6.444402. The lower bound
  6.44342 concerns only the specified six-level diagonal analysis.
  [Earlier controllers and proofs](astra-research/branches/neon-stability-theorem/THEOREM.md)
  include Winograd, Laderman, DPS and the two seven-square witnesses.
  These are worst-case bounds, not measurements of actual IEEE errors.
- [Ternary 7 by 7 in 248 products](astra-research/branches/neon-square-hunt/7x7x7_m248_ZT.fmm)
  and [an integer construction](astra-research/branches/ultra1-square-seven/seam-round/INTEGER-248.md).
  Both satisfy all 117,649 coefficient equations. The ternary witness
  has 4,159 nonzero coefficients. Neither count beats 246 over the rationals.
- [Signed-weight Pan](astra-research/branches/ultra-five-square-lifting/integral-lita/SIGNED-PAN-CHECKPOINT.md):
  integer, division-free schemes of lengths 15,113, 36,133 and 103,433
  at dimensions 32, 44 and 64. The last two are supplied by generator
  rather than large binaries.
- [Twelve replay packages](research/README.md) cover tensor reconstruction,
  arithmetic, stability, restrictions, error correction and explicit schemes.

The [LITA negative control](astra-research/branches/neon-continuation/lita_edges.py)
is intentionally a rejected candidate. Its 14,090 terms do not multiply
32 by 32 matrices. No priority or optimality claim follows from passing
an artifact check. Read the scope of each argument separately.

## Rectangular multiplication

[results.csv](results.csv) lists 55 distinct formats whose product counts
are below the comparison table built from the 2026-12-18 snapshot.
All 21,113,469,604 coefficient equations held exactly, as did 165 tests
with noncommuting 2 by 2 integer blocks. Selected examples follow.

| Format | Products here | Catalogue minimum | Stronger comparison | Saved vs stronger |
| --- | ---: | ---: | ---: | ---: |
| 13 × 14 × 14 | 1,537 | 1,538 | 1,538 | 1 |
| 14 × 16 × 16 | 2,099 | 2,110 | 2,110 | 11 |
| 21 × 26 × 26 | 7,513 | 7,702 | 7,605 | 92 |
| 23 × 28 × 28 | 9,268 | 9,527 | 9,364 | 96 |
| 25 × 30 × 30 | 11,271 | 11,580 | 11,393 | 122 |
| 27 × 32 × 32 | 13,538 | 13,878 | 13,657 | 119 |

A format $m\times n\times p$ multiplies an $m\times n$ matrix by an
$n\times p$ matrix. A product counts one multiplication between a linear
form of the first input and one of the second, in that order. The counts
exclude additions and multiplication by constants. The coefficients are
rational, sometimes with large denominators. These are explicit upper
bounds. They do not establish optimality, a running-time improvement or a
new asymptotic exponent.

The schemes are based on the [LITA square generators](https://github.com/khoruzhii/lita/tree/1486ce42b393f689f509ecd79717f8bc98a9d57b).
[primary.md](primary.md) derives two parametric restrictions of the even
formula. Other cases use additional choices of pivots and exact dependency
elimination. Every output has a replay recipe.

## Derived formats

[derived.csv](derived.csv) lists 130 further formats whose bound drops
once the 55 schemes join the same closure that forms the stronger
comparison. The total saving is 1,170 products, at most 31 per format,
for example 25 × 28 × 32 at 11,240 from 4 × 25 × 28 and 25 × 28 × 28.
Each row names its leaves, and every row uses at least one local scheme.
These are combinations, not new searches, and they rely on the published
schemes for the other leaves. Run `python3 derived.py` to rebuild the file.

## Grouped square multiplication

[The grouped-lift theorem](obstruction/README.md) shows that the specific
binary construction containing the Flywheel 482-product scheme cannot
give a mod-4 lift with fewer than 486 products, even if the lift changes
every factor independently. The 486-product integer construction attains
that bound in this class. The proof covers arbitrary inner algorithms in
the 34 groups. Other constructions are outside the claim.

## Verify from the supplied factors

From this directory use a C++17 compiler with 128-bit integer support and
zlib. The comparison and obstruction checks use Python 3.11 or later and
the standard library. The following commands do not download anything.

```sh
mkdir -p .local
c++ -O3 -std=c++17 -Wall -Wextra -Werror verify.cpp -lz -o .local/verify
.local/verify schemes/25x30x30_m11271_Q.txt.gz
python3 benchmarks.py --verify .local/verify --out .local/checked.csv
cmp results.csv .local/checked.csv
python3 obstruction/transfer.py
python3 obstruction/verify.py
```

[verify.cpp](verify.cpp) clears denominators and checks every coefficient
of the matrix multiplication tensor, one slice at a time. It bounds all
partial sums before using signed 64-bit or 128-bit arithmetic. It rejects
a malformed factor, a bound that is too large, or any mismatch. Three
deterministic block tests also check the output convention. Each uses an
explicit noncommuting pair of matrix units.

The gzip files in [schemes](schemes) use ASCII. The header is
`FMMQ1 m n p rank`. Each subsequent line is a numerator and a positive
denominator followed by three sparse vectors. Each vector starts with its
nonzero count, then pairs of zero-based index and signed integer value in
increasing index order. The three vector shapes are $(m,n),(n,p),(p,m)$
in row-major order. The final index for an output entry $(i,k)$ is
$km+i$. Thus a record contributes its weight times the tensor product of
the three vectors to the trace form $\operatorname{tr}(ABC)$.
The CSV hashes cover the uncompressed bytes.

## Regenerate from the square formulas

Only regeneration needs NumPy. The tested environment used Python 3.12
and NumPy 2.5.5. The first command below opts in to fetching two pinned
source files if missing. It verifies their SHA-256 values before importing
them. For offline use place the pinned scripts in one directory and pass
`--source-dir PATH` without `--fetch`.

```sh
python3 replay.py --fetch 25x30x30
python3 replay.py --fetch
python3 construct.py 16 --out .local/primary
```

[replay.py](replay.py) checks each generated uncompressed SHA-256 against
[recipes.json.gz](recipes.json.gz). The default output is `.local/rebuilt`.
[construct.py](construct.py) can also produce both cuts and the final
merged pair without a recipe. The full set was rebuilt byte for byte
using a fresh download of the two pinned scripts.

For one cut, suppress a column on one side of a shared index. The adjacent
input row is now free. If the pivot forms on that input have coefficient
matrix M on the free row, solve for that row to make all pivot forms zero.
For an arbitrary form with discarded row b this subtracts
$b M^{-1}$ times the pivot forms, followed by deletion of the free row.
A rectangular pivot matrix uses a nonsingular column minor with other
free entries set to zero. The opposite orientation works by transposition.

In a dependency step let $\sum_i d_i x_i\otimes y_i=0$ with
$d_p\ne0$. Replace every weighted third factor $w_i z_i$ by
$w_i z_i-(d_i/d_p)w_p z_p$. This preserves the tensor and deletes
product p. The three roles rotate. Every such relation is checked exactly
at its point of use, including relations created by an earlier reduction.
Indices inside one reduction batch stay fixed until the batch ends.
The recipe flag `square_ids` uses original generator indices for cuts.
Other cut indices refer to the current product list.

## Comparison scope

[baselines.json.gz](baselines.json.gz) contains the rank tables, source
URLs, retrieval date and raw-index hashes. The catalogue minimum takes the
smallest reported value across [Perminov](https://github.com/dronperminov/FastMatrixMultiplication),
[Lille](https://fmm.univ-lille.fr/), its [digest](https://github.com/sedoglavic/fmm_digest)
and [MatMulCatalog](https://www.solven.eu/matmulcatalog/), where available.
A blank CSV field means no entry was extracted. The stronger comparison
also uses public scheme filenames from
[Greg Sidebottom](https://github.com/gsidebottom/mat_mul),
[He](https://github.com/heht24-cyber/fmm-oblique-records),
[Aviv Orly](https://github.com/avivorly/matmul-explicit-schemes),
[aviv-stack](https://github.com/aviv-stack/matmul-explicit-schemes),
[Zortex](https://github.com/ZortexHQ/fast-matrix-multiplication-certificates)
and [Paradigma's 313-product result](https://github.com/paradigma-inc/matmul/tree/64a363965b91d48f08ff06a4f8d22a6feb3768c1).

[benchmarks.py](benchmarks.py) closes the combined table under cropping,
block splits, permutation of dimensions and tensor products to a fixed
point with all intermediate dimensions at most 32. It excludes the
schemes in this directory when forming the reference. For example, the
11,393 reference uses a split into 4 × 25 × 30 and 25 × 26 × 30.
Public bounds are used as comparison data. The search cannot exclude
uncatalogued work or stronger combinations outside these operations.
These rectangular results do not lower the 313 count for 7 × 7 × 9.
