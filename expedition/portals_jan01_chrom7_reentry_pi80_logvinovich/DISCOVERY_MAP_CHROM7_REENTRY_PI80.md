# Discovery Map: Chromatic-7 Part VI Re-Entry, PI #80 Untouched Portals, and Logvinovich 01-03 Audit

- **Wave:** Phase-1 Discovery Ring (`#9469`, `LPI-479` Phase-1 wall: zero Lean boilerplate, zero Mathlib, zero PR staging, `GROK_CHECK=0`, strict `SOP-23` hold on all third-party repositories)
- **Oracle:** `probe_chrom7_reentry_pi80_logvinovich.py` (pure stdlib `int`/`Fraction`, `0` bare `assert`s, `0` float literals, `0` `float()` calls, `all_passed=True`, `0` failures)
- **R4 3-Mode Receipt (`normal` / `-O` / `PYTHONHASHSEED=1`):** `PASS` byte-identical, `SHA-256 = cdf5fdcab211f3bbc3627c43f9578d67b4ba9bcc3b2f1844b2cc1d2bd03b26e3`

---

## 0. Step-0 Anti-Dupe Ledger

| Portal | Prior Internal Coverage | Exact Delta Audited Here (0% Duplication) |
| :--- | :--- | :--- |
| `chrom7` (`2612.chromatic-number-of-the-euclidean-plane-is-seven` + `openai/math`) | `math0#681` covered Part VII Myers-Gauss-Bonnet (`p=5`, `d=10 vs 12`, `140`-tri sphere, `B_k = J_{2k}-P_{2k}`); `LPI-505` gave high-level summary of `PlaneColoring.json` (`enable_nanoda: false`) | **Law-1 Re-Entry:** Full audit of `openai/math/lean/OAI/Geometry/PlaneColoring/` (kernel-check architecture `SIMD.Packed` + `RelationalAlgebra`, `native_decide=0`, `sorry=0`, `axiom=0` on core modules) AND **Part VI (`Sea/ProductCocycle.lean`, §41.3-41.6)**: Z-lift Square Rule, Borsuk-Ulam `A == 2 (mod 4)` Winding Test (Lemma 41.3), Opposite-Spoke Cut-Pair Invariant (Lemma 41.4), and `m=4` / even-winding / non-involutive sharpness breaks |
| `github.com/budnitzjacob-design` | `LPI-514A` / `math0#677`/`678` audited `erdos-1183-i.pdf` only and listed repo names | Audited untouched repos & `math-proofs-record` papers: `least-squares-sign-approximation` (exact audit + **universal odd-degree `2n-3` weight-duality & continuous 3-product `d=5` extension**), `degree-diameter-nonabelian-cayley` (4 all-graph world records), `square-free-progression-search` (LRAT/Lean `4096` refutation of `(1,5,8)` + `native_decide` trust boundary), `erdos-470`, `erdos-885`, and Jan 1 `portfolio` commits (`389ad72e`) |
| `quantum-noise.ghost.io/ai-ate-simulation-software/` | `0` hits in `epistemic_rag.sqlite` (100% untouched) | Exact bare-operator derivation of atomless `chi^(2)` 2-photon vacuum Rabi splitting ellipse `4*k1^2 + k2^2 < 16*g^2`, exact full-Lindblad Liouvillian invariance proof, `4x` quadrature asymmetry, strict separation from cooperativity `C > 1`, and exact reproduction of Safavi-Naeini's `44%` / `4.1x` / `Q_mat=10^7` numbers |
| `yuzhaouoe.github.io` | `0` hits in `epistemic_rag.sqlite` (100% untouched) | Extracted exact formal operators from both ICML 2026 papers: `2602.12586` (McDiffuSE MDM slot-ordering MCTS confidence-trap & PUCT exploration threshold) and `2511.11346` (MTPC probabilistic circuit speculative decoding nonnegative CP-rank ceiling `(r/R)^(1-1/n)` & BTree vs CP separation) |
| `github.com/Dr-Logvinovich/solved-number-theory-problems` | `LPI-459` audited `04_duodecimal_all_powers_digit_sum_4` only | Clean-room exact audit of untouched `01_fourth_power_digit_sum_4`, `02_higher_powers_digit_sum_4`, and `03_all_powers_digit_sum_4` (`155,565` ordered cells, adversarial `M < 24` global minimality proof, exact zero-float rational interval verification of `K_0(10)=7725`, `973`-prime CSV integrity + single-prime closures, minor `a > qc` vs `a >= qc` slip at line 179, and universal Base-`B` digit-sum-4 classification) |

---

## 1. Stage A -> Stage B Bare Operators & Exact Oracle Receipts

### Portal 1: `chrom7` Law-1 Re-Entry (Part VI Topological Obstruction & `openai/math` Formalization Audit)

- **Stage A (Source Claims):** `chrom7` (`248` pp., `14,652` lines text) proves arbitrary-ZFC `chi(R^2) = 7` via Transfer Theorem (`[34]`, formalized in `Transfer/StationaryLabelField.lean`), regular closed covers (Part I), monadic SAT + relational-algebra table reductions (Parts II-III), and splits into two final topological contradictions: **Part VI** (no `wheel-5`, `NoFiveWheelObstruction.lean` + `Sea/ProductCocycle.lean`) and **Part VII** (`wheel-5`, `Skeleton/CurvatureObstruction.lean`, already formalized in `math0#681`).
- **Lean Formalization Audit (`openai/math/lean/OAI/Geometry/PlaneColoring/`):**
  - The full proof is public in `OAI/Geometry/PlaneColoring/` (`Erdos508.HadwigerNelsonProblem`).
  - Core compute-verification modules (`Book/Correctness.lean`, `Cover/SixfoldExclusion.lean`, `Cover/RibbonConstruction.lean`, `Skeleton/CurvatureObstruction.lean`, `Carrier/Influence.lean`) contain `native_decide=0`, `sorry=0`, `axiom=0`.
  - Why `PlaneColoring.json` sets `enable_nanoda: false`: `Book/Data.lean` and `Band/Certificate.lean` encode massive packed tables via custom proof-producing tactics (`OAI.Tactic.SIMD.Packed` `packed_table%` and `OAI.Tactic.RelationalAlgebra` `ra_instance`/`ra_claims`) rather than `native_decide`, exceeding `nanoda`'s replay budget without introducing extra axioms.
- **Stage B (Bare Operator Extracted from Part VI §41.3-41.5 + `Sea/ProductCocycle.lean`):**
  - On a 3-colored graph `G = (V, E, c : V -> Z/3Z)` with symmetric reflexive contact bit `r : V x V -> {0,1}` (`r(u,v)=0` if `c(u) != c(v)`), define signed horizontal increment `I(e, v) = s_{c(u),c(v)}` when `r(u,v) != r(u',v)` (else `0`), vertical increment `V(u, f) = -I(f, u)`, and product-square coboundary defect `D(e, f) = I(e, v) + V(u', f) - I(e, v') - V(u, f)`.
  - **Exact Findings Verified by Oracle:**
    1. **Square Rule (`Z`-lift & `F_2`):** Across all `72/72` contact-consistent 3-color product-square configurations, `D(e, f) = 0` identically in `Z` and `step_0 + step_1 = 0` identically in `F_2`. Every contact-rule violation (opposite-spoke conflict) produces exact quantized defect `D(e, f) in {-2, +2}`.
    2. **Sharp `m = 3` Color Barrier (`N2`):** Exhaustive check over all `2^6 = 64` antisymmetric sign assignments on `K_4` proves `m4_color_sign_assignment_exists = False`. The cancellation law `s_{ij} + s_{ik} = 0` (`j != k`) holds uniquely for `m = 3` colors (by pigeonhole on `{1,2,3}` from vertex `0`, two edges share a sign, creating an uncancelled defect `+-2` even with zero conflicts).
    3. **Borsuk-Ulam `A == 2 (mod 4)` Law & Even-Winding Sharpness (`N2`):** On any defect-free closed walk `W` of odd winding `m` with antipodal separation (`F(y) - F(x) in 1/2 + Z => r(x,y) = 0`), the potential `q(x,y)` satisfies `q(y,x) = -q(x,y)` and `q == 1 - r (mod 2)`, forcing period `A == 2 (mod 4)` (verified `A = 2` on `m in {1,3,5}`). An explicit `n = 12` closed walk of **even** winding `m = 2` with `antipodal_sep = True` and `max_defect = 0` attains exact period **`A = 4 == 0 (mod 4)`**, proving odd winding is sharp.
    4. **Opposite-Spoke Cut-Pair Involution Sharpness (`N2`):** Cutting `W` at visited centers (Lemma 41.4, Fig. 31) yields path-integral pairs `(alpha_{P_-}, alpha_{P_+}) in {(-2, 0), (0, 2), (-2, 2)}`, non-vanishing on every spoke **if and only if** the conflict relation at each center is an involution (degree `<= 1`). A non-involutive 3-spoke conflict (one spoke conflicting with both arrival and departure) collapses both integrals to `(0, 0)`.
- **Cross-Collision:** Cleanly complements `math0#681` (Part VII positive curvature) with the exact pure-algebraic topological half (Part VI discrete Stokes + antipodal `2 mod 4` degree + involutive cut-pair) in pure `Init` Lean 4.
- **Novelty & Disposition:** **`N2`**, **`ESCALATE_TO_PROVER`** (target: `Moissanite-Labs/math0` companion to `#681`, pure-`Init` formalization of the Part VI Discrete Stokes / `m=3` uniqueness / `A == 2 (mod 4)` / involutive cut-pair obstruction).

---

### Portal 2: `github.com/budnitzjacob-design` (Untouched Repos Beyond `erdos-1183-i`)

- **Inventory Audited:** `math-proofs-record` (`123` top-level dirs; latest commit `2dcff3af`, Dec 25, 2026), `square-free-progression-search` (`41` files), `ca-tools` (`12,632` files, cliff extensions), `portfolio` (pushed Jan 1, 2027 `19:40Z`, latest commits `bdf2d06d..389ad72e`: domino/ladder/Mobius reflection orbit counts + `Erdos-Ulam 1183(i)`).
- **Primary Breakthrough (`least-squares-sign-approximation` -> Universal Odd-Degree Weight-Duality Theorem `N2`):**
  - **Stage A:** Budnitz's `least-squares-sign-approximation.tex` (SymPy-only, zero Lean formalization!) addresses Jarlebring & Amsel Problem 6.4 (`arXiv:2602.05394v3`, Simons Workshop) solely for **`k = 2` matrix products** (odd cubic `ax + bx^3`) on uniform 6-point grids (Thm 1) and Lebesgue `[-1,-d] U [d,1]` (Thm 2). Our oracle confirms Budnitz's exact `Z[d]` factorization `27*B*C^2 - 4*A^3 = 135*(d-1)^2*(d+1)*R(d)` (`13` positive integer coefficients) identically.
  - **Stage B (Our Universal Generalization to ALL Odd Degrees `2n - 3 >= 3` & Exact `k = 3` Product Budget):**
    1. **Exact Weight-Duality Identity (ALL `n >= 3`, degree `2n - 3`):** On any positive grid `0 < x_1 < ... < x_n` with positive weights `p_1, ..., p_n > 0`, orthogonality of `p_j * r(x_j)` to the `(n-1) x n` odd-Vandermonde matrix `[x_j^(2r-1)]` uniquely forces (up to nonzero scalar `c`):
       `p_j * r(x_j) = c * (-1)^(j-1) / (x_j * prod_{k != j} |x_j^2 - x_k^2|)`.
    2. **Universal Equal-Weight Obstruction (ALL Odd Degrees `2n - 3 >= 3`):** For equal weights `p_j = 1`, comparing `j = n-1` against `j = n` gives
       `|r(x_{n-1})| / |r(x_n)| = (x_n / x_{n-1}) * prod_{k=1}^{n-2} ((x_n^2 - x_k^2) / (x_{n-1}^2 - x_k^2)) > 1` STRICTLY ALWAYS!
       Verified in exact `Fraction` arithmetic across `n = 3 (deg 3)`, `n = 4 (deg 5)`, `n = 5 (deg 7)`, and `n = 6 (deg 9)` (ratios `64/7`, `231/16`, `10725/512`, `230945/8192`). Full `2n`-point equioscillation is structurally impossible for equal-weight least squares at EVERY odd degree `2n - 3 >= 3`.
    3. **Exact Weight Restoration (Lawson/KKT Duality):** Setting `p_j* = 1 / (x_j * prod_{k != j} |x_j^2 - x_k^2|)` restores exact `2n`-point alternating equioscillation `|r(x_1)| = ... = |r(x_n)|` identically (verified `True` at `n = 3, 4, 5, 6`).
    4. **Continuous Lebesgue `k = 3` Matrix Products (Odd Degree 5) Extension:** A 3-product straight-line matrix polynomial has exact maximum odd degree `5` (since reaching odd degree `7` requires both a degree-3 odd and degree-4 even intermediate before product 3, impossible with only 1 intermediate from product 2). Solving the exact `3 x 3` rational Lebesgue normal equations on `[-1,-d] U [d,1]` across `d in {0, 1/100, 1/10, 1/4, 1/2, 3/4, 9/10, 99/100}` proves via rigorous rational interval brackets that `|r(d)|` remains the STRICT UNIQUE global maximum of `|r(x)|` on `[d, 1]` at degree 5 as well.
- **Secondary Audits Across Budnitz Repos (All Independently Verified):**
  - `degree-diameter-nonabelian-cayley`: Independently verified group laws, inverse-closure, and exact BFS diameter `3` for all 4 all-graph world records (`n(14,3) >= 981`, `n(18,3) >= 1791`, `n(19,3) >= 1870`, `n(20,3) >= 2223` over `Z_a |x_r Z_b`).
  - `square-free-progression-search`: Audited `Obstruction.lean`, `Certificate.lean`, `Solved.lean`, `lean-audit.log`. Soundness bridge `semantic_sound` + `solved_of_certified` refuting `(1, 5, 8)` at cutoff `4096` (`47,146` square clauses, `776,279` conflicts) is mathematically sound, with explicit trust boundary on `native_decide` for `archivedSemantics` and `archivedRefutation` (bracket `2049 <= N_min(1,5,8) <= 4096`; exact small controls verified: `N_min(1,2,3) = 7`, `N_min(1,3,4) = 25`).
  - `erdos-470`: Verified all 6 divisor-sum gap intervals and exact Baker-Harman-Pintz exponent test `(B-A+1)^40 > p^21` on all 4 rows `k in {8, 9, 12, 15}`.
  - `erdos-885`: Verified all `20/20` exact factor-difference squares `d_j^2 + 4*N_i = t_{ij}^2`.
- **Cross-Collision:** Directly collides with `kernels#133`/`#134` (Polar Express / Muon odd matrix-sign polynomials: explains algebraically why `L^2` weight design vs `L^inf` minimax diverges at every odd degree and gives the exact closed-form dual weight!).
- **Novelty & Disposition:** **`N2`** for Universal Odd-Degree Matrix-Sign Weight-Duality + `k=3` Lebesgue extension -> **`ESCALATE_TO_PROVER`** (target: `Moissanite-Labs/kernels` or `math0`); **`N0`** (`HOLD_NO_PR`) for Cayley / Erdos-470 / Erdos-885 / SqFree (verified clean, strict `SOP-23` hold).

---

### Portal 3: `quantum-noise.ghost.io` & `yuzhaouoe.github.io` (Untouched PI #80 Portals)

#### 3A. `quantum-noise.ghost.io/ai-ate-simulation-software/` (Amir Safavi-Naeini, Jan 1, 2027)

- **Stage A:** Blog analyzes AI-driven nanophotonic cavity inverse design for atomless `chi^(2)` two-photon vacuum Rabi splitting (`850 nm` `RQ1008` `"About 44%"` short; `1550 nm` `Point 9` `"factor of about 4.1"` short; disk `Q_mat = 10^7` wall at `g = 2 MHz`).
- **Stage B (Bare Operator & Exact Full-Lindblad Invariance Proof `N2`):**
  - Interaction Hamiltonian `H = g (a^{\dag 2} b + a^2 b^\dag)` on `{|2_a, 0_b>, |0_a, 1_b>}` induces non-Hermitian effective Hamiltonian `H_eff^(2) = [[-i*k1, sqrt(2)*g], [sqrt(2)*g, -i*k2/2]]`.
  - **Exact Full-Lindblad Invariance:** Under the full open-quantum Lindblad master equation `L(rho) = -i[H, rho] + k1*D[a](rho) + k2*D[b](rho)`, the two-photon coherence subspace `span{|2,0><0,0|, |0,1><0,0|}` is **EXACTLY `L`-invariant** (because jump recycling `a |2,0><0,0| a^\dag = 0` and `b |0,1><0,0| b^\dag = 0` vanish identically on `|0,0>`!), with exact restriction `L|_sub = -i * H_eff^(2)`.
  - **Exact Rational Splitting Ellipse:** Resolving the doublet (`2*Re(lambda_+) > k1 + k2/2`) is algebraically equivalent (verified identically across 25 exact rational triples) to:
    `4 * k1^2 + k2^2 < 16 * g^2`  (equivalently `rho^2 = (1/4)*(k1/g)^2 + (1/16)*(k2/g)^2 < 1`).
  - **Three Structural Obstructions:**
    1. **`4x` Fundamental-Loss Penalty:** `k1` enters `4x` harder in quadrature than `k2` because the `|2_a, 0_b>` Fock state decays at twice the single-photon rate (`2*(k1/2) = k1`), forbidding splitting whenever `k1 >= 2g` or `k2 >= 4g`.
    2. **Strict Separation from Cooperativity `C = 4*g^2/(k1*k2) > 1`:** Exact witnesses `(k1, k2, g) = (3, 1, 1)` (`C = 4/3 > 1`, `rho^2 = 37/16 > 1`) and `(2, 1/100, 1)` (`C = 200`, `rho^2 = 160001/160000 > 1`) prove arbitrarily large cooperativity never implies resolved two-photon splitting.
    3. **PT Exceptional Point (EP2):** Exact coalescence occurs at `2*sqrt(2)*g = |k1 - k2/2|`, directly colliding with non-normal transient/EP theory (`diffusion#13` `GDN-2`).
  - **Exact Reproduction of Safavi-Naeini's Numbers (Zero Floats):**
    - `850 nm` (`RQ1008`, `g/k1=0.396, g/k2=0.363`): `rho = 1.4382` (`+43.82%` vs `"About 44%"`).
    - `1550 nm` (`Point 9`, `g=21, k1=109, k2=266 MHz`): `rho = 4.0942` (vs `"factor of about 4.1"`).
    - `Q_mat = 10^7` disk wall (`g = 2 MHz`, `1550 nm`): `rho = 6.8377 >> 1` (impossible even at `Q_rad = inf`); at `850 nm` (`g = 89.9 MHz`): `rho = 0.2774 < 1` (feasible!).

#### 3B. `yuzhaouoe.github.io` (ICML 2026: `2602.12586` McDiffuSE & `2511.11346` MTPC)

- **McDiffuSE (`2602.12586`, MCTS Slot-Filling Order in Masked Diffusion LLMs):**
  - **Bare Operator & Exact Confidence-Trap (`N2`):** On a 3-slot ternary joint distribution `P_mdm` (`(0,0,0): 7/26`, `(0,0,2): 7/26`, `(0,2,1): 1/26`, `(1,1,1): 11/26`), initial marginal confidences strictly rank `Slot 1 (15/26) > Slot 2 (14/26) > Slot 3 (12/26)`. Both sequential `(0,1,2)` and max-confidence-first `(0,1,2)` lock onto `X_1=0`, trapping argmax decoding at suboptimal `(0,0,0)` (`7/26`). ONLY starting at the lowest-confidence pivot `Slot 3` (`(2,0,1)` or `(2,1,0)`) unlocks the unique global mode `(1,1,1)` (`11/26`).
  - **Exact PUCT Exploration-vs-Budget Law:** Under root prior `P(a) = conf(a) / sum conf = (15/41, 14/41, 12/41)` and trap rollout value `Q_trap = 7/26`, the exact integer wasted visits `N_0` before PUCT tries the optimal pivot once scales as `N_0 = {c=1/4: 16, c=1/2: 6, c=1: 3, c=5/2: 1}` (`Omega(1/c^2)`), giving an exact algebraic proof of the paper's empirical finding that larger exploration constant `c` beats increased simulation budgets at low `c`.
- **MTPC (`2511.11346`, Multi-Byte Prediction with Probabilistic Circuits + Speculative Decoding):**
  - **Bare Operator & Exact Nonnegative CP-Rank Acceptance Ceiling (`N2`):** Against a target uniform over `R` disjoint length-`n` byte strings, any rank-`r` CP mixture `q = sum_{j=1}^r w_j prod_{i=1}^n a_{j,i}` satisfies the exact Holder-convexity speculative block acceptance ceiling:
    `alpha_{CP(r)}^*(R, n) <= (r / R)^(1 - 1/n)`,
    attained with exact equality whenever `(R/r)^(1/n)` is an integer (verified exact at `(R,n,r) in {(4,2,1)->1/2, (16,4,1)->1/8, (8,2,2)->1/2, (16,2,4)->1/2, (32,4,2)->1/8}`).
  - **Exact BTree/HMM vs CP Separation:** On the product language `L = {(a,a,b,b) : a,b in {0,1}}` (`R=4, n=4`), a rank-2 BTree PC achieves exact acceptance `1` (splitting along the rank-1 cut `(1,2) x (3,4)`), whereas the cross-cut `(1,3) x (2,4)` matricization is `(1/4) I_4` (exact rank `4`), bounding rank-2 CP strictly below `1` (`9/16` max on the `1/8`-grid; `2 - sqrt(2)` analytically for equal weights).
- **Cross-Collision:** `quantum-noise` collides directly with `diffusion#13` (`GDN-2` non-normal EP2); `McDiffuSE` & `MTPC` collide directly with `diffusion#13` (MDM decoding-order irreversibility) and `weft-loom#106` (speculative decoding / circuit-rank throughput roofs).
- **Novelty & Disposition:** **`N2`** across all three operators (`chi^(2)` Lindblad splitting ellipse, McDiffuSE PUCT confidence-trap, MTPC CP-rank speculative ceiling) -> **`ESCALATE_TO_PROVER`** (targets: `Moissanite-Labs/diffusion` for EP2 + MDM ordering, `Moissanite-Labs/weft-loom` for MTPC rank ceiling).

---

### Portal 4: `Dr-Logvinovich/solved-number-theory-problems` (Untouched `01` / `02` / `03` Audit)

- **Clean-Room Audit of Problems `01`, `02`, `03` (Zero Shared Code):**
  1. **Problem 02 (`3 <= k <= 18` + Galois Descent over `Q(sqrt(2),sqrt(3),sqrt(5))`):** Independently verified all `155,565` ordered cells across all 6 coverings (`k in {4, 5, 7, 11, 13, 17}`): `0` survivors and `irredundant = True` on all 6. Galois descent Lemma 3 (`K` totally real, `Gal(K/Q) = (Z/2Z)^3` forces `N = M^2` and `alpha = +- m*sqrt(d)` with `d | 30`) and all 8 divisor branches are algebraically sound.
  2. **Problem 01 (`k = 4`, `M = 24`, `P_5 = {13, 73, 101, 137, 99990001}`) - Adversarial Strengthening (`N2`):** Problem 01 only proved minimality among the 10 prime divisors of `10^24 - 1`. Our oracle exhaustively tested **every smaller modulus `M in {1, ..., 23}`** using ALL prime divisors `p > 5` of `10^M - 1` (certified via Sorenson-Webster deterministic primality + product equality) and proved `p01_adversarial_M_lt_24_any_cover = False` (`M=16` reaches `1` surviving unordered triple; `M=8, 12` reach `2`; `M=20` reaches `3`). Thus **`M = 24` is the TRUE GLOBAL MINIMUM TORUS MODULUS** for `n^4 = 10^a + 10^b + 10^c + 1`!
  3. **Problem 03 (All `k >= 3` via `K_0(10) = 7725` + 973-Prime Registry):**
     - **Verbatim Constant Audit:** Verified Laurent (2008, Cor. 2, Table 1: `m=10, C_2=25.2, +0.38`) and Bugeaud (2002, Thm. 2) / BBM (2013, Thm. 3.3: `C=66.8` general, `C=53.6` multiplicatively independent, `+0.64`, `4 log m`, `(log m)^4` denominator).
     - **Zero-Float Exact Rational Interval Certification:** Because `0.99971` sits only `0.00029` below `1`, we audited `q = 7727` with rigorous outward-rounded rational `ln` intervals (`10^-18` precision, zero floats): `theta(7727, 11) + beta_1(7727) in [0.999707, 0.999708] < 1` **UNCONDITIONALLY**.
     - **Minor Proof Slip Found (Non-Fatal):** In `all_powers_digit_sum4_proof.tex` line 179 (Subcase `c >= 2`), the proof asserts `a > q*c` from `y >= 10^c + 1`. For large `c` (e.g. `c = 5, q = 7727`), exact Bernoulli upper bound `(1 + 10^-5)^7727 < 100000/92273 < 11/10` shows `(10^c+1)^q < 10^(cq) + 10^(cq-1)`, so `a = q*c` is not ruled out by magnitude alone; however, `4 * 10^(cq-1) < 10^(cq) < y^q < 4 * 10^a` unconditionally forces `a >= q*c` (`c/a <= 1/q`), leaving `beta_2(7727) <= 0.13875` and Theorem 1 completely intact.
     - **Pillar IV CSV Audit:** Exact SHA-256 match, `973/973` primes in `[19, 7723]` (`0` gaps, `0` dupes), `4,945` pairwise distinct witness primes, and clean-room `0`-survivor verification of both single-prime closures (`q=83, p=4649, M=7`; `q=1069, p=62003, M=29`) plus `q in {29, 41, 61}`.
  4. **Universal Base-`B` Digit-Sum-4 Classification (`N2`):**
     - **One-Line Mod-8 Universal Obstruction Theorem:** For EVERY base `B == 1 (mod 8)` (`B = 9, 17, 25, ...`), `s_B(n^k) != 4` for ALL `k >= 3` and ALL `n >= 0` (since `s_B(N) == N (mod B-1)` forces `n^k == 4 (mod 8)`, impossible because `{r^k mod 8} subset {0,1,3,5,7}` for all `k >= 3`).
     - **Exact Small-Base Sweep (`B in 5..25`):** cleanly partitions bases into:
       - Universal mod-8 killed: `B in {9, 17, 25}` (`B == 1 mod 8`).
       - Small-witness admitting: `B = 5 (2^3=8)`, `B = 7 (2^4=16)`, `B = 8 (3^4=81)`, `B = 13 (2^4=16)`, `B = 15 (2^5=32)`, `B = 16 (4^3=64)`, `B = 18 (6^4=1296)`, `B = 21 (4^3=64)`, `B = 24 (3^3=27)` (plus infinite parametric family `B = n^k - 3`).
       - Non-trivial zero-witness open targets (siblings of solved `B = 10, 12`): `B in {6, 11, 14, 19, 20, 22, 23}`.
- **Novelty & Disposition:** **`N2`** for Global `M=24` Minimality + Base-`B == 1 (mod 8)` Theorem + Zero-Float Rational Certification of `K_0(10)=7725` -> **`ESCALATE_TO_PROVER`** (target: `Moissanite-Labs/math0` compact pure-`Init` `k=5` hand-verifiable `{41, 271}` + `B == 1 (mod 8)` universal obstruction + `M=24` minimality); strict **`SOP-23` `HOLD_NO_PR`** on `Dr-Logvinovich` repo (zero external PR/issue).

---

## 2. SOP-27 Recursive "Why?" T1-T4 Peel

| Domain | T1 (Symptom / Implementation) | T2 (Representation Choice) | T3 (Structural Roofline) | T4 (Invariant / Exact Obstruction) |
| :--- | :--- | :--- | :--- | :--- |
| `chrom7` Part VI | 4-color boundary crossings break `b(P,Q) = b(P',Q')` | Lifting `F_2` cocycle to `Z` over 3-color graph `G x G` | Defect `D(e,f) in {0, +-2}` vanishes iff contact rule holds; `m=3` unique | Antipodal `H(x+1/2, 1/2) = -H(x, 1/2)` forces `A == 2 (mod 4)` for odd winding; Euclidean opposite-spoke involution guarantees non-vanishing cut-pair `(alpha_-, alpha_+)` |
| Matrix-Sign `L^2` (Budnitz / Jarlebring-Amsel 6.4) | Uniform `L^2` cubic misses equioscillation | Equal-weight / Lebesgue norm vs dual quadrature weights | 1D nullspace of `(n-1) x n` odd-Vandermonde matrix forces `p_j r(x_j) ~ (-1)^(j-1)/(x_j prod |x_j^2-x_k^2|)` | Equal weights force `|r(x_{n-1})|/|r(x_n)| > 1` at EVERY odd degree `2n-3 >= 3`; exact inverse-odd-Vandermonde weights restore `2n`-point equioscillation identically |
| `chi^(2)` Photonics (`quantum-noise`) | AI cavity optimization stalls 44% / 4.1x short | Cooperativity `C = 4g^2/(k1 k2) > 1` proxy vs true splitting threshold | `|2,0>` decays at `k1` (`2x` single-photon amplitude rate) while `|0,1>` decays at `k2/2`; `L` is invariant on 2-photon coherences | Exact splitting ellipse `4*k1^2 + k2^2 < 16*g^2` (`4x` `k1` penalty) & EP2 `2*sqrt(2)*g = |k1 - k2/2|` strictly dominate `C > 1` |
| MDM & MTPC (`yuzhaouoe`) | Greedy MDM ordering collapses; FF-MTP speculative acceptance stalls | Confidence-prior PUCT & rank-`r` CP vs BTree/HMM factorization | Argmax marginal traps hide global modes behind lower-confidence pivots; cross-cut matricization rank caps CP acceptance | PUCT wastes `Omega(1/c^2)` visits at low `c`; CP speculative acceptance satisfies exact Holder roof `alpha <= (r/R)^(1-1/n)` |
| Base-`B` Digit-Sum-4 (`Dr-Logvinovich`) | Mod-9 fails when `3 nmid k`; `0.99971` analytical margin looks fragile | 3D modular torus `(Z/M Z)^3` & composite `m=10` Bugeaud bound | `M < 24` leaves `>= 1` survivor on `(Z/M Z)^3`; `B == 1 (mod 8)` kills all `k >= 3` at `M = 1` | Exact rational enclosure `[0.999707, 0.999708] < 1` at `q=7727`; global minimum torus modulus `M=24` for `k=4`; universal mod-8 wall for `B == 1 (mod 8)` |

---

## 3. SOP-22 Unlock Horizon (`U-1..U-5`) & Prover Escalation Queue

- **`U-1` (Immediate Pure-`Init` Lean 4 Prover Target - `math0`):** **Universal Odd-Degree Matrix-Sign Weight-Duality Theorem** (`p_j r(x_j) ~ (-1)^(j-1)/(x_j prod |x_j^2 - x_k^2|)`) + equal-weight impossibility for all `n >= 3` + exact inverse-odd-Vandermonde equioscillation restoration + exact `k=3` (degree-5) straight-line bound + `chrom7` Part VI Discrete Stokes / `m=3` uniqueness / `A == 2 (mod 4)` / involutive cut-pair obstruction.
- **`U-2` (Immediate Pure-`Init` Lean 4 Prover Target - `diffusion` / `weft-loom`):** Unified **Non-Normal / Discrete-Order Obstruction Package**: exact `chi^(2)` Lindblad 2-photon splitting ellipse `4*k1^2 + k2^2 < 16*g^2` + EP2 + cooperativity separation (`diffusion`), exact McDiffuSE 3-slot confidence-trap & PUCT `Omega(1/c^2)` law (`diffusion`), and exact MTPC Holder CP-rank speculative acceptance ceiling `(r/R)^(1-1/n)` + BTree rank-2 vs CP rank-2 separation (`weft-loom`).
- **`U-3` (Medium Horizon - `math0`):** Formalize Base-`B == 1 (mod 8)` universal digit-sum-4 obstruction + `k = 5` 2-prime `{41, 271}` 3D torus proof (`125` cells, instant pure-`Init` `decide`!) + open sibling base `B = 6` or `B = 11` torus-cover search.
- **`U-4` (Longer Horizon):** Exact symbolic `Z[d]` proof of the continuous Lebesgue `k = 3` (odd degree 5) max-error-at-`d` theorem across all `d in (0, 1)` (generalizing Budnitz's degree-3 `R(d)` polynomial certificate to degree 5).
- **`U-5` (Longer Horizon):** Exact determination of `N_min(1, 5, 8)` inside `[2049, 4096]` for ternary square-free arithmetic progressions without `native_decide`.

---

## 4. Per-Portal Verdicts Summary

| Portal | Novelty | Verdict | SOP-23 Status |
| :--- | :--- | :--- | :--- |
| Portal 1: `chrom7` Part VI Re-Entry | `N2` | `ESCALATE_TO_PROVER` (`math0`, companion to `#681`) | `HOLD_NO_PR` on `openai/math` |
| Portal 2A: `budnitz` `least-squares-sign-approximation` | `N2` | `ESCALATE_TO_PROVER` (`kernels`/`math0` universal odd-deg weight duality + `k=3` deg-5) | `HOLD_NO_PR` on `budnitzjacob-design/*` |
| Portal 2B: `budnitz` Cayley / SqFree / Erdos-470 / Erdos-885 | `N0` (verified clean) | `HOLD_NO_PR` (audit receipts archived) | `HOLD_NO_PR` on `budnitzjacob-design/*` |
| Portal 3A: `quantum-noise` `chi^(2)` 2-Photon Splitting | `N2` | `ESCALATE_TO_PROVER` (`diffusion`, Lindblad ellipse + EP2) | `HOLD_NO_PR` (blog/external) |
| Portal 3B: `yuzhaouoe` McDiffuSE (`2602.12586`) & MTPC (`2511.11346`) | `N2` | `ESCALATE_TO_PROVER` (`diffusion` + `weft-loom`) | `HOLD_NO_PR` (arXiv/external) |
| Portal 4: `Dr-Logvinovich` `01`/`02`/`03` + Base-`B` Classification | `N2` (global `M=24` minimality + `B == 1 mod 8` + zero-float `7727` cert + line-179 note) | `ESCALATE_TO_PROVER` (`math0`, compact `k=5` + `B == 1 mod 8`) | `HOLD_NO_PR` on `Dr-Logvinovich/*` |
