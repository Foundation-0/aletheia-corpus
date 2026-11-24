# Track S29 (`AUDIT-129` R3 / Portal 25): Terence Tao Live 2025–2026 Exact-Operator Quintet

**Track ID:** `TRACK-S29-AUDIT-129`
**Schema Version:** `1.0.0`
**Honest Law-4 Novelty Grade:** `N1` *(clean-room unified pure-$\mathbb{Z}/\mathbb{Q}$ exact-operator certification engine, exact Row-HNF ring-closure separation of $\mathbb{Z}$ vs. $\mathbb{Z}[1/2]$ vs. $\mathbb{Q}$, sequential copy-chain freshness & diff-pair linearity verification, live primal-dual 2-page rank-3 Shannon polymatroid tightness proof across all 8 canonical glues of `7/4`, pure-$\mathbb{Q}$ artanh rational enclosures for Odd Banks–Martin and the $p=2$ obstruction, exact 3-adic Syracuse stationary measures and live 2-adic Haar drift, and Uniform Zone-B hardened certification; all published theorems, bounds, and records strictly quarantined as `N0`)*
**Oracle Class:** `exact` (100% pure Python 3 stdlib, `0` floats in oracle/audit/certificate and `0` AST float literals across all `3/3` `.py` files — `test_tao_exact_operators_r5.py` intentionally exercises float-rejection negative controls via runtime `3 / 2` and JSON `"1.5"`, `0` bare `assert`s, `0` mathematical RNG calls — CSPRNG `secrets.token_hex(8)` used solely for collision-free atomic temp filenames in `tao_exact_operators_audit.py`, `0` third-party dependencies)

---

## 1. Executive Summary & Honest Law-4 Framing

Track S29 certifies five live exact-operator pillars drawn directly from Terence Tao's 2025–2026 research program (together with foundational 2014–2023 operators that directly feed those papers), executing every computation, proof check, linear solve, determinant, rational enclosure, and certificate digest strictly over exact $\mathbb{Z}/\mathbb{Q}$:

1. **Pillar 1 — Katz–Tao Sum–Difference Exponents, Conditional-Copy Shannon Certificates & Rational Complexity (`arXiv:2511.15135v1`, `arXiv:2611.19594v1`):** Zero-float conditional-copy Shannon LP certificate verifier enforcing strict container/mask bounds (`0 <= mask <= (1 << m) - 1`, even when multiplier is `0`), non-negative submodularity/monotonicity multipliers, nonzero atom and difference vectors (`ZERO_VECTOR_FORBIDDEN`), exact difference-pair linearity `dv == vecs[xi] - vecs[yi]` (`INVALID_DIFF_PAIR_VECTOR`), exact Row-Hermite-Normal-Form ring closure $\mathrm{cl}_R(T) = \mathrm{cl}_{\mathbb{Q}}(T)$ over $R \in \{\mathbb{Z}, \mathbb{Z}[1/2], \mathbb{Q}\}$ (with `diff_pairs` modeling the standard injective-difference reduction $H(X, Y \mid X - Y) = 0$), **sequential copy-chain freshness** (`(cl_o & cl_base) == cl_base` at step `0`, `cl_o == cum_cl` at step `>= 1` advancing `cum_cl = cl_ou`, `(cl_u & cl_g) == cl_g`, fresh copy target), exact closure-intersection and $\mathbb{Q}$-rank modularity ($\mathrm{rank}(\mathrm{cl}(O \cup U')) + \mathrm{rank}(\mathrm{cl}(G)) = \mathrm{rank}(\mathrm{cl}(O)) + \mathrm{rank}(\mathrm{cl}(U'))$ and $\mathrm{cl}(O) \cap \mathrm{cl}(U') = \mathrm{cl}(G)$), unique linear+diff-pair copy isomorphism $\phi_k$ on every copy step, and copy-derived equal-law verification on every caller-supplied `eq_group` (rejecting false theorems $H(X, Y) \le 0$, $H(X, Y) \le H(X)$, $H(Y) \le H(X)$, $H(X, Y) \le 2 H(X)$, $H(X) \le \frac{1}{2} H(X, Y)$, forged `diff_pairs`, and forged equal-law groups). Certifies **`11/6`** over $\mathbb{Z}$, **`7/4`** over $\mathbb{Z}[1/2]$ (failing closed over $\mathbb{Z}$), and trivial **`2`** over $\mathbb{Z}$, plus $PGL_2(\mathbb{Q})$ cross-ratio invariance, Tao rational complexity $D(\{0,1,\infty\}; a/b)$, and a **live pure-$\mathbb{Z}/\mathbb{Q}$ primal-dual 2-page rank-3 polymatroid tightness proof** across all `8/8` canonical 2-page glues of `7/4`.
2. **Pillar 2 — von Mangoldt Downward Markov Chains & Odd Banks–Martin (`arXiv:2605.00301v1`, `arXiv:1909.00804`):** Verifies the generalized kernel identity $\sum_{q \mid n} \Lambda_L(q) = L(n)$ across all `49` $\{2,3,5,7\}$-smooth integers $2 \le n \le 120$, proves squarefree saturation (`1` on `210`, $\Omega=2$) vs. prime-power leap slack (`23/30` and `7925799930620659238/9872377837458467625` on `180`, $\Omega=2$), connects exact primitive antichains `{6, 28, 496}` (`83/420` from `10416`) and `{12, 18, 20, 30, 42, 70, 945}` (`229/420` from `3780`) to Tracks `S22a`/`S22b`/`S25`, certifies Odd Banks–Martin monotonicity $f(\mathbb{N}_1) > f(\mathbb{N}_2) > f(\mathbb{N}_3)$ and Section 6 Eq. `(6.2)` local sub-invariance $\le 1$ on $Q=\{3,5,7\}$ via pure-$\mathbb{Q}$ 10-term artanh enclosures, and isolates the exact $2 \in Q$ obstruction ($\beta_2 = 2/(2-2)$ algebraic pole and $2\nu_0(2) > 1 > 3\nu_0(3)$).
3. **Pillar 3 — Collatz 3-Adic Syracuse Transfer & Gilbreath Obstructions (`arXiv:1909.03562`, `arXiv:2607.08712v1`):** Certifies the 2-adic parity-vector bijection on $\mathbb{Z}/2^k\mathbb{Z}$ ($k=1\dots 8$), exhaustively solves the Syracuse cycle equation $n = C(a)/(2^S - 3^k)$ over `350` compositions ($1 \le k \le 5, k \le S \le 2k$) finding unique positive cycle `[(1,1)]` and negative cycles `[(-5,2), (-1,1)]` plus direct certification of the 7-step negative cycle at `-17`, computes exact Gauss–Jordan stationary measures $\pi^*$ for the fine-scale 3-adic Syracuse Markov chain mod `9` (`6` states, `11x` max/min ratio, TV `= 5/18`) and mod `27` (`18` states, `23285/799` ratio, TV `= 181409/524286`), live-computes the exact asymptotic 2-adic Haar geometric drift `3/4 < 1` over `128` odd residues mod `256` and an exact finite telescoping identity, verifies Gilbreath's conjecture on the first `500` primes ($p_{500}=3571$), and reproduces three Chase–Hunter–Tao deterministic failure witnesses.
4. **Pillar 4 — Singer Sidon Sets, 2-Golomb Rulers, Gowers $U^2/U^3/U^4$ & Ruzsa (`arXiv:2610.36207v1`, `arXiv:2311.05762`, `arXiv:2601.00961v1`):** Constructs exact projective-plane Singer difference sets for $q \in \{2,3,4,5,7\}$ (including $\mathbb{F}_4$ for $q=4$) verifying `0` duplicate nonzero differences and the verbatim Carter–O'Bryant–Tao diameter bound $\mathrm{diam}(A) \ge k^2 - (189/100)k^{3/2}$ via integer-square elimination, certifies a `2`-Golomb ruler `[0,1,2,5,7]`, evaluates exact Gowers norms on $\mathbb{F}_2^4$ separating linear (`1,1,1`), bent (`1/16,1,1` with flat $|\widehat{f}| = 4$), and cubic (`11/32,11/32,1`) Boolean functions, and certifies exact Ruzsa triangle and Plünnecke–Ruzsa doubling bounds.
5. **Pillar 5 — Dyadic Navier–Stokes Blowup Barrier, DPTZ Eigenvector–Eigenvalue Identity & ETP Magmas (`arXiv:1402.0290`, `arXiv:1908.03795`, `arXiv:2512.07087v1`):** Proves exact energy conservation ($\sum X_n B_n = 0$), positive-cone boundary inwardness, and the exact weighted Lyapunov blowup identity $\frac{d}{dt}\sum \mu^n X_n^2 = 2\sum \lambda^n \mu^n (\mu-1) X_n^2 X_{n+1} > 0$ on the Katz–Pavlović/Tao dyadic shell operator; verifies Denton–Parke–Tao–Zhang and its adjugate/Schur cross-check across all `9/9` ($3\times 3$) and `16/16` ($4\times 4$) eigenpair-minor pairs of rational Householder matrices $Q D Q^\top$; and exhaustively certifies four Equational Theories Project finite magma countermodels separating Law 1689 (central groupoid), associativity, commutativity, idempotence, and mediality.

---

## 2. Exact Verified Receipts Across All Five Pillars

### Pillar 1 — Katz–Tao Entropy Certificates, Ring-Closure Separation & Live 2-Page Tightness Proof

| Check | Ring | Exact Certified Result | Law-4 Attribution |
|---|---|---|---|
| Katz–Tao `11/6` (`6 H(X-Y) <= 4 H(X)+4 H(Y)+3 H(X+Y)`) | $\mathbb{Z}$ | `exponent="11/6"`, `cl_Z == cl_Q`, `3` copy steps (`3/3` unique isos), `70/70` `eq_groups` proved from copy maps, `11` dual rows, `residual=0`, weights `["2/3","2/3","1/2"]` | Theorem `N0` (Katz–Tao / `2611.19594v1`); pure-$\mathbb{Q}$ HNF + copy-iso certifier `N1` |
| Katz–Tao `7/4` (`4 H(X-Y) <= 2 H(X)+2 H(Y)+2 H(X+Y)+H(X+2Y)`) | $\mathbb{Z}[1/2]$ | `exponent="7/4"`, `cl_{Z[1/2]} == cl_Q`, `2` copy steps (`2/2` unique isos), `270/270` `eq_groups` proved from copy maps, `6` dual rows, `residual=0`, weights `["1/2","1/2","1/2","1/4"]` (rejects over $\mathbb{Z}$ with `RING_CLOSURE_MISMATCH`) | Theorem `N0` (Katz–Tao / `2611.19594v1`); exact $\mathbb{Z}$ vs. $\mathbb{Z}[1/2]$ separation `N1` |
| Trivial bound `SD({0,inf}; -1) <= 2` | $\mathbb{Z}$ | `exponent="2"`, `0` copy steps, `2` dual rows (`1` submod + `1` mono), `residual=0`, weights `["1","1"]` | Standard `N0`; monotone-row control `N1` |
| Ring-closure separation witnesses | $\mathbb{Z} \subsetneq \mathbb{Z}[1/2] \subsetneq \mathbb{Q}$ | $y \notin \mathrm{span}_{\mathbb{Z}}\{x,x+2y\}$, $y \in \mathrm{span}_{\mathbb{Z}[1/2]}\{x,x+2y\}$; $y \notin \mathrm{span}_{\mathbb{Z}[1/2]}\{x,x+3y\}$, $y \in \mathrm{span}_{\mathbb{Q}}\{x,x+3y\}$ | Exact HNF algebraic separation `N1` |
| $PGL_2(\mathbb{Q})$ cross-ratio invariance | $\mathbb{P}^1(\mathbb{Q})$ | $(0,1;\infty,-1) = 2$, $(0,\infty;1,-1) = -1$ invariant under `4` Möbius maps `{(2,3,5,7),(1,-1,1,1),(3,-2,1,4),(0,1,1,0)}` | Classical `N0` (`2511.15135v1`) |
| Tao rational complexity $D(\{0,1,\infty\}; a/b)$ | $\mathbb{Q}$ | Slopes `[-1, 2, 3, -2, 3/2, 5/3, 7/4, 13/8]` $\mapsto$ `[0, 1, 2, 1, 2, 3, 3, 4]` via $\min\{D \ge 0 : \max(|a|,b) \le 2^D\}$ | Definition `N0` (`2511.15135v1` Def. 1.1) |
| **Live 4-slope 2-page rank-3 primal-dual tightness proof** | $\mathbb{Z}[1/2]$ | Live-verified closed-form primal Shannon polymatroid $h_0(A) = 4\operatorname{rank}_{\mathbb{Q}}(\mathrm{cl}(A)) - n_{\mathrm{dp}}(\mathrm{cl}(A))$ on all `100` closed sets of `P0` (`7/4` tight, `p0_primal_closed_sets_verified == 100` gated in `all_verified`) AND live 5D integer lifts for all `8/8` canonical rank-3 2-page glues spanning all 4 strata of `P0`: `G1_2pair_z0z1` (`17` atoms, `506` closed sets, `cap=14`), `G2_2pair_z0z2` (`17`, `512`, `cap=14`), `G3_1pair_z1_y2` (`19`, `782`, `cap=13`), `G4_1pair_z1_t2` (`19`, `762`, `cap=13`) via full 5D elementary monotonicity + submodularity + all `5` copy identities, and `G5_syz4_y0s1y2s3`, `G6_syz4_t0t1y2s3`, `G7_syz4_t0s1t2s3`, `G8_ind3_s0s1s3` (`cap=12`, $h_0(G)=12=h_0(P_0)$) via exact linear projection $h(A) = h_0(\pi(A))$ with `primal_lower_bound` and `four_slope_2page_best_achieved` computed directly from evaluated `Fraction` ratios; ALL `8/8` certified `rank_modular_5d=true`, `primal_lower_bound="7/4"`, `tight_at_7_4=true`. Published 3-slope records strictly credited as `N0` (Farnamfar `152/83` 5-page, `2762/1509` 18-page). | Live pure-$\mathbb{Z}/\mathbb{Q}$ primal-dual obstruction theorem `N1` |

*Scope note on `diff_pairs`:* In Katz–Tao entropy proofs (`arXiv:2611.19594v1`), each `(dv, xi, yi)` models the standard injective-difference reduction $H(X_i, Y_i \mid X_i - Y_i) = 0$ (so knowing the linear form $X_i - Y_i$ determines both $X_i$ and $Y_i$ inside the closure operator), and `verify_shannon_certificate` explicitly verifies `dv == vecs[xi] - vecs[yi]` on every entry.

### Pillar 2 — von Mangoldt Downward Markov Chains & Odd Banks–Martin

- **Generalized Kernel Identity:** Verified $\sum_{q \mid n} \Lambda_L(q) = L(n)$ across all **`49`** $\{2,3,5,7\}$-smooth integers $2 \le n \le 120$ for both $L_{\text{unif}}(p)=1$ and the exact rational log table $L_{\text{dec}} = \{2: 693/1000,\, 3: 1099/1000,\, 5: 1609/1000,\, 7: 1946/1000\}$.
- **Squarefree Saturation vs. Prime-Power Leap Slack ($\Omega = 2$):**
  - Squarefree $n = 210$ ($\Omega=2$ antichain $\{6,10,14,15,21,35\}$, size `6`): hitting probability **`1`** under both $L_{\text{unif}}$ and $L_{\text{dec}}$.
  - Non-squarefree $n = 180 = 2^2 \cdot 3^2 \cdot 5$ ($\Omega=2$ antichain $\{4,6,9,10,15\}$, size `5`): prime-power leaps $p^2 \mapsto 1$ bypass $\Omega=2$, yielding strict slack **`23/30`** ($L_{\text{unif}}$) and **`7925799930620659238/9872377837458467625`** ($L_{\text{dec}}$).
- **Antichain Bridges to `S22a`/`S22b`/`S25`:**
  - Perfect-number primitive antichain $\{6, 28, 496\}$ from $\mathrm{lcm}=10416$ (uniform $L$ on $\{2,3,7,31\}$): hitting probability **`83/420`**.
  - Primitive-abundant antichain $\{12, 18, 20, 30, 42, 70, 945\}$ from $3780$ (uniform $L$ on $\{2,3,5,7\}$): hitting probability **`229/420`**.
- **Odd Banks–Martin ($Q=\{3,5,7\}$, `arXiv:2605.00301v1` Sec. 6):** Using 10-term exact pure-$\mathbb{Q}$ artanh enclosures $\ln_{\mathrm{lo}}(p) < \ln p < \ln_{\mathrm{hi}}(p)$ with $\beta_p = p/(p-2)$ (`beta_3 = 3`, `beta_5 = 5/3`, `beta_7 = 7/5`), certified:
  - $f_{\mathrm{lo}}(\mathbb{N}_1) > f_{\mathrm{hi}}(\mathbb{N}_2)$ and $f_{\mathrm{lo}}(\mathbb{N}_2) > f_{\mathrm{hi}}(\mathbb{N}_3)$;
  - Section 6 Eq. `(6.2)` local sub-invariance upper bound $\le 1$ across every $m \in \mathbb{N}_2(Q) \cup \mathbb{N}_3(Q)$.
- **Exact $2 \in Q$ Obstruction:**
  - Lemma 6.1 weight $\beta_p = p/(p-2)$ hits an exact zero-denominator pole at $p = 2$ (`beta_2_denominator_p_minus_2 = 0`);
  - Certified $2\nu_0(2) = 1/\ln 2 > 1$ (lower bound $> 1$) vs. $3\nu_0(3) = 1/\ln 3 < 1$ (upper bound $< 1$);
  - Honest Remark 6.3 note: $2$ is Erdős-strong at $k=1$, so $f(\mathbb{N}_1(\{2,3\})) > f(\mathbb{N}_2(\{2,3\}))$ still holds (`remark63_k1_erdos_strong_Q23_holds=true`), while Lichtman (`arXiv:1909.00804`, `N0`) proved full monotonicity of $f(\mathbb{N}_k)$ fails at $k=6$ on all primes.

### Pillar 3 — Collatz 3-Adic Syracuse Transfer, Live 2-Adic Haar Drift & Gilbreath Obstructions

- **2-Adic Parity-Vector Bijection:** Verified bijectivity on $\mathbb{Z}/2^k\mathbb{Z}$ for every $k \in \{1,\dots,8\}$.
- **Syracuse Cycle Equation $n = C(a)/(2^S - 3^k)$:** Exhaustively checked all `350` compositions with $1 \le k \le 5, k \le S \le 2k$:
  - Unique positive cycle: `[[1, 1]]`;
  - Negative short cycles: `[[-5, 2], [-1, 1]]`;
  - Direct exact certification of the 7-step negative cycle `[-17, -25, -37, -55, -41, -61, -91]` with 2-adic valuations `[1, 1, 1, 2, 1, 1, 4]` ($k=7, S=11$).
- **Exact 3-Adic Fine-Scale Syracuse Markov Chains & Live 2-Adic Haar Drift (`arXiv:1909.03562`):**
  - **Mod `9`** ($m=2$, `6` states, $\mathrm{ord}_9(2)=6$): exact Gauss–Jordan $\pi^* = \{1: 8/63,\, 2: 16/63,\, 4: 11/63,\, 5: 4/63,\, 7: 2/63,\, 8: 22/63\}$, exact row-stochasticity and zero stationary residual, `max/min = 11`, TV distance from uniform `= 5/18`.
  - **Mod `27`** ($m=3$, `18` states, $\mathrm{ord}_{27}(2)=18$): exact row-stochasticity and zero stationary residual, `min = 1598/262143`, `max = 46570/262143`, `max/min = 23285/799`, TV distance from uniform `= 181409/524286`.
  - **Live 2-Adic Haar Geometric Drift:** Evaluated directly over all `128` odd residues mod $2^8 = 256$, certifying exact truncated expectation $\mathbb{E}_{x\text{ odd mod }2^8}[\min(v_2(3x+1), 8)] = \mathbf{255/128} = 2 - 2^{-7}$ AND verifying the exact finite telescoping identity $(1 - \frac{1}{2})^2 \sum_{k=1}^{8} k 2^{-k} = \frac{1}{2} - \frac{10}{2^{10}}$, yielding the exact **asymptotic 2-adic Haar expectation** $\mathbb{E}_{\mu_2}[v_2(3x+1)] = 2$ and exact **asymptotic 2-adic Haar geometric drift** $3 \cdot 2^{-2} = \mathbf{3/4} < 1$ (this is the exact asymptotic 2-adic Haar geometric drift, not a finite-integer expectation; `N0` Tao `1909.03562` establishes almost-all boundedness in logarithmic density only — full Collatz remains open).
- **Gilbreath & Chase–Hunter–Tao Witnesses (`arXiv:2607.08712v1`):**
  - First `500` primes ($p_{500} = 3571$): left diagonal is all `1`s after `2`.
  - Deterministic failure witnesses: long zero-block `[2,3,5,7,9,11,13,15,25]` $\mapsto$ `[2,1,1,1,1,1,1,1,7]`; `{0,2}` block `[2,3,7,9,13,15,19]` $\mapsto$ `[2,1,3,1,1,1,1]`; `{0,3}` block `[2,3,9,12,18,21,27]` $\mapsto$ `[2,1,5,2,2,2,2]`.

### Pillar 4 — Singer Sidon Sets, 2-Golomb, Gowers $U^2/U^3/U^4$ & Ruzsa

| $q$ | Modulus $q^2+q+1$ | $k = q+1$ | Exact Singer Sidon Set | Diameter | Dup. Diffs | COT Bound $\mathrm{diam}(A) \ge k^2 - \frac{189}{100}k^{3/2}$ |
|---:|---:|---:|---|---:|---:|:---:|
| `2` | `7` | `3` | `[0, 1, 5]` | `5` | `0` | `PASS` |
| `3` | `13` | `4` | `[0, 1, 5, 11]` | `11` | `0` | `PASS` |
| `4` | `21` | `5` | `[0, 1, 4, 14, 16]` | `16` | `0` | `PASS` |
| `5` | `31` | `6` | `[0, 1, 14, 20, 24, 29]` | `29` | `0` | `PASS` |
| `7` | `57` | `8` | `[0, 1, 4, 12, 14, 30, 37, 52]` | `52` | `0` | `PASS` |

- **2-Golomb Ruler Witness:** `[0, 1, 2, 5, 7]` has exact `max_difference_multiplicity = 2`.
- **Exact Gowers Norms on $\mathbb{F}_2^4$:**
  - Linear $x_0$: $(U^2)^4 = 1$, $(U^3)^8 = 1$, $(U^4)^{16} = 1$;
  - Bent $x_0 x_1 + x_2 x_3$: flat WHT ($|\widehat{f}(\xi)| = 4$ for all `16` frequencies), $(U^2)^4 = 1/16$, $(U^3)^8 = 1$, $(U^4)^{16} = 1$;
  - Cubic $x_0 x_1 x_2$: $(U^2)^4 = 11/32$, $(U^3)^8 = 11/32$, $(U^4)^{16} = 1$.
- **Exact Ruzsa & Plünnecke–Ruzsa:** $|A-C|\cdot |B| = 125 \le 238 = |A-B|\cdot |B-C|$; doubling $K = |A+A|/|A| = 5/2$, $|2A - A| = 28 \le 375/4 = K^3 |A|$.

### Pillar 5 — Dyadic NS Blowup Barrier, DPTZ & ETP Magmas

- **Katz–Pavlović / Tao Dyadic NS Shell Operator (`arXiv:1402.0290`, $\lambda = 2, \mu = 3/2$):**
  - Exact energy conservation $\sum X_n B_n = 0$ on both rational shell profiles;
  - Exact weighted Lyapunov identity $\frac{d}{dt}\sum \mu^n X_n^2 = 2\sum \lambda^n \mu^n (\mu-1) X_n^2 X_{n+1} > 0$ with exact rational growth rates **`67621/53900`** and **`10379/200`**;
  - Exact positive-cone boundary inwardness ($X_2 = 0 \implies B_2 \ge 0$).
- **Denton–Parke–Tao–Zhang (`arXiv:1908.03795`):** Verified $|v_{i,j}|^2 \prod_{k \ne i}(\lambda_i - \lambda_k) = \det(\lambda_i I - M_j)$ and the exact adjugate/Schur identity $\det(\lambda I - M_j) = \det(\lambda I - A)[(\lambda I - A)^{-1}]_{jj}$ across all **`9/9`** pairs of the $3\times 3$ rational Householder matrix ($u=(1,2,2), \lambda=(1,4,9)$) and all **`16/16`** pairs of the $4\times 4$ matrix ($u=(1,1,2,2), \lambda=(1,3,7,13)$).
- **Equational Theories Project (`arXiv:2512.07087v1`) Finite Magma Separations:**
  - Order-4 central groupoid: Law 1689 `true`; associative `false` (`[0,0,2]`), commutative `false` (`[0,1]`), idempotent `false` (`[1]`), medial `false` (`[0,0,1,0]`).
  - Order-3 left-projection: associative/idempotent/medial `true`; commutative `false` (`[0,1]`), Law 1689 `false` (`[0,1,0]`).
  - Order-3 affine medial ($2x+2y \bmod 3$): commutative/idempotent/medial `true`; associative `false` (`[0,0,1]`), Law 1689 `false` (`[0,0,1]`).
  - Cyclic group $\mathbb{Z}_3$: associative/commutative/medial `true`; idempotent `false` (`[1]`), Law 1689 `false` (`[0,0,1]`).

---

## 3. R3 Hardening Closures, Uniform Zone-B Controls & Threat-Model Scope

### 3.1 R3 Closures (All 7 Combined Dual-Continent R2 Findings)

1. **`S29-R2-01` + `S29-R2-DS-02` (Sequential Copy-Chain Freshness):** `verify_shannon_certificate` enforces `(cl_o & cl_base) == cl_base` at `step_idx == 0` and `cl_o == cum_cl` at `step_idx >= 1` (advancing `cum_cl = cl_ou`), enforces `(cl_u & cl_g) == cl_g` (`COPY_GLUE_NOT_IN_SOURCE`), and requires every copy target atom to lie strictly outside `cl_o`, closing all three false-theorem exploits ($H(Y) \le H(X)$, $H(X, Y) \le 2 H(X)$, and $H(X) \le \frac{1}{2} H(X, Y)$) with dedicated regression tests.
2. **`S29-R2-DS-01` (Exact `diff_pairs` Vector Linearity):** Every `(dv, xi, yi)` entry in `verify_shannon_certificate` must satisfy `clean_dv == [vecs[xi][c] - vecs[yi][c] for c in range(dim)]` (`INVALID_DIFF_PAIR_VECTOR`), closing forged linear-form difference pairs.
3. **`S29-R2-DS-03` & `S29-R2-DS-04` (Zero-Vector & Degenerate-Polymatroid Guards):** `verify_shannon_certificate` rejects zero atom/diff vectors (`ZERO_VECTOR_FORBIDDEN`), and `verify_primal_7_4_polymatroid` validates `dim`, `cap >= 1`, `vecs` (`list`, `>= 4` nonzero entries), `dvecs` (`list`, nonzero entries), `copy_triples`, and `rhs_vals[0] > 0` (`DEGENERATE_POLYMATROID`) with typed `TaoOperatorsError` (zero raw `KeyError(0)` or `ZeroDivisionError`).
4. **`S29-R2-DS-05` (Derived Ratios & `100`-Set Gate):** `_probe_open_seam_4slope_2page` computes `primal_lower_bound` (linear projection branch) and `four_slope_2page_best_achieved` directly from evaluated `Fraction` ratios, and `verify_pillar1_katz_tao_entropy` gates `p0_primal_closed_sets_verified == 100` inside `all_verified`.
5. **`S29-R2-02` (RFC 8259 Int Parser, Atomic `dir_fd` PWD, Durable `0o600` Writer & `4,000`-Bit Alignment):** `_parse_bounded_int` rejects `"-0"` and leading zeros (`"00"`, `"007"`, `"-01"`), `_check_pwd_no_symlinks` walks absolute `PWD` atomically via `dir_fd` `O_RDONLY | O_DIRECTORY | O_NOFOLLOW` (zero `os.path.islink`), `write_regular_bytes_safe` implements the full `0o600` durable atomic writer below, and `MAX_RATIONAL_BITS = MAX_JSON_INT_BITS = 4_000` aligns oracle rational serialization with JSON validation.

### 3.2 Uniform Zone-B Controls & Honest POSIX Threat-Model Boundary

`tao_exact_operators_audit.py` enforces the full Uniform Zone-B Gold Standard:

- **Atomic Ancestor & Leaf I/O:** Strict concrete `pathlib.Path` check, NUL-byte and lone UTF-16 surrogate rejection, deleted-CWD `OSError` wrapping (`CWD_UNAVAILABLE`, `rc=2`), atomic `dir_fd` `PWD` symlink ancestor walk (`SYMLINK_ANCESTOR_FORBIDDEN`, `O_RDONLY | O_DIRECTORY | O_NOFOLLOW`), atomic per-component `dir_fd` `openat` (`O_RDONLY | O_DIRECTORY | O_NOFOLLOW`, handling both `ELOOP` and `ENOTDIR`), leaf `O_RDONLY | O_NOFOLLOW | O_NONBLOCK` + `fstat` `S_ISREG` + bounded streaming `os.read` (`1 <= max_bytes <= 64 MiB`, `65,536`-byte read chunks — handling `st_size == 0` procfs files like `/proc/kallsyms`, rejecting `1 << 100`/`10**18` with `INT_OUT_OF_RANGE`, and rejecting FIFOs, directories, and `/dev/null`).
- **Durable `0o600` Atomic Write & Honest Same-UID POSIX Boundary:** `write_regular_bytes_safe` validates `type(payload) is bytes` before opening any directory/temp fd, checks `os.lstat(..., dir_fd=dfd)` (`SYMLINK_FORBIDDEN`, `NOT_A_REGULAR_FILE`, `HARDLINK_FORBIDDEN` for `st_nlink > 1`), creates a `0o600` temp file in the **same `dfd`** using a `threading.Lock()`-guarded sequence + `secrets.token_hex(8)` with up to `32` `EEXIST` retries (`TEMP_EXHAUSTED` on exhaustion) via `O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_NONBLOCK`, writes the full buffer, calls `os.fsync(fd)`, re-checks `os.fstat(fd)` (`S_ISREG` and `st_nlink == 1`, rejecting temp-file hardlinking before commit), closes `fd`, commits atomically via `os.replace(tmp, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)`, and calls `os.fsync(dfd)` (with `finally` best-effort unlink of any uncommitted temp). *Honest POSIX threat-model boundary:* against a concurrent same-UID attacker with write permission to the same parent directory who races `os.link` between pre-check and `os.replace`, POSIX offers no atomic replace-if-`st_nlink==1` syscall; `os.replace` still never mutates the existing target inode in place — it atomically binds `leaf` to the freshly `fsync`-ed `0o600` inode while any pre-existing hardlink alias stays attached to the untouched prior inode (verified under live `16T`/`80T` concurrency, `520`-iteration `renameat2(RENAME_EXCHANGE)`, and `420`-iteration `os.link`/`os.unlink` race stress with `0` leaks, `0` clobbers, and `0` leftover temps).
- **Strict CLI, Serialization & Integer Bit/Digit Alignment:** Strict exact-`str` argv validation, flag-like and equals-syntax CLI path refusal (`--write --json`, `--write=--json`, `--check=--json`, `--write -` $\to$ `rc=2`, `0` files created), strict UTF-8 / LF-only / zero-BOM / duplicate-key / non-finite / float rejection, RFC 8259 ASCII-only integer validation in `_parse_bounded_int` (rejecting non-`str`, `""`, `"-"`, `"-0"`, `"00"`, `"007"`, `"-01"`, `"١٢"`, `"-١٢"`, `"²"`, `"+12"`, `"1_2"` with `TaoOperatorsError("INVALID_JSON_INT")`), `MAX_JSON_DEPTH = 64`, `MAX_RATIONAL_BITS = MAX_JSON_INT_BITS = 4_000`, and `MAX_JSON_INT_DIGITS = 1_205`. Because `2**4000 - 1` has `1,205` decimal digits (`<< 4,300` Python `int->str` limit), `format_fraction` and `canonical_json_bytes` never hit Python's 4,300-digit `ValueError`, and every `<= 4,000`-bit integer serialized by `canonical_json_bytes` round-trips cleanly through `parse_strict_json_text`; 1,205-digit inputs `>= 2**4000` pass `_parse_bounded_int` and fail closed in `_validate_json_tree` with `INT_BIT_LIMIT`.
- **Fail-Closed Verification (`--check`):** Enforces exact 64-character lowercase ASCII hex validation **before** `hmac.compare_digest`, fast-fails non-canonical bytes and SHA/structural tampers before replay, and in CLI `--check` (`full_replay=True`, default) performs full deterministic pure-$\mathbb{Q}$ oracle replay plus canonical-byte comparison and `_secondary_algebraic_crosscheck` (rejecting hollow/non-dict/null-section payloads with `TaoOperatorsError`, never raw `KeyError`/`TypeError`/`AttributeError`). Optional programmatic `full_replay=False` checks envelope keys/types/bounds, SHA-256 self-consistency, and the 28 summary invariants in `_secondary_algebraic_crosscheck` (lightweight sanity check, not a substitute for `full_replay=True`).

---

## 4. R3 Verification Gates & Frozen 5-File Manifest

All verification gates were executed sequentially (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`) after the final R3 edit across all 5 files:

- **5-Mode Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, `PYTHONHASHSEED=42 -B` without `-I`):**
  - Zero-arg & `--standalone --json`: bit-identical **`c432dd865fcc6d0dfc08029aa4b88f610360183dba868bd4e72f20325934df4e`** $\times 5$ (100% bit-identical R2 $\to$ R3, matching on-disk `0o600` `tao_exact_operators_certificate.json`, `payload_sha256: adf2721cb34d2e635a280f71b5571f7abc802c676ceea0706094183becd58fa0`, `certificate_sha256: 0435c065a2bf5668a5c0f8cc51570317a0535b9158d0a10c76afaadb4ce7ec1a`).
  - `--check tao_exact_operators_certificate.json`: bit-identical **`86a5e9c1715eac2077f986ffd65e732f2d772fac3255ac57fe887d9a54839292`** $\times 5$.
  - `test_tao_exact_operators_r5.py`: **`4/4 OK`** $\times 5$ (including all 7 R3 regression suites, `16T` distinct + `16T` same + `80T` burst concurrency, `520`-iteration `renameat2(RENAME_EXCHANGE)`, and `420`-iteration `os.link`/`os.unlink` race stress with `0` leaks, `0` clobbers, and `0` leftover temp files).
- **Live Default-CLI Mutation (`aletheia v2.0.0 mutate --max-mutants 0 --work-root . --add-cwd`):**
  - `tao_exact_operators_audit.py`: **`55/55` (`100.0%`, `survived=0`, `truncated=False`) KILLED**.
  - `tao_exact_operators_oracle.py`: **`119/119` (`100.0%`, `survived=0`, `truncated=False`) KILLED**.
  - **Combined:** **`174/174` (`100.0%`) KILLED**.
- **Exhaustive `SWAP + SUBCOND_DEL` AST `BoolOp` Sweep (`timeout=60`):**
  - `tao_exact_operators_audit.py`: **`42/42`** (`14/14` `SWAP` + `28/28` `SUBCOND_DEL`, `survived=[]`).
  - `tao_exact_operators_oracle.py`: **`141/141`** (`47/47` `SWAP` + `94/94` `SUBCOND_DEL`, `survived=[]`).
  - **Combined:** **`183/183`** (`61` `BoolOp` nodes, `100.0%`) KILLED.
- **Live `Track S19c` 3-Surface Zone-B Fuzzer:** **`23/23` CLI + `18/18` In-Memory (`full_replay=True`) + `18/18` In-Memory (`full_replay=False`) = `59/59` (`100.0%`, `bypasses=0`, `crashes=0`) `PASS`**.
- **Static & Hygiene Gates:** `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan --scripts tao_exact_operators_audit.py test_tao_exact_operators_r5.py` **`PASS`** (`5` files scanned, `2/2` R4, `0` findings, `unseeded_rng_warning_count=0`, `0` bare `assert`s, `0` AST float literals / `float()` / `.isdigit()` / `os.path.islink`, `0` personal-path leaks, `0` private-org leaks, `PYC=0`).

### Frozen 5-File Manifest (Code, Test & Certificate SHA-256)

| File | Lines | Bytes | Mode | SHA-256 |
|---|---:|---:|:---:|---|
| `tao_exact_operators_oracle.py` | `2142` | `89456` | `0o644` | `af7f07b25a4122c4aa1995ecaee4c7a1f6b281fc25485cab414cf8b3743d8a4a` |
| `tao_exact_operators_audit.py` | `603` | `25658` | `0o644` | `f21cfb9cbb23d3f5832c59eb7713d92c5342b7f8503e8ee7aea683671f6c5a58` |
| `test_tao_exact_operators_r5.py` | `1136` | `71851` | `0o644` | `9f8f60f1009668195fd9cb53a884b591052c7a748662fb11a6d8ab30c6958249` |
| `tao_exact_operators_certificate.json` | `1` | `9137` | `0o600` | `c432dd865fcc6d0dfc08029aa4b88f610360183dba868bd4e72f20325934df4e` |
| `TAO_EXACT_OPERATORS_REPORT.md` | *(self)* | *(self)* | `0o644` | *(report file)* |

---

## 5. Reproduction Commands

```bash
python3 -I -O -B -W error tao_exact_operators_audit.py --standalone --json
python3 -I -O -B -W error tao_exact_operators_audit.py --check tao_exact_operators_certificate.json
python3 -I -O -B -W error test_tao_exact_operators_r5.py
```
