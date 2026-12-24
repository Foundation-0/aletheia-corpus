# Strike 17 Round 1: Hall-Operator Equivalence, Universal Odds-Ratio Spectral Wall, Signed-vs-Positive Gap, and Rank-r Grassmannian Cut Wall in Matrix Completion

**Verification receipt:** `verify_strike17_hall_completion.py` (pure Python stdlib, exact `fractions.Fraction`, `0` bare `assert`s): `63/63` PASS, `6/6` planted faults caught, 3-mode R4 bit-identical stdout SHA-256 `664492be7685d365b40c1ebc1eac7685ca88a4be6c1e0e2df591a120e96df5da`.

---

## 1. Honest Law-4 Prior-Art Audit (`N0` vs `N1` vs `N2`)

| Component | Novelty | Prior art / exact provenance | What is genuinely added here |
| --- | --- | --- | --- |
| Rank-1 qualitative equivalence: Optimality <=> Weak Hall, Unique recovery <=> Weak Hall + Connectedness, Strict certificate <=> Strict Hall | `N0` | Wave 1A (`PORTAL_2612_05894_WHY_PEEL.md`), citing Cosse & Demanet (arXiv:1801.00368, 2018), Idel (arXiv:1609.06349, 2016), and Yan et al. (arXiv:2612.05894v1, 2026). | Exhaustive `4x4` (`65,536` masks x 3 profiles) + `3x3` (`512` masks x 4 profiles) exact censuses (`HO-1`). |
| Scalar Odds-Ratio Wall `||W||_{op}^2 >= a(1-b)/((1-a)b)` on empty biclique `S x T^c` | `N0` (core inequality) / `N1` (primal-dual Hellinger identity) | Haemers (1979, 1995) bipartite ratio bound & Alon-Chung (1988) Expander Mixing Lemma for empty bicliques `e(S, T^c) = 0`. | Application to arbitrary signed/complex nuclear-norm dual certificates + exact closed-form primal quadratic `||M(t)||_*^2 = 1 - 2t(a(1-b) - sqrt(a(1-a)b(1-b))) + t^2 a(1-b)` attaining Hellinger fidelity `sqrt(ab) + sqrt((1-a)(1-b))` at `t^* = 1 - 1/rho_odds` (`HO-1`). |
| Tight-cut distributive lattice & forced-zero crossing block `S^c x T` | `N0` (Dulmage-Mendelsohn) / `N1` (signed crossing dichotomy) | Classical Dulmage-Mendelsohn decomposition; Strike 12 (`RevPolytope` tight-set contraction). | Exact signed crossing threshold (`HO-2`): `Y_{S^c, T} = 0` is forced even for signed/complex subgradients iff `min(|S^c|, |T|) = 1`, whereas `min(|S^c|, |T|) >= 2` admits an exact `(|S^c|-1)(|T|-1)`-dim family of nonzero signed crossing subgradients (`4x4` exact witness at `eps = 1/2`). |
| Signed weights beating nonnegative Markov weights on symmetric uniform graphs (`FDLA < FMMC`) | `N0` (symmetric uniform) / `N1` (weighted/asymmetric bipartite matrix completion + KKT + parity law) | Xiao & Boyd (2004, *Systems & Control Letters*, FDLA) vs Boyd, Diaconis & Xiao (2004, *SIAM Review*, FMMC). | Extension to non-symmetric rectangular/bipartite nuclear-norm dual certificates (`u != v`, singular values), KKT orthant-boundary necessity (`Z^+` must hit `0` with `mu > 0`), exact weighted `3x3` phase transition `p_c = 1/3` (`2x` gap speedup), non-symmetric `3x3` `Q(sqrt(3))` triple separation, and `K_{1,d}^+` even/odd cut parity theorem (`HO-3`). |
| Symmetric BIBD spectral gap vs cycle `C_{2m}` Cheeger gap | `N0` (spectra) / `N1` (Odds-Ratio sharpness dichotomy) | Classical BIBD incidence spectra (`A A^T = (k-lam)I + lam J`) & Cheeger inequality. | Unified exact saturation theorem: EVERY symmetric `(v, k, lam)`-BIBD (`K_{m,m}-M`, Heawood `PG(2,2)`, `PG(2,3)`) saturates the single-vertex Odds-Ratio Wall with 0 gap, whereas `C_{2m}` exhibits unbounded `Theta(m)` Cheeger-square separation (`HO-4`). |
| **Rank-`r` Grassmannian Odds-Ratio Wall, Resolvent-Order Loewner Matrix Hall, Single-Cell Saturation, & Universal Rank-1 Primal Descent** | **`N2` candidate** | Davis-Kahan principal angles / single-entry leverage bounds exist in random completion, but the exact non-commuting matrix odds-ratio variational supremum `sup_{x in R^S, y in R^{T^c}} |x^T U V^T y| / (||(I-P)x|| ||(I-Q)y||) = ||Odds(A_S)^{1/2} Odds(B_T)^{-1/2}||_{op}`, resolvent equivalence `Odds(B)-Odds(A) = (I-B)^{-1}(B-A)(I-A)^{-1}`, and universal rank-1 primal descent `Delta = -(E_S U c)(E_{T^c} V d)^T` at arbitrary rank `r` were not found in prior art. | Full derivation + exact-`Q` verification on ultra-incoherent non-commuting `6x2` `(U_6, V_6)` across all 36 single-cell masks and 124 cuts (`HO-5`). |
| **Rank-2 Phase Transition: Non-Sufficiency of Strict Loewner Matrix Hall (Pure-`Q` Certificate) & Perron-Frobenius Mandatory Negativity** | **`N2` candidate** | No prior exact-`Q` variational counterexample separating Strict Loewner Matrix Hall + tangent feasibility from nuclear-norm optimality at rank 2, nor the Perron-Frobenius `>= r+1` distinct-ratio mandatory negativity theorem, was found in prior art. | Explicit pure-`Q` certificate `(Dq, Lq, Rq)` on 4-regular `Circ6(0,1,2,3)` (`24 > 20 = dim T`, 100% strict Loewner Hall, yet `||P_{T^perp}(Y)||_{op} >= 1.2517 > 5/4 > 1`) + 6-line Perron-Frobenius proof (`HO-6`). |

---

## 2. Theorem `HO-1`: Rank-1 Hall-Operator Equivalence, Primal-Dual Hellinger Law, & Exact `3x3` / `4x4` Censuses

Let `u in R_{>0}^m`, `v in R_{>0}^n` (`||u||_2 = ||v||_2 = 1`), `a_i = u_i^2`, `b_j = v_j^2`, mask `Omega <= [m] x [n]`, target `M = u v^T` (`||M||_* = 1`), and `T = {u x^T + y v^T}`. For any non-empty proper `S subset [m]` with `T_S = N_Omega(S)`, set `a = sum_{i in S} a_i`, `b = sum_{j in T_S} b_j`, and `rho_odds(S) = sqrt(a(1-b)/((1-a)b))`.

### 2.1 Exact Primal-Dual Quadratic Nuclear-Norm Law
1. **Dual Wall (signed or complex `Y`):** For ANY real/complex `Y` with `supp(Y) <= Omega` and `P_T(Y) = u v^T` (`Y v = u, Y^T u = v`), setting `W = Y - u v^T`, `x_perp = u|_S - a u`, `y_perp = v|_{T_S} - b v`:
   `x_perp^T W y_perp = a(1 - b)`, `||x_perp||_2^2 = a(1-a)`, `||y_perp||_2^2 = b(1-b)`, hence
   `||P_{T^perp}(Y)||_{op}^2 >= a(1 - b) / ((1 - a) b) = rho_odds(S)^2`.
2. **Exact Closed-Form Primal Descent along `Delta = - u|_S (v|_{T_S^c})^T` (`Delta_Omega = 0`):**
   On `span{u|_S, u|_{S^c}} x span{v|_{T_S}, v|_{T_S^c}}`, `M(t) = u v^T + t Delta` reduces to the `2 x 2` matrix
   `A(t) = [[sqrt(ab), (1-t)sqrt(a(1-b))], [sqrt((1-a)b), sqrt((1-a)(1-b))]]`,
   with `||A(t)||_F^2 = 1 - t(2 - t) a(1-b)` and `det(A(t)) = t sqrt(a(1-a)b(1-b)) >= 0` for `t >= 0`. Therefore:
   $$\|M(t)\|_*^2 = \|A(t)\|_F^2 + 2\det(A(t)) = 1 - 2t\Big(a(1-b) - \sqrt{a(1-a)b(1-b)}\Big) + t^2 a(1-b).$$
   - **Hall violated (`a > b`, `rho_odds(S) > 1`):** Minimized uniquely at `t^* = 1 - 1/rho_odds(S) > 0`, giving the exact Hellinger/Bhattacharyya fidelity:
     `||M(t^*)||_* = sqrt(ab) + sqrt((1-a)(1-b)) < 1`.
     At the purely rational step `t_rat = (a - b) / (2 a (1 - b)) in (0, t^*)`, `||M(t_rat)||_*^2 < 1` reduces to the exact `Q`-inequality `4 a(1-a)b(1-b) < (2 - t_rat)^2 a^2 (1-b)^2`.
     Example `(a, b) = (2/3, 1/3)` on `3x3`: `rho_odds = 2`, `t^* = 1/2`, `||M(1/2)||_*^2 = 8/9 < 1` (verified in exact `Q`).
   - **Tight Hall cut (`a = b`, `rho_odds(S) = 1`):** The linear term vanishes identically and `||M(t)||_*^2 = 1 + t^2 a(1-a) > 1` for all `t != 0` (positive second-order curvature `+t^2 a(1-a)`!).

### 2.2 Complete Trichotomy & Exhaustive `3x3` (`512`) and `4x4` (`65,536`) Censuses
Every connected Weak-Hall mask uniquely recovers `M = u v^T` (ZERO connected Weak-Hall non-unique minimizers exist in ANY dimension `(m, n)`): by Wave 1A's balanced SVD identity `0 = ||X||_* - 1 = (1/2) sum F_{ij} ||p_i/u_i - q_j/v_j||^2`, every vertex meets a positive flow edge forcing `||r_i|| = ||c_j|| = 1`, whence EVERY observed edge (even forced-zero edges with `F_{ij} = 0`) satisfies `r_i . c_j = 1 => r_i = c_j`, and connectivity forces `X = u v^T`. Disconnected Weak-Hall masks (`disc_weak`) are always optimal and NEVER unique (component sign flip `X_-` preserves `||X_-||_* = 1`).

| Grid & Weights `(a / b)` | Covered | Connected | Unique (`conn_weak`) | Strict (`sigma_2^* < 1`) | Boundary-Unique (`tight`) | Conn. Fail (`primal_descent`) | Disc. Weak (Non-Unique Opt) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3x3` `(1,1,1)/3` sym | `265` | `205` | `196` | `34` | `162` (`82.7%`) | `9` (`9/9` cert) | `51` |
| `3x3` `(1,4,4)/9` sym | `265` | `205` | `144` | `54` | `90` (`62.5%`) | `61` (`61/61` cert) | `23` |
| `3x3` `(3,3,3)/(1,4,4)` | `265` | `205` | `91` | `91` | `0` (`0.0%`) | `114` (`114/114` cert) | `0` |
| `4x4` `(1,1,1,1)/4` sym | `41,503` | `36,317` | `33,853` | `6,785` | `27,068` (`80.0%`) | `2,464` (`2464/2464` cert) | `3,970` |
| `4x4` `(1,2,3,4)/10` sym | `41,503` | `36,317` | `17,295` | `8,795` | `8,500` (`49.1%`) | `19,022` (`19022/19022` cert) | `608` |
| `4x4` `(5,5,5,5)/(2,4,6,8)` | `41,503` | `36,317` | `15,945` | `14,325` | `1,620` (`10.2%`) | `20,372` (`20372/20372` cert) | `54` |

---

## 3. Theorem `HO-2`: Tight-Cut Distributive Lattice, Strike-12 DAG Cascade, & Signed Crossing Subgradients

1. **Distributive Lattice & Strike-12 Bridge:** Under Weak Hall, `L_tight = {S <= [m] : a(S) = b(N_Omega(S))}` is closed under union and intersection (`a(S_1 u S_2) + a(S_1 n S_2) = b(N(S_1)) + b(N(S_2)) >= b(N(S_1 u S_2)) + b(N(S_1 n S_2))`). Verified across `100%` of all `162 + 90 + 27,068 + 8,500 + 1,620 = 37,440` tight connected masks! Just as in Strike 12 (`RevPolytope` tight-set contraction), the join-irreducibles induce a block-triangular condensation DAG where every backward crossing block `S^c x T` is forced to `F_{S^c, T} = 0` in EVERY nonnegative feasible flow `F >= 0`.
2. **Signed Crossing Subgradient Dichotomy (`N1`):** For ANY real/complex subgradient `Y` (`supp(Y) <= Omega`, `Y v = u, Y^T u = v, ||Y||_{op} = 1`) on a tight cut `(S, T)`:
   Cauchy-Schwarz equality in `a = <v|_T, Y^T u|_S> <= sqrt(b) sqrt(a) = a` forces `Y^T u|_S = v|_T` and `Y v|_T = u|_S`, which implies BOTH **`Y_{S^c, T} v|_T = 0`** AND **`(Y_{S^c, T})^T u|_{S^c} = 0`**.
   - If `min(|S^c|, |T|) = 1` (covering ALL `3x3` tight-cut masks!): `Y_{S^c, T} = 0` is forced even for arbitrary signed/complex subgradients.
   - If `min(|S^c|, |T|) >= 2` (minimal size `4x4`!): `Y_{S^c, T}` spans an exact `(|S^c|-1)(|T|-1)`-dimensional space of nonzero signed crossing subgradients.
   - **Exact `4x4` witness (`u = v = (1/2, 1/2, 1/2, 1/2)`, `S = T = {0, 1}`):** `Y(eps) = [[1/2, 1/2, 0, 0], [1/2, 1/2, 0, 0], [eps, -eps, 1/2, 1/2], [-eps, eps, 1/2, 1/2]]` has singular values `{1, 1, 2|eps|, 0}`, so for `eps = 1/2`, `||Y(1/2)||_{op} = 1` (`||W(1/2)||_{op} = 1`), `P_T(Y) = u v^T`, and ALL 4 forced-zero crossing entries are nonzero (`+/- 1/2`)!

---

## 4. Theorem `HO-3`: Signed-vs-Positive Optimal Spectral Gap (`sigma_2^* < sigma_2^+`) & Negative-Self-Loop 2x Acceleration

Inside the Strict-Hall cone, compare `sigma_2^+ = inf_{Y >= 0, supp<=Omega, Yv=u, Y^T u=v} ||Y - u v^T||_{op}` (positive Sinkhorn/Markov routing; `Y Y^T` is isospectral to the Strike-14 2-step reversible Markov chain `P = K L` with `L = K^*`) against `sigma_2^* = inf_{Y real, supp<=Omega, Yv=u, Y^T u=v} ||Y - u v^T||_{op}`.

1. **KKT Orthant-Boundary Necessary & Sufficient Condition:** Because `||D_u^{-1} Z D_v^{-1} - u v^T||_{op}` is convex in `Z`, any strictly positive optimum `Z^+ > 0` on all of `Omega` is automatically globally optimal over signed `Z`. Hence **`sigma_2^* < sigma_2^+` can occur ONLY if every positive optimum `Z^+` hits zero (`Z^+_{i_0, j_0} = 0`) on some observed edge `(i_0, j_0) in Omega` with strictly positive KKT multiplier `mu_{i_0, j_0} > 0`**. Deleting `(i_0, j_0)` leaves `sigma_2^+` invariant while eliminating the negative-weight over-relaxation pump!
2. **Exact `3x3` Weighted Star Phase Transition (`p_c = 1/3`, Minimal Witness!):** On `[[1,1,1],[1,1,0],[1,0,1]]` with `a = b = (p, (1-p)/2, (1-p)/2)`:
   - Optimal hub self-loop weight: `Z_{11}^* = t^*(p) = p(3p - 1)/(1 + p)`.
   - `p >= 1/3` (including uniform `p = 1/3`, explaining `0/34` signed gaps on uniform `3x3`!): `t^*(p) >= 0`, so `sigma_2^+ = sigma_2^* = (1 - p)/(1 + p) = rho_odds(p)`.
   - `0 < p < 1/3`: `t^*(p) < 0`! Positive routing clamps at `Z_{11}^+ = 0` (`sigma_2^+ = (1 - 2p)/(1 - p)`), while negative hub self-loop `Z_{11}^* < 0` pumps extra mass onto `(1, 2), (1, 3)` and drops `sigma_2^*` all the way to `rho_odds(p) = (1 - p)/(1 + p)`!
   - **Exact rational witness `p = 1/9` (`u = v = (1/3, 2/3, 2/3)`):** `Z_{11}^* = -1/15` (`Y_{11}^* = -3/5`), giving **`sigma_2^+ = 7/8 = 0.875 > 4/5 = 0.800 = sigma_2^* = rho_odds`** (gap `3/40`, `1.6x` spectral-gap speedup; asymptotically `(1 - sigma_2^*)/(1 - sigma_2^+) = 2(1 - p)/(1 + p) -> 2x` as `p -> 0^+`!). Removing edge `(1, 1)` leaves `sigma_2^+ = 7/8` unchanged while locking `sigma_2^* = 7/8 > 4/5 = rho_odds`.
3. **Exact Non-Symmetric Bipartite `3x3` Separation (Beyond `Xiao-Boyd 2004`!):** On `mask = [[1,1,0],[1,0,1],[1,1,1]]` with unequal margins `a = (1/3, 1/3, 1/3)`, `b = (1/9, 4/9, 4/9)` (non-symmetric `Y`, singular values `(5+9t)/(4 sqrt(3))` and `|1 - 27t|/4`):
   - Exact `Q(sqrt(3))` triple strict separation at `Z_{31}^* = -(8 sqrt(3) - 7)/117 < 0`:
     `rho_odds = sqrt(2/5) = 0.632456 < sigma_2^* = (6 sqrt(3) - 2)/13 = 0.645562 < sigma_2^+ = 5/(4 sqrt(3)) = 0.721688`.
   - Certified purely rationally at `t = -1/17`: `||W(-1/17)||_{op}^2 = 3969/9488 < 25/48 = (sigma_2^+)^2`.
4. **Uniform `K_{1, d}^+` (`n = d + 1`) Even/Odd Parity Theorem:** For all `d >= 3`, `t^*(d) = -(d - 2)/(d + 2) < 0` yields `sigma_2^*(K_{1, d}^+) = d/(d + 2) < (d - 1)/d = sigma_2^+(K_{1, d}^+)` (`2d/(d+2) -> 2x` gap speedup!):
   - Even `d = 2m >= 4`: `rho_odds = d/(d + 2) = sigma_2^* < sigma_2^+` (e.g., `d = 4`: `2/3 = 2/3 < 3/4`).
   - Odd `d = 2m + 1 >= 3`: strict triple separation `rho_odds = sqrt((d - 1)/(d + 3)) < sigma_2^* = d/(d + 2) < sigma_2^+ = (d - 1)/d` (minimal uniform witness `4x4` `K_{1,3}^+`: `1/sqrt(3) < 3/5 < 2/3`!).

---

## 5. Theorem `HO-4`: Sharpness Dichotomy of the Odds-Ratio Wall (Symmetric BIBDs vs Cycles `C_{2m}`)

1. **Universal Symmetric BIBD Exact Saturation:** For ANY symmetric `(v, k, lam)`-BIBD (`A A^T = (k - lam) I + lam J`, `lam(v - 1) = k(k - 1)`), the uniform certificate `Y = (1/k) A` achieves `sigma_2^2 = (k - lam)/k^2`, while the single-vertex cut (`|S| = 1, |T| = k`) has `rho_odds^2 = (v - k)/((v - 1) k) = (k - lam)/k^2`. Thus **`sigma_2^* = sigma_2^+ = rho_odds = sqrt(k - lam)/k` with ZERO gap** (verified in exact `Q` on `K_{m,m} - M` for `m = 3..5`, Heawood `PG(2, 2)` `(7, 3, 1)` at `sqrt(2)/3`, and `PG(2, 3)` `(13, 4, 1)` at `sqrt(3)/4`).
2. **Unbounded Cheeger-Square Cycle Separation:** On `C_{2m}` (`m >= 4`), `sigma_2^* = sigma_2^+ = cos(pi/m)` (`1 - sigma_2 = Theta(1/m^2)`), while `rho_odds(C_{2m}) = sqrt((m - 2)/(m + 2))` (even `m`) or `(m - 1)/(m + 1)` (odd `m`) (`1 - rho_odds = Theta(1/m)`). Verified in exact `Q` on `C_6` (`1/4 = 1/4`), `C_8` (`1/2 > 1/3`), `C_{12}` (`3/4 > 1/2`), with `(1 - rho_odds)/(1 - sigma_2) ~ 4 m / pi^2 -> +infinity`.

---

## 6. Theorems `HO-5` & `HO-6`: Universal Rank-`r` Grassmannian Cut Wall, Loewner Non-Sufficiency, & Perron-Frobenius Mandatory Negativity

Let `M = U Sigma V^T` have rank `r >= 1` (`U^T U = V^T V = I_r`, `P = U U^T`, `Q = V V^T`). For any empty block `S x T^c <= Omega^c`, set `A_S = U_S^T U_S`, `B_T = V_T^T V_T`, and Grassmannian cotangent-squared operator `Odds(X) = X (I_r - X)^{-1} = cot^2 Theta`.

### 6.1 Theorem `HO-5` (Universal Rank-`r` Grassmannian Odds-Ratio Wall & Primal Descent)
1. **Exact Variational Supremum:** Because `x^T W y = -x^T (U V^T) y` on `R^S x R^{T^c}` and `ker(U_S^T)` increases `||(I - P)x||_2` without changing `x^T U V^T y`, for EVERY real or complex `Y` with `supp(Y) <= Omega` and `P_T(Y) = U V^T`:
   $$\|P_{T^\perp}(Y)\|_{\mathrm{op}}^2 \;\ge\; \sup_{\substack{x \in \mathbb{R}^S,\; y \in \mathbb{R}^{T^c}}} \frac{|x^T (U V^T) y|^2}{\|(I-P)x\|_2^2 \, \|(I-Q)y\|_2^2} \;=\; \lambda_{\max}\!\Big(\mathrm{Odds}(A_S)\,\mathrm{Odds}(B_T)^{-1}\Big) \;=\; \left\|\mathrm{Odds}(A_S)^{1/2}\,\mathrm{Odds}(B_T)^{-1/2}\right\|_{\mathrm{op}}^2.$$
2. **Resolvent-Order Equivalence:** Since `Odds(B) - Odds(A) = (I_r - B)^{-1} (B - A) (I_r - A)^{-1}`, the Grassmannian Wall is `<= 1` iff **Weak Loewner Matrix Hall** `A_S <= B_T` holds, and `< 1` iff **Strict Loewner Matrix Hall** `A_S < B_T` holds.
3. **Exact Single-Cell Saturation (`|S| = 1, |T^c| = 1`):** For any missing cell `(i, j)`, the wall equals `|(U V^T)_{ij}| / sqrt((1 - P_{ii})(1 - Q_{jj}))`, and is saturated with exact equality on `[m] x [n] \ {(i, j)}` by `Y = U V^T - ((U V^T)_{ij}/((1-P_{ii})(1-Q_{jj}))) (I-P)e_i ((I-Q)e_j)^T` (verified across all `36/36` single-cell deletions of `(U_6, V_6)` in exact `Q`!).
4. **Universal Rank-1 Primal Descent:** Whenever ANY cut violates `A_S <= B_T`, taking `c = (I_r - A_S)^{-1} z, d = B_T^{-1} z` (`z^T (Odds(A_S) - Odds(B_T)) z > 0`) constructs a **rank-1** perturbation `Delta = -(E_S U c)(E_{T^c} V d)^T` (`Delta_Omega = 0`) with `D||M||_*(Delta) < 0` (verified in exact `Q` on `Circ6(0,1,3)`!).

### 6.2 Theorem `HO-6` (Sharp Rank-1 vs Rank-2 Phase Transitions)
1. **Strict Loewner Matrix Hall Fails to Suffice at Rank 2 (Exact-`Q` Certificate):**
   Take the ultra-incoherent (`mu = 13/12`), exact-rational `6 x 2` orthonormal pair `U_6 = [(1,3),(2,-3),(2,3),(3,2),(3,-2),(3,-1)]/6` and `V_6` (permuted by `[3,0,5,1,4,2]` and rotated by `(3/5, 4/5)` so `A_S` and `B_T` do not commute), on the 4-regular circulant mask `Circ6(0,1,2,3)` (`24` edges `> 20 = dim T`):
   - All `112/112` non-empty zero-block cuts (`|T| < 6`) pass **Strict Loewner Matrix Hall** (`B_T - A_S > 0` AND `lambda_max(Odds(A_S) Odds(B_T)^{-1}) < 1`, max wall `0.837555 < 1`), and all `12/12` full-`T` cuts satisfy `I_2 - A_S >= 0` (exact `Q`).
   - `P_T(Y) = U_6 V_6^T` IS feasible on `Circ6(0,1,2,3)` (explicit rational solution `Y_feas` verified in exact `Q`).
   - Yet our explicit exact-`Q` variational factorization triple `(Dq, Lq, Rq)` satisfies `Dq_Omega = 0`, `P_{T^perp}(Dq) = Lq Rq^T` identically, and `(||Lq||_F^2 + ||Rq||_F^2)/2 < -<U_6 V_6^T, Dq> = 3999/4000`, proving purely in `Q` (zero floats!) that **`||P_{T^perp}(Y)||_{op} >= 1.251704 > 5/4 > 1`** for every real/complex `Y` and `U_6 V_6^T` is NOT a nuclear-norm minimizer!
2. **Perron-Frobenius Mandatory Negativity at Rank `r >= 2`:**
   If `col(U), col(V)` contain positive unit vectors `u_1 > 0, v_1 > 0` (`u_1 = U c_1, v_1 = V c_1`) and an orthogonal direction `v_2 = V c_2 perp v_1` whose coordinate ratio `v_{2, j}/v_{1, j}` takes `k >= r + 1` distinct values (as in `U_6`, which has `6 >= 3` distinct `u_2/u_1` ratios), then NO nonnegative matrix `Y >= 0` (even on the complete graph `K_{m,n}`!) can be a strict dual certificate (`||P_{T^perp}(Y)||_{op} < 1`): Cauchy-Schwarz equality forces `v_2/v_1` constant on each connected component of `supp(Y)`, splitting `supp(Y)` into `>= r + 1` disconnected blocks and forcing at least `r + 1` unit singular values (`||P_{T^perp}(Y)||_{op} = 1`).

---

## 7. Candidate Zero-Mathlib Lean 4 Theorem List (Round 2 `Astra 6.3` -> Round 3 `Opus 5.6`)

Every theorem below requires ONLY finite-dimensional rational/real inner products and `Fin m -> Rat` algebra (zero Mathlib, zero `native_decide`):
1. `odds_ratio_spectral_wall_rank1`: for any `u, v : Fin m -> Rat`, `Y` supported on `Omega` with `Y v = u, Y^T u = v`, and zero block `S x T^c`, `(a*(1-b))^2 <= ||W||_{op}^2 * (a*(1-a)) * (b*(1-b))` (via `x_perp^T W y_perp = a(1-b)`).
2. `tight_cut_lattice_closed`: `a(S_1) = b(N(S_1))` & `a(S_2) = b(N(S_2))` + Weak Hall `=>` `S_1 union S_2` and `S_1 cap S_2` are tight.
3. `tight_cut_signed_crossing_orthog` & `tight_cut_4x4_nonzero_crossing`: `Y_{S^c, T} v|_T = 0` & `(Y_{S^c, T})^T u|_{S^c} = 0` on any tight cut, plus exact `4x4` `eps = 1/2` nonzero crossing witness (`||Y||_{op} <= 1` via `I - Y^T Y = L L^T` rational Cholesky!).
4. `signed_beats_positive_3x3_star`: exact `3x3` `u = v = (1/3, 2/3, 2/3)` proof that `||W_sgn||_{op}^2 <= 16/25 < 49/64 <= ||W_pos||_{op}^2` for EVERY nonnegative feasible `Y >= 0` (by 4-fold symmetrization + antisymmetric test vector `(0, 1, -1)`!).
5. `uniform_star_parity_wall`: exact `4x4` `K_{1,3}^+` witness `1/3 < (3/5)^2 < (2/3)^2`.
6. `bibd_odds_ratio_saturation`: algebraic identity `(v - k)/((v - 1)*k) = (k - lam)/k^2` whenever `lam*(v - 1) = k*(k - 1)`, instantiated on Heawood `PG(2, 2)` and `PG(2, 3)`.
7. `rank_r_resolvent_odds_identity` & `rank_r_single_cell_saturation`: `(I - B)^{-1} (B - A) (I - A)^{-1} = Odds(B) - Odds(A)` and exact single-cell saturation at arbitrary `r`.
8. `rank2_strict_loewner_not_sufficient`: exact-`Q` verification of `(U_6, V_6)` on `Circ6(0,1,2,3)` (`112/112` strict Loewner cuts + `P_T(Y_feas) = U_6 V_6^T` + variational factorization `P_{T^perp}(Dq) = Lq Rq^T` proving `(||Lq||_F^2 + ||Rq||_F^2)/2 < -<U_6 V_6^T, Dq>`!).
9. `rank_r_perron_frobenius_mandatory_negativity`: weighted Cauchy-Schwarz forcing `v_2/v_1` constant on components of `supp(Y)` for any `Y >= 0` with `Y v_1 = u_1, Y^T u_1 = v_1, Y v_2 = u_2`.
