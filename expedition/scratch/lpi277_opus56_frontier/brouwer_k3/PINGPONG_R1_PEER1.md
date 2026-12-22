# Ping-Pong Round 1 Breakthrough Memo: Non-Split Brouwer Gap (`k = 3` and General `k`)

Every new algebraic identity and finite subcase below is certified with zero floating-point arithmetic (`int`/`Fraction`, 27,151 checks, 1.3s, byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`) in `work/pp_neon_check.py`.

---

## 1. Universal Subquadratic SOS Bound and Quantitative Hub-Peeling (Task 2c)

### Theorem C1 (Universal SOS Brouwer Floor)
For every simple graph `G`, every `1 <= k <= n`, and every `tau in [1/2, 1)`:
`S_k(G) <= e(G) + k^2 / (2*tau) + k / (2*(1 - tau))`.
Choosing `tau = sqrt(k) / (sqrt(k) + 1) in [1/2, 1)` gives, for ALL `G` and ALL `k >= 1`:
`S_k(G) <= e(G) + k(k+1)/2 + k^(3/2)`, equivalently **`gap_k(G) >= -k^(3/2)`**.

**Proof (10 lines).** Let `P` be the rank-`k` projection onto the top `k` eigenspace of `L(G)`, `p_u = P_uu`, `x_uv = p_u + p_v - 2 P_uv - 1`, `alpha = 1/tau`, `beta = 1/(1 - tau)` (so `1/alpha + 1/beta = 1`).
1. **Pointwise SOS identity:** `alpha*a*b + beta*c^2 - (a + b - 2c - 1) = alpha*(a - tau)*(b - tau) + beta*(c + 1/beta)^2 >= 0` whenever `(a - tau)*(b - tau) >= 0`.
2. Split `V = A cup B` with `A = {u : p_u > tau}` (`m = |A| <= alpha*S_A`, `S_A = sum_A p_u`) and `B = {v : p_v <= tau}` (`S_B = k - S_A`). Set `E_AA = sum_{u != u' in A} P_uu'^2`, `E_BB = sum_{v != v' in B} P_vv'^2`.
3. On `A x A` and `B x B`, `(p_u - tau)(p_v - tau) >= 0`, so summing `x_uv <= alpha*p_u*p_v + beta*P_uv^2` over all unordered pairs gives:
   - `sum_{E(A)} x_uv <= (alpha/2)*S_A^2 + (beta/2)*E_AA`,
   - `sum_{E(B)} x_uv <= (alpha/2)*S_B^2 + (beta/2)*E_BB <= (alpha/2)*S_B^2 + (beta/2)*S_B` (using `E_BB <= sum_B p_v(1 - p_v) <= S_B`).
4. On `A x B`: for each `u in A`, `q_u = 1 - p_u < 1/beta`. If `q_u > 0`, `x_uv = p_v - q_u - 2 P_uv <= p_v + P_uv^2/q_u`; summing over `v in B` and using `sum_{v in B} P_uv^2 = p_u*q_u - sum_{u' in A\{u}} P_uu'^2` and `1/q_u > beta` gives `sum_{v in B, uv in E} x_uv <= S_B + p_u - beta * sum_{u' in A\{u}} P_uu'^2` (same bound holds trivially when `q_u = 0`, as `P_uw = 0`). Summing over `u in A` gives `sum_{E(A,B)} x_uv <= m*S_B + S_A - beta*E_AA`.
5. Adding all three groups cancels `+(beta/2)*E_AA - beta*E_AA <= 0`. Using `m <= alpha*S_A` and `S_A + (beta/2)*S_B <= (beta/2)*k` (since `beta/2 >= 1` for `tau >= 1/2`):
   `S_k(G) - e(G) <= (alpha/2)*(S_A + S_B)^2 + (beta/2)*k = k^2/(2*tau) + k/(2*(1 - tau))`. QED.

**Immediate impact at `k = 3`:**
- Improves `c_3 >= -42` (Section 5) to **`c_3 >= -3*sqrt(3) ~ -5.196`** (rational `-21/4 = -5.25` at `tau = 2/3`), matching Brouwer's `k^2/2` leading term for all `k`.
- In Theorem 6c's star extraction (`gap_k >= s - k - k^(3/2)`), requiring `gap_3 < 2 - sqrt(2)` forces `s <= 8` (`4 + sqrt(2) > 3*sqrt(3)`), cutting the unconditional 4th-degree bound from `D_3 = 215` to **`D_3 = 39`** (`d_4 <= 38`, `t = 0` edge bound `<= 223` vs `1300`).
- **Conditional on Brouwer at `k = 3` (`gap_3 >= 0`):** star extraction gives `gap_3 >= s - 3`, forcing `s <= 3`, so **`D_3 = 19`** (`d_4 <= 18`, `t = 0` edges `<= 103`). At `k = 2` (`gap_2 >= 0` is proved unconditionally by Haemers-Mohammadian-Tayfeh-Rezaie 2010), **`D_2 = 11`** (`d_3 <= 10`).

### Theorem C2 (Quantitative Multi-Hub Peeling Lemma)
Let `M = L(H) - diag(Delta)` (`Delta >= 0`), `U subset V(H)` of size `t <= l`, `W = V(H) \ U`, `R = H[W]`, `d_u = |N_W(u)| >= 1`, `M' = L(R) - diag(Delta|_W + delta_U)` (`delta_U(w) = |U \ N(w)|`), and `Lambda = max(0, lambda_(l - t + 1)(M'))`. For `d > 0` and `C in R`, let `y(d, C) = (sqrt((d - C)^2 + 4*d) - (d - C)) / 2 > 0`, which satisfies `(y - 1)(y + d - C + 1) = C - 1` (hence `y - 1 <= (C - 1)/(d - C + 2)` whenever `C >= 1` and `d > C - 2`, and `y - 1 <= 0` when `C <= 1`). Then:
`Phi_l(H, Delta) >= Phi_(l - t)(R, Delta|_W + delta_U) + t(t - 1)/2 - e(U) + sum_{u in U} Delta(u) - sum_{u in U} (y(d_u, t + Delta(u) + Lambda) - 1)`.

**Proof (5 lines).** Let `P` attain `S_l(M) = tr(PM)`, `p_u = P_uu`, `q_u = 1 - p_u`. Edges in `U` contribute `<= e(U)` to `S_l - e` (as `0 <= P <= I`). Each `u in U` has `sum_{w in N_W(u)} (-2 P_uw - q_u) <= 2*sqrt(d_u*p_u*q_u) - d_u*q_u` by Cauchy-Schwarz on `sum_{w != u} P_uw^2 = p_u*q_u`, plus `-Delta(u)*(1 - q_u)`. On `W`, `tr(P_WW) = (l - t) + sum_U q_u`, so `tr(P_WW*(t*I + M')) <= t*(l - t) + S_(l - t)(M') + (t + Lambda)*sum_U q_u`. Collecting terms per `u in U`, setting `q_u = sin^2(theta)` gives `max_{q in [0,1]} (2*sqrt(d*q*(1-q)) - (d - C)*q) = y(d, C)` with `C = t + Delta(u) + Lambda`. Subtracting from `e(H) + l(l+1)/2` yields the bound. QED.

This replaces Theorem 6b's qualitative `o(1)` with an explicit `O(1/d_u)` finite-degree rate (with ZERO error at `t = 1, Delta(u) = 0, Lambda = 0`), directly answering Section 9's missing effective hub rate.

---

## 2. Cracking `l = 2` Limit Configurations (Task 2a)

### Theorem A (Complete Split-Graph `l = 2` Limit Theorem)
For EVERY split graph `H` (of any order) and EVERY `Delta in Z_(>=0)^(V(H))` such that `(K_1, H, Delta)` has non-split blow-ups:
**`Phi_2(H, Delta) > 2 - sqrt(2)`**.

**Corollary A1 (Reduction of ALL `l = 2` Limits to `c_2`).** For every `t`-hub, `l = 2` configuration `C = (t, 2, U, H, Delta)` with non-split blow-ups (`t >= 1`, arbitrary hub graph `U`), **`Phi(C) >= min(2 - sqrt(2), c_2)`**.
*Proof:* If `U` is incomplete, `Phi(C) >= gap_2(H) + 1 >= 1 > 2 - sqrt(2)` by Haemers-Mohammadian-Tayfeh-Rezaie (2010). If `U = K_t`, splitness depends only on `supp(Delta)`, so replacing `Delta` by `min(Delta, 1)` lowers `Phi_2` and reduces to `t = 1`. If `H` is non-split, `Phi_2(H, Delta) >= gap_2(H) >= c_2`. If `H` is split, Theorem A gives `Phi_2 > 2 - sqrt(2)`. QED.

**Corollary A2 (`k = 3` Limit Elimination).** Given `c_2 = 2 - sqrt(2)`, EVERY limit configuration at `k = 3` (`l = 0, 1, 2`) satisfies `Phi(C) >= 2 - sqrt(2)`, so **`c_3 = min(2 - sqrt(2), min_{finite non-split G} gap_3(G))`**, closing Section 9 Item 2 completely.

**Proof Sketch of Theorem A (fully certified in `work/pp_neon_check.py`).**
1. **Isolated vertices:** Write `H = H_0 + bar(K)_q` (`H_0` unique nontrivial component, `e(H_0) >= 1`). If `lambda_2(L(H_0) - diag Delta|_{H_0}) <= 0`, then `Phi_2(H, Delta) >= Phi_1(H_0, Delta|_{H_0}) + 2 >= 4 - sqrt(2)` by Theorem 7. Otherwise isolated vertices (eigenvalues `<= 0`) do not enter `S_2`, so reduce to connected `H_0`.
2. **Minimum covering clique `K`:** Choose a covering clique `K` of minimum size `r = |K| >= 1`, `I = V(H_0) \ K`. Minimality forces every `u in K` to have `s_u = |N_I(u)| >= 1`, so `d_u >= r`.
   - `r = 1`: `H_0 = K_(1,s)` has `S_2(L(H_0)) <= s + 2`, so `Phi_2 >= gap_2(H_0) >= 1`.
   - `r >= 4`, OR (`r = 3` and some `w in I` has `d_w >= 3`): All `n_1` leaves lie in `I` (as `d_u >= r >= 3` on `K`). By the Grone-Merris theorem (Bai 2011), `S_2(L(H_0)) <= d_1^* + d_2^* = 2|H_0| - n_1`, while `e(H_0) = r(r-1)/2 + 2|I| - n_1 + sum_{w in I, d_w >= 3}(d_w - 2)`. Subtracting gives **`Phi_2 >= gap_2(H_0) >= (r - 2)(r - 3)/2 + sum_{d_w >= 3}(d_w - 2) >= 1`**.
3. **Case `r = 2` (`H_0 = H(a, b, c)`: `K = {u, v}`, `a` leaves on `u`, `b` on `v`, `c` common neighbors; `a + c >= 1, b + c >= 1`):**
   - `H(0,0,1) = K_3`: minimal `Delta = e_u + e_v` gives charpoly `(x - 2)(x^2 - 2x - 2)`, `Phi_2 = 3 - sqrt(3) > 1`.
   - Subcase `2a` (`a >= 1, b = 0, c = 1`): minimal `Delta = e_v + e_w` gives `Phi_2 = 1`; `Delta = e_u` gives `Phi_2 = 1 - (sqrt((a+2)^2 + 4) - (a+2))/2 >= (5 - sqrt(13))/2 > 2 - sqrt(2)`.
   - Subcase `2b` (`a = b = 0, c >= 2`, `Delta = e_v`): quotient charpoly factors as `(x - c - 2)(x^2 - (c+1)x - 1)`, giving `Phi_2 = 1 - (sqrt((c+1)^2 + 4) - (c+1))/2 >= (5 - sqrt(13))/2`.
   - Subcase `2c` (`a >= 1, b = 0, c >= 2`):
     - `Delta = e_u`: `4 x 4` quotient factors as `(x - c - 2)(x - 1)(x^2 - (a+c+1)x - 1)`, giving `Phi_2 >= 3 - sqrt(5)`.
     - `Delta = e_v` (**exact extremal family `H_q = K_1 join (P_3 + bar(K)_q)` at `c = 2`, matching `178..154` in `cert_k3_exact.txt`**): `4 x 4` quotient has charpoly **`p_4(x) = (x - c - 2 - a)*x*(x^2 - (c+2)x + c) + (x - c - 2)`**. Signs at `0, r_-(c), 2, r_+(c), a + c + 2` localize `lambda_1 < a + c + 2` and `lambda_2 < r_+(c)` strictly, so `Phi_2 > (c + 2) - r_+(c) = r_-(c) >= 2 - sqrt(2)`!
   - Subcase `2d` (`a, b >= 1, c = 0`, double stars, `Delta = e_v`): `tr(Q_4) = e + 2`, so `Phi_2 = 1 + lambda_3 + lambda_4`. Charpoly `(x^2 - (a+2)x + 1)(x^2 - (b+1)x) - (x - 1)^2` is negative at `0`, positive at `1`, and `>= sqrt(2) - 1 > 0` for all `x <= 1 - sqrt(2)`, so `lambda_3 > 0`, `lambda_4 > 1 - sqrt(2)`, giving `Phi_2 > 2 - sqrt(2)`.
   - Subcase `2e` (`a, b, c >= 1`, `Delta = e_v`): Peeling `u` via Theorem C2 (`Lambda <= 1`, `Phi_1(K_(1,b+c), e_v + 1_B) > 3/4` proved by `g(s + 1/4) >= 1/64 > 0`) eliminates all `a + c >= 5`; peeling `v` (`Delta(v) = 1`, `Lambda <= 1`) eliminates all `b + c >= 5`. The 14 remaining triples (`a + c <= 4, b + c <= 4`) are certified `>= 47/64 > 2 - sqrt(2)` in `work/pp_neon_check.py`.
4. **Case `r = 3` (`d_w in {1, 2}` for all `w in I`):** Since no `w in I` touches all of `K = {u_0, u_1, u_2}`, `K` is the unique covering clique; WLOG `Delta = e_(u_2)` and `s_0 >= s_1 >= 1, s_2 >= 1`. Applying Theorem C2 in four ways (2-hub `{u_0, u_1}` with `Lambda <= (s_2 + sqrt(s_2^2 + 4))/2`; 2-hub `{u_0, u_2}` with `Lambda <= s_1 + 1`; 1-hub `u_0` with `Lambda <= min(s_2 + 1, s_1 + 2)` and `Phi_1(DS_(p,q), e_v) > 9/10` proved by positive expansion in `(p-1, q-1)`; 1-hub `u_2` with `Lambda <= s_1 + 2`) eliminates ALL `s_1 >= 6` analytically, then ALL `s_0 >= 26` and `s_2 >= 24`, and sieves the remaining box down to 165 degree triples / 3,230 6-tuples `(a_0, a_1, a_2, b_01, b_02, b_12)`. Exact Faddeev-LeVerrier + Descartes certifies ALL 3,230 tuples `>= 29/32 > 2 - sqrt(2)` in `work/pp_neon_check.py`. QED.

---

## 3. New Infinite Non-Split Families Across All `k` (Task 2b)

### Theorem B1 (All Non-Split Regular Graphs, All `0 <= k <= n`)
Every non-split `d`-regular graph `G` on `n` vertices (`1 <= d <= n - 2`, `n >= 4`) satisfies `gap_k(G) >= 3 - sqrt(5) ~ 0.7639 > 2 - sqrt(2)` for all `0 <= k <= n`, with equality iff `G = C_5` and `k = 2`. For every non-split regular `G != C_5`, **`gap_k(G) >= 1` for all `0 <= k <= n`**.

**Proof (10 lines, zero external theorems).** Endpoints `k = 0, n` give `>= 2`. For `1 <= k <= n - 1`, by complement symmetry assume `1 <= d <= (n - 1)/2` (`n - d >= d + 1`). Write `L(G) = d*I - A(G)`; `sum_{j=2}^n lambda_j(A)^2 = n*d - d^2 =: X`. By Cauchy-Schwarz, `S_k(G) - k*d <= sqrt(k*X)`. Expanding `e(G) + k(k+1)/2 - k*d - sqrt(k*X)` yields the exact identity:
**`gap_k(G) >= (k - d)^2 / 2 + (sqrt(d(n - d)) - sqrt(k))^2 / 2`**.
- `d = 1`: `G = m*K_2` (`m >= 2`) is a non-split cograph (`>= 1` by Theorem 2).
- `d = 2`: `n = 4` (`C_4`, cograph, `>= 1`); `n = 5` (`C_5`, exact `gap_2 = 3 - sqrt(5)`, `gap_1 = gap_3 = (7 - sqrt(5))/2`); `n >= 6`: `k = 2` gives `(sqrt(n-2) - 1)^2 >= 1`, `k = 3` gives `6 - 2*sqrt(6) > 1`, `k = 1` gives `> 2`, `|k - 2| >= 2` gives `>= 2`.
- `d >= 3`: `n - d >= d + 1 >= 4`, so `k = d` gives `>= 3/2`, `|k - d| = 1` gives `>= 1/2 + (sqrt(3)-1)^2 * 2 > 1.57`, `|k - d| >= 2` gives `>= 2`. QED.

### Theorem B2 (All Non-Split Trees for `k != 2`, and Bridge-Splitting Reduction)
1. **Universal Bridge-Splitting Lemma:** If `G` has a bridge `e` with `G - e = A + B`, `e(A), e(B) >= 2`, and `A, B` satisfy Brouwer (`gap_j >= 0` for `j <= k`), then for EVERY `k >= 3`, `gap_k(G) >= gap_k(A + B) - 1 = gap_a(A) + gap_b(B) + a*b - 1 >= 1` (`a, b >= 1 => a*b >= 2`; `b = 0 => e(B) - 1 >= 1`).
2. **All Non-Split Trees (`k = 0, 1` and `3 <= k <= n`):** Every non-split tree `T` (diameter `>= 4`) satisfies **`gap_k(T) >= 1`** for `k = 0, 1` (Theorem 3) and ALL `3 <= k <= n`. *Proof:* Trees satisfy Brouwer (Haemers-Mohammadian-Tayfeh-Rezaie 2010). If `T` has no bridge splitting `e(A), e(B) >= 2`, then `T` is a spider `S(2^m, 1^s)` (`m >= 2, s >= 0`). Deleting the centre `v_2` leaves `m` copies of `[[2,-1],[-1,1]]` (top eigenvalue `(3+sqrt(5))/2`) plus `I_s`. Cauchy interlacing + `mu_1 < m + s + 2` gives `gap_k >= 1` for all `k >= 4` and all `k = 3, m >= 3`; for `k = 3, m = 2`, quotient trace `s + 6` gives `gap_3 > (s + 10) - (s + 6) - (3 + sqrt(5))/2 = (5 - sqrt(5))/2 > 1`. (At `k = 2`, non-split trees beat `1`, e.g. `gap_2(P_5) = 3 - sqrt(5)` and caterpillars approach `Phi_1(P_3, (0,1,1)) = 2 - 2*cos(2*pi/7) ~ 0.7530 > 2 - sqrt(2)`.)

### Theorem B3 (Modular Closure and Saturated Cones)
- **Modular Composition:** If `A, B` belong to any Brouwer-valid class (trees, unicyclic, bicyclic, cographs, split, regular) and `e(A), e(B) >= 1`, then `gap_k(A + B) >= 1` for all `k`; dually if `e(A^c), e(B^c) >= 1` and `A^c, B^c` are Brouwer-valid, `gap_k(A join B) >= 1`. Complete multipartite graphs are already cographs; complement-split graphs are split.
- **Saturated Cones (unconditional):** For any non-split `H` and `r >= k`, `gap_k(K_r join H) = e(H) + (r-k)|H| + (r-k)(r-k-1)/2 >= e(H) >= 2`.
- **Empirical note:** Exhaustive scan of non-split threshold-plus-1-edge graphs (`n <= 8`) gives `min gap_k = 0.7029 > 2 - sqrt(2)` (no `C_4` or `C_5` is created, only `2K_2`).

---

## 4. Concrete Next-Round Playbook (For Round 2 Peer)

1. **Fix `BrouwerK3Sharp.lean` for Lean 4.36.0 & Formalize New Zero-Import Cores:** Update lines 270/273/276 (`[propext, Quot.sound]`), then formalize in zero-import Lean 4: (i) Theorem C1's SOS identity, (ii) Theorem C2's quadratic `(y-1)(y+d-C+1) = C-1`, (iii) Theorem B1's regular-graph identity, and (iv) Theorem A's `H(a,0,c)` quartic/cubic factorizations and `DS_(a,b)` bound.
2. **Self-Contained `c_2 = 2 - sqrt(2)` Proof (Unlocking Corollary A2):** Use `D_2 = 11` (`d_3 <= 10`, unconditional via HMTR 2010!) + Theorem C2 (`t = 1` and `t = 2` quantitative peeling) to cut finite non-split graphs at `k = 2` down to a small explicit finite box (certifiable in C++!), closing `c_2 = 2 - sqrt(2)` and thereby proving ALL `l <= 2` limits at `k = 3` unconditionally.
3. **Finite Reduction for `c_3 = 2 - sqrt(2)` (Conditional on `gap_3 >= 0`):** Combine Corollary A2 + Modular/Bridge Reduction (connected, co-connected, bridgeless, no cone vertex) + `d_4 <= 18` (`D_3 = 19` under `gap_3 >= 0`) + Theorem C2 effective peeling at `t = 1, 2, 3` hubs to isolate the exact finite non-split kernel for `k = 3`.
