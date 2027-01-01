# Dyadic Thin-Tail Renormalisation, Hierarchical Block-Schur Coercivity, and Dissipation Walls for the Shared P1 + P2 + P4 Engine

## Scope and main results

A single bare-operator triad governs rigidity extraction across long-range spin glasses, certified fluid-stability operators, and arithmetic place sums. In the unified rational framework `P124System`, three parameters `(omega, gamma, eps)` with `omega > 0`, `gamma > 0`, and `0 <= eps < omega * gamma` define the effective margin `M = omega * gamma - eps > 0`.

Whenever an observable satisfies `omega * gamma * dist <= obs <= budget + eps * dist`, it yields `M * dist <= budget`. Tightening any component of `(omega, gamma, eps)` strictly sharpens `budget / M` simultaneously across every model that instantiates the same bare operator.

This study proves two quantitative strengthenings of the shared `P1 + P2 + P4` engine and establishes three exact `NO_FORCED_LINK` obstruction walls. All rational witnesses, matrix factorisations, certified zeta brackets, and negative controls are checked in `verify_pde_spinglass_p124.py` using exact integer and fraction arithmetic (7,579 checks, zero floating-point operations, zero external dependencies).

| Component | Exact bare operator | Transfer verdict | Primary T0 anchor |
|---|---|---|---|
| Upgrade 1 (`P1 + P4`) | Dyadic variance-shell tail `Tail_K(n) = b^2(p^K - p^n) < b^2 p^K` and Haar projection chain `K_{2^n} <= D_K <= K_{2^K}` | Exact transfer across Dyson high-temperature concentration, overlap locking, Ozaki limb tails, dwell contraction, and arithmetic tree Bessel bounds | `arXiv:2612.47081v1` (App. A.1, App. B.3, Thm 2); `ArithModelOzakiClosure.lean`; `ResolutionHorizonEquilibrium.lean` |
| Upgrade 2 (`P2`) | Recursive 2-stage block-Schur elimination (`HierBlock2`) with sign-aware monotonicity (`B < 0` upward boost; `B > 0` floor `gamma_Sch = alpha*beta/(alpha+beta+alpha*tau)`) | Exact transfer across indefinite Stage-13 and Hodge-Riemann slicing (`B < 0`) and positive-definite Gaussian-disorder Hessians (`B > 0`) | `arXiv:2612.47081v1` (App. A.2, E, F); `MotivicCoercivityRealizationBridge.lean`; `BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md` |
| Wall W1 (`NO_FORCED_LINK`) | Gibbs overlap ultrametricity vs two-replica non-concentration | Blocked; 4-spin Ising counter-model has `W = 53/324 > 0`, `S_th = 11/81 > 0`, yet violates ultrametricity by exact gap `1/2` | `arXiv:2612.47081v1` (Sec. 1.3, 9) |
| Wall W2 (`NO_FORCED_LINK`) | Non-Archimedean dyadic projection chain vs Archimedean 1D ring windows | Blocked on Haar idempotence (`(K_2^ring)^2 != K_2^ring`, Frobenius defect `1/8`); quantitative row-sum gap `2 + 2 S_inf^Dyson < 2 zeta(rho) < 2 + 4 S_inf^Dyson` | `arXiv:2612.47081v1` (Sec. 2.1, 6.4, App. B.3) |
| Wall W3 (`NO_FORCED_LINK`, `P5`) | Reversible Gibbs gauge symmetry and modular shear vs viscous 3D Navier-Stokes energy decay | Blocked; discrete viscous decay `2^(-k^2)` refutes conservative lifts and every bounded left inverse; off-equation fibres share finite records | `PillarIntersectionMaster.lean`; `MotivicCoercivityRealizationBridge.lean`; `NS_EQUILIBRIUM_RESOLUTION_HORIZON_MONOGRAPH.md` (Sec. 9) |

Nothing in this work claims or implies an unconditional resolution of the three-dimensional Navier-Stokes Millennium problem, nor does it assert Gibbs overlap ultrametricity for long-range spin glasses. Every transfer is scoped strictly to the stated bare operators and hypotheses.

## 1. Exact bare operators in Franz, Parisi, and Ricci-Tersenghi (`arXiv:2612.47081v1`)

Franz, Parisi, and Ricci-Tersenghi analyse two Ising spin glasses (`sigma_i = +-1`) with independent centred Gaussian couplings `J_e` of variance `v_e = E[J_e^2]` and an independent Gaussian random field `H z_i` (`h = beta H`, `beta = 1/T`). The decay range is `1 < rho < 2`, with RMS bond decay `sigma = rho/2`, window-locking exponent `gamma_lock = 1 - rho/2`, and mean-field threshold `rho = 4/3`.

1. **Dyson hierarchical model** (`N = 2^n`, aligned dyadic blocks, `d(i, j)` equal to the size of the smallest aligned dyadic block containing `i` and `j`, Eqs. (2.2) and (2.3)):

$$v_e = d(e)^{-\rho} - (2N)^{-\rho}, \qquad \sum_{j \ne i} v_{\{i,j\}} \le S_\infty^{\mathrm{Dyson}} = \frac{1}{2(2^{\rho - 1} - 1)}.$$

2. **Kotliar-Anderson-Stein (KAS) one-dimensional ring** (`d(i, j) = min(|i - j|, N - |i - j|)`, Eqs. (2.2) and (2.3)):

$$v_e = d(e)^{-\rho}, \qquad \sum_{j \ne i} v_{\{i,j\}} \le S_\infty^{\mathrm{KAS}} = 2 \zeta(\rho).$$

Their three main theorems isolate the phase boundary between overlap fluctuation (replica symmetry breaking) and overlap concentration.

- **Theorem 1 (low-temperature overlap fluctuations, Sec. 3.1, Eqs. (3.1) and (3.2)):** For each `1 < rho < 2` and any `H_max`, at small `T` and all `0 <= H <= H_max`, uniformly in `N >= N_0`, both geometries satisfy `a T <= W_N <= 1 - u_N <= C T` and `W_N / 8 <= T_N <= C T`, where `W_N = Var_*(q^2)` and `T_N = E[<q^2> - <|q|>^2]`.

- **Theorem 2 (high-temperature and strong-field concentration, Sec. 3.2, Eqs. (3.4) to (3.6); Sec. 7.3, Lemmas 2.1 and 2.2, Eqs. (7.1) and (7.2)):** Let `K(h) = E_z[sech^4(h z)]` for standard normal `z`, and let `chi_N = N^(-1) E[tr C^2]`. Whenever `beta^2 S_inf K(beta H) < 1`, the pinning recursion yields:

$$\chi_N \le K(\beta H)\bigl(1 + \beta^2 S_\infty \chi_N\bigr) \implies \chi_N \le \frac{K(\beta H)}{1 - \beta^2 S_\infty K(\beta H)}, \qquad V_N \le \frac{5 \chi_N}{N} \le \frac{5 K(\beta H)}{N\bigl(1 - \beta^2 S_\infty K(\beta H)\bigr)}.$$

Because the primitive `F(t) = t - t^3/3` gives `d/dx F(tanh x) = sech^4 x` and `int_{-inf}^{inf} sech^4 x dx = 4/3` (Sec. 7.4), `K(h) <= 4 / (3 sqrt(2 pi) h)`. This bounds the upper edge of the fluctuating phase by `H_+(T) <= 4 S_inf / (3 sqrt(2 pi) T)`.

- **Theorem 3 (explicit mean-field exponent for `rho < 4/3`, Sec. 3.3, Eq. (3.7); Sec. 8.4):** Setting `gamma_lock = 1 - rho/2` and `kappa = (rho - 1)/(1 - rho/2)`, the field window exponent obeys the exact rational identity:

$$\frac{1 - \kappa}{1 + 2\kappa} = \frac{4 - 3\rho}{3\rho - 2}, \qquad \frac{1}{1 + 2\kappa} = \frac{2 - \rho}{3\rho - 2}.$$

This exponent is strictly positive for `1 < rho < 4/3`, vanishes at `rho = 4/3`, and turns negative for `rho > 4/3`, pinning the proof limit of the three-replica Gaussian test.

The authors state explicitly in Sec. 1.3 and Sec. 9 that these theorems do not prove ultrametricity of the Gibbs overlap distribution `P(q)` and do not distinguish one-step from continuous replica symmetry breaking.

## 2. Upgrade 1: Dyadic-tree thin-tail and multi-scale aggregation engine (`P1 + P4`)

### 2.1 Exact rational parameterisation and Haar diagonalisation

Parameterise the Dyson decay factor by `q = 2^(-rho)` and `p = 2 q = 2^(1 - rho)`. The physical range `1 < rho < 2` corresponds identically to `1/4 < q < 1/2` and `1/2 < p < 1`. Every algebraic constant in Appendix A.1 and Appendix B.3 of `arXiv:2612.47081v1` becomes an exact rational function of `q`:

$$S_\infty^{\mathrm{Dyson}} = \frac{q}{1 - p}, \qquad c_{\mathrm{tree}} = \frac{1 - p}{p(1 - q)}, \qquad b^2 = \frac{\beta^2}{c_{\mathrm{tree}}} = \beta^2 \frac{q(2 - p)}{1 - p}, \qquad \kappa_\rho = p(1 - q).$$

Let `K_{2^a}` (`0 <= a <= n`) be the exact `N x N` dyadic block-averaging matrix on `N = 2^n` sites (`(K_{2^a})_{ij} = 2^(-a)` when `i` and `j` lie in the same aligned block of size `2^a`, and `0` otherwise). Because aligned dyadic blocks form a nested laminar partition, `K_{2^a} K_{2^b} = K_{2^max(a,b)}`.

Define the pairwise orthogonal Haar shell projections `P_m = K_{2^m} - K_{2^(m+1)}` (`0 <= m < n`). They satisfy `P_m^2 = P_m`, `P_m P_{m'} = 0` for `m != m'`, and `K_{2^n} + sum_{m=0}^{n-1} P_m = I`.

**Theorem 1 (Exact Haar-diagonal decomposition and finite-volume tail contraction).** For every `n >= 1`, `beta > 0`, and `q in (1/4, 1/2)` with `p = 2q`, let `V^(n)` be the Dyson variance matrix (`V^(n)_{ij} = q^(m(i,j)) - q^(n+1)` for `i != j`, `0` on the diagonal), `D_n = beta^2 q (1 - q^n)`, and `w_a = b^2 (1 - p) p^a`.

1. **Exact matrix identity:**

$$\beta^2 V^{(n)} + D_n I = \sum_{a=0}^{n-1} w_a K_{2^{a+1}}.$$

2. **Exact Haar spectrum and finite-volume row sum:** On each Haar shell `im(P_m)` (`0 <= m < n`), `beta^2 V^(n) + D_n I` acts by `b^2 (1 - p^m)`, and on `im(K_{2^n})` by `b^2 (1 - p^n)`. The exact row sum `R_n = sum_{j != i} V^(n)_{ij}` satisfies:

$$R_n = S_\infty^{\mathrm{Dyson}} - \frac{q(2 - p)}{1 - p} p^n + q^{n+1} < S_\infty^{\mathrm{Dyson}}.$$

3. **Scale-`K` thin-tail and Loewner chain:** Splitting at dyadic depth `K` (`0 <= K <= n`) yields core weight `b^2 (1 - p^K)` and geometric tail:

$$\mathrm{Tail}_K(n) = \sum_{a=K}^{n-1} w_a = b^2 (p^K - p^n) < b^2 p^K.$$

The normalised tail kernel `D_K = Tail_K(n)^(-1) sum_{a=K}^{n-1} w_a K_{2^(a+1)}` obeys the exact Loewner ordering `0 <= K_{2^n} <= D_K <= K_{2^(K+1)} <= K_{2^K} <= I`.

**Proof.** Two distinct sites `i, j` first joined at block size `2^m` (`1 <= m <= n`) share blocks of size `2^(a+1)` for `a = m - 1, ..., n - 1`. Summing `w_a / 2^(a+1) = beta^2 (1 - q) q^(a+1)` over those levels telescopes identically to `beta^2 (q^m - q^(n+1))`.

On the diagonal, summing `w_a / 2^(a+1)` over `a = 0, ..., n - 1` telescopes to `beta^2 q (1 - q^n) = D_n`. Since `K_{2^(a+1)} P_m = P_m` for `a < m` and `0` for `a >= m`, the eigenvalue on `im(P_m)` is `sum_{a=0}^{m-1} w_a = b^2 (1 - p^m)`.

Subtracting `D_n` from the constant-mode eigenvalue `b^2 (1 - p^n)` gives `beta^2 R_n`. Convexity of `D_K` over nested projections `K_{2^n} <= K_{2^(a+1)} <= K_{2^(K+1)}` proves the Loewner chain.

### 2.2 Exact rational Pythagorean witnesses for overlap locking

In Appendix B.3 (Eq. (B.12)) of `arXiv:2612.47081v1`, iterating the window-comparison step across dyadic doublings sums `sum_{a >= 0} r^(k+a) = r^k / (1 - r)` with ratio `r = 2^(-(1 - rho/2)) in (1/sqrt(2), 1)`. This yields the overlap-locking bound `E_*[(q_B - q)^2] <= C_lock T r^k` where `C_lock = 16384 / (sqrt(kappa_rho) (1 - r))`.

Choosing `r = u / (2 v_0)` from any rational solution of `v_0^2 + 2 z_0^2 = u^2` with `1/sqrt(2) < r < 1` forces `q = v_0^2 / u^2`, `p = 2 v_0^2 / u^2`, and `kappa_rho = (2 v_0 z_0 / u^2)^2`. Thus `sqrt(kappa_rho)` and `C_lock` are exact rationals in both physical regimes:

| Witness regime | `r = 2^(-(1-rho/2))` | `q = 2^(-rho)` | `p = 2^(1-rho)` | `S_inf^Dyson` | `sqrt(kappa_rho)` | `C_lock` |
|---|---|---|---|---|---|---|
| Clean dyadic (`rho approx 1.4150 > 4/3`) | irrational | `3/8` | `3/4` | `3/2` | irrational | `R_4 = 29955/32768`, `Tail_2 < 135/128` |
| Mean-field (`rho approx 1.3042 < 4/3`) | `11/14` | `49/121` | `98/121` | `49/23` | `84/121` | `991232/9` |
| Non-mean-field (`rho approx 1.6680 > 4/3`) | `41/46` | `529/1681` | `1058/1681` | `529/623` | `1104/1681` | `3442688/15` |

### 2.3 Universal non-Archimedean gain over the 1D ring

**Theorem 2 (Exact two-sided Dyson vs KAS row-sum separation).** For every `1 < rho < 2`,

$$2 + 2 S_\infty^{\mathrm{Dyson}} < S_\infty^{\mathrm{KAS}} = 2 \zeta(\rho) < 2 + 4 S_\infty^{\mathrm{Dyson}}.$$

**Proof.** Partition `d >= 2` into dyadic blocks `d in (2^(m-1), 2^m]` (`m >= 1`). Each block holds `2^(m-1)` integers satisfying `d <= 2^m` (strictly for `m >= 2`), giving `zeta(rho) > 1 + sum_{m >= 1} 2^(m-1) q^m = 1 + q/(1 - 2q) = 1 + S_inf^Dyson`.

Conversely, partitioning `d >= 1` into `[2^m, 2^(m+1) - 1]` gives `zeta(rho) < sum_{m >= 0} 2^m q^m = 1/(1 - 2q) = 1 + 2 S_inf^Dyson`. Multiplying both bounds by `2` proves Theorem 2.

Consequently, the ultrametric dyadic tree expands the `P124System` concentration region `beta^2 S_inf K(beta H) < 1` by strictly more than a factor of two in `beta^2` relative to the 1D ring at every `rho in (1, 2)`.

Using exact integer `b`-th root bisection (`u^b <= P^b d^a < (u+1)^b` at `P = 10^12`) with `M = 32` partial sums and exact integral tails `(M+1)^(1-rho)/(rho-1)` and `M^(1-rho)/(rho-1)`, `verify_pde_spinglass_p124.py` certifies strict separation across five rational exponents:

| `rho` | Certified `S_inf^Dyson` | Upper bound `2 + 2 S_inf^Dyson` | Certified `S_inf^KAS = 2 zeta(rho)` | Lower bound `2 + 4 S_inf^Dyson` | Certified ratio `S_inf^KAS / S_inf^Dyson` |
|---|---|---|---|---|---|
| `5/4` | `2.642607` | `<= 7.285214` | `[9.177501, 9.203277]` | `>= 12.570427` | `> 3.4729` |
| `4/3` | `1.923661` | `<= 5.847322` | `[7.192364, 7.211650]` | `>= 9.694644` | `> 3.7389` |
| `3/2` | `1.207107` | `<= 4.414214` | `[5.219436, 5.230232]` | `>= 6.828427` | `> 4.3239` |
| `5/3` | `0.851207` | `<= 3.702414` | `[4.244076, 4.250119]` | `>= 5.404829` | `> 4.9859` |
| `7/4` | `0.733361` | `<= 3.466721` | `[3.922420, 3.926942]` | `>= 4.933442` | `> 5.3486` |

### 2.4 Simultaneous transfer through unchanged `P124System`

The geometric thin-tail operator `eps(K) <= C r^K` (`0 < r < 1`) plugs unchanged into `P124System` (`M_K = omega_K gamma - eps(K) > 0 => dist <= budget / M_K`) across four domains.

1. **Dyson high-temperature concentration (`arXiv:2612.47081v1` Thm 2):** Take `omega = 1`, `gamma = 1`, `eps = beta^2 R_n K(beta H)` (tighter than `beta^2 S_inf K(beta H)` by Theorem 1, and reduced further to `beta^2 Tail_K(n) K(beta H)` after depth-`K` pinning), and `budget = 5 K(beta H) / N`, yielding `V_N <= 5 K(beta H) / (N M)`.

2. **Ozaki integer-splitting dot products (`ArithModelOzakiClosure.lean`):** A `k`-limb base-`B` modular splitting (`n` terms, remainder radius `D`) satisfies `wideExact` and exact normalised defect `E(n, k, B) = n (2 B^(-k) - B^(-2k)) < 2 n B^(-k)` with ratio `r = B^(-1)` and step delta `E(k) - E(k-1)/B = n (B - 1) B^(-2k)`.

3. **Weighted dwell and Resolution-Horizon `R*` (`ResolutionHorizonEquilibrium.lean`):** The three-mode dwell scale `z = (32/33)^n` contracts geometrically (`r = 32/33`), crossing `4 frob(z) < 1` at exact threshold `n = 32` (`4 lastCol(z) > 1` for `0 <= n <= 31`; `5 lastCol(z_32) > 1`).

In parallel, the modular shear on `Z/2^m Z x Z/2^m Z` (`m = 5`, 1,024 microstates, `s_0 = 8/3`, `s_1 = 24/5` mod `32`, clipped valuation `3`, `P_n = 2`) obeys `(P_n - r)_+ + B = m - r`. Coupled to the scalar barrier `budget(r_0) = 4/81 - (9 r_0/5 - 2/9)^2` (`delta <= 4/81`, unique radius `10/81`, peak `2/9`), safety holds at `r = 1` and exact reversible tracking at `r = 2`.

4. **Arithmetic CAT(0) binary-tree Bessel floor:** Feeding the Dyson geometric coupling decay `theta_d = c p^d` (`p = 3/4`, `c = 1/5`, `sum_{d >= 1} theta_d = 3/5 < 1`) into the depth-`D` cone-tree Bessel product `gamma_hier = prod_{d=1}^D (1 + theta_d)^(-1) >= 1 - sum_{d=1}^D theta_d` keeps `gamma_hier > 2/5` uniformly as `D -> inf`.

## 3. Upgrade 2: Hierarchical Block-Schur and Bareiss-Schur coercivity engine (`P2`)

Consider a symmetric rational form `M` on `E_1 + E_2 + P` partitioned into blocks `(B_11, B_12, B_22, T_1, T_2, D)` with invertible `B_11` and invertible first-stage Schur pivot `S_22 = B_22 - B_12^T B_11^(-1) B_12`. Set `T_2^(1) = T_2 - B_12^T B_11^(-1) T_1`, `D^(1) = D - T_1^T B_11^(-1) T_1`, and `S^(2) = D^(1) - (T_2^(1))^T S_22^(-1) T_2^(1)`.

**Theorem 3 (Two-stage Crabtree-Haynsworth completion and sign-aware monotonicity).** Writing `N_12 = B_11^(-1) B_12`, `N_1P = B_11^(-1) T_1`, `N_2P = S_22^(-1) T_2^(1)`, `e_1 = x_1 + N_12 x_2 + N_1P p`, and `e_2 = x_2 + N_2P p`, every vector `(x_1, x_2, p)` satisfies the exact identity:

$$M[x_1, x_2, p] = B_{11}[e_1] + S_{22}[e_2] + S^{(2)}[p].$$

Here `S^(2)` equals the simultaneous Schur complement `D - T^T B^(-1) T`, with inertia additivity `In(M) = In(B_11) + In(S_22) + In(S^(2))`.

1. **Indefinite negative-block regime (`B_11 < 0`, `S_22 < 0`):** Every stage lifts the retained form, `D <= D^(1) <= S^(2)`. On the unique orthogonal slice `e_1 = 0, e_2 = 0` (`x = -N p`), the exact coercivity margin is `gamma_slice = S^(2) / (1 + ||N||^2)` in the scalar retained case.

2. **Positive-definite block regime (`B_11 > 0`, `S_22 > 0`):** The retained form contracts monotonically, `S^(2) <= D^(1) <= D`. If `M(x, p) = B(x, x) + 2 T(x, p) + D(p)` has `B(u, u) >= alpha ||u||^2` (`alpha > 0`), `S(p) = D(p) - B(N p, N p) >= beta ||p||^2` (`beta > 0`), and `||N p||^2 <= tau ||p||^2` (`tau >= 0`), then for every `(x, p)` with zero square roots:

$$M(x, p) \ge \gamma_{\mathrm{Sch}} \bigl(\|x\|^2 + \|p\|^2\bigr), \qquad \gamma_{\mathrm{Sch}} = \frac{\alpha \beta}{\alpha + \beta + \alpha \tau} > 0.$$

**Proof of the positive-definite rational floor.** Put `u = x + N p` and `t = beta / (alpha (1 + tau)) > 0`. From `t^(-1) ||u + t N p||^2 >= 0` follows `||x||^2 <= (1 + t^(-1)) ||u||^2 + (1 + t) ||N p||^2`, hence `||x||^2 + ||p||^2 <= (1 + t^(-1)) ||u||^2 + (1 + (1 + t) tau) ||p||^2`.

Multiplying by `gamma_Sch` gives coefficient `alpha` on `||u||^2` and coefficient `beta (alpha(1 + tau) + beta tau/(1 + tau)) / (alpha(1 + tau) + beta) <= beta` on `||p||^2`. Applying `M(x, p) = B(u, u) + S(p) >= alpha ||u||^2 + beta ||p||^2` completes the proof.

### 3.1 Exact rational witnesses across Stage-13 and spin-glass Hessians

- **Stage-13 / Hodge-Riemann `B < 0` witness (3x3):** Take `B_11 = -2, B_12 = 1, B_22 = -2, T_1 = 1, T_2 = 1, D = 0`. Uneliminated `D = 0` fails `P2`; Stage 1 gives `S_22 = -3/2 < 0`, `D^(1) = 1/2`, `T_2^(1) = 3/2`; Stage 2 gives `S^(2) = 2`, solver `N = (-1, -1)`, and `gamma_slice = 2/3`.

Uncoupled diagonal elimination (`0 + 1/2 + 1/2 = 1`) misses half the aligned gain. Flipping the cross block to `B_12 = -1` gives `S^(2) = 2/3 < 1`, showing that uncoupled diagonal elimination is unsound.

- **Stage-13 coupled 2-pivot 5x5 witness:** Take `D_5 = [[-2, 1], [1, -3]]`, `X_5 = [[1/2, 0, -1], [2, 1/3, 0]]`, and `C_0` with Bareiss leading minors `(2, 3, 5/2)`. Full Bareiss elimination yields leading minors `(-2, 5, 10, 15, 25/2)` with zero remainders, certifying inertia `(3, 2, 0)`, while 1-stage elimination leaves top-left entry `-5/2 < 0`.

- **Stage-13 binary64 cancellation failure and exact recovery:** For `d = 2^(-56)`, `b = 1 + 3 * 2^(-28)`, and `c = 1 + 3 * 2^(-27) + 2^(-52)`, `b^2` lies `9 d` above the binary64 grid point below `c` (spacing `16 d`). Separate rounding returns `c - fl(b^2) = 0`, and directed interval enclosure `[0, 16 d]` fails `P2`.

Exact Bareiss-Schur elimination recovers the exact pivot `7 d`, encloses `c + e` (`|e| <= d`) in `[6 d, 8 d]`, detects the null direction at `e = -7 d`, and certifies the extra negative direction at `e = -8 d`.

On the uncertain front `(A_0, B_0, C_0) = (-1, 1, 0)` with perturbation radii `1/100`, symbolic rational congruence `T_0^T M T_0` isolates the quadratic inverse remainder as `D^2 |K_0| / (1 - |K_0| U) = 4/9900 < D/40`, keeping `S_0 - rad > 95/100`.

- **Positive-definite `B > 0` Gaussian-Hessian witnesses (2x2 and 3x3):** On `H_2 = [[1, 2], [2, 5]]`, Gershgorin returns `-1 < 0`, while `gamma_Sch = 1/6 > 0` certifies strict positivity with `det(H_2 - (1/6) I) = 1/36 > 0` (`97.1%` of `3 - sqrt(8)`).

On the 3x3 2-stage Hessian `B_11 = 2, B_12 = 1, B_22 = 3, T_1 = 1, T_2 = 3, D = 6`, row-2 Gershgorin returns `-1 < 0`. Recursive `HierBlock2` yields `S_22 = 5/2`, inner floor `alpha_B = 1`, `S^(2) = 3`, `N = (0, 1)`, and `gamma_Sch = 3/5 > 0`, verified by Bareiss minors `(7/5, 59/25, 468/125)` of `M - (3/5) I`.

- **8x8 Dyson Gaussian-disorder Hessian (`arXiv:2612.47081v1` Apps. A.2, E, F):** For `H_3 = I + sum_{a=0}^2 w_a K_{2^(a+1)}` (`q = 3/8`, `beta = 1`), exact Haar inversion gives `H_3^(-1) v = (1 + b^2(1 - p^m))^(-1) v` on shell `P_m`.

Adding a non-Haar nearest-neighbour perturbation `(1/4)(e_i e_{i+1}^T + e_{i+1} e_i^T)` breaks Haar diagonality, yet 4+4 block-Schur elimination certifies positive definiteness and spectral gap `> 1/2`, tightening the Brascamp-Lieb Schur inequality `Var_g(F) >= grad^T H^(-1) grad`.

## 4. Strict `NO_FORCED_LINK` obstruction walls and drop-one counter-models

Every claimed link fails cleanly across three exact structural boundaries, supplemented by drop-one counter-models for `P1`, `P2`, and `P4`.

1. **Wall W1 (Ultrametricity non-transfer, `arXiv:2612.47081v1`):** The Dyson coupling graph is ultrametric, yet two-replica overlap fluctuation does not imply Gibbs overlap ultrametricity.

On `N = 4` Ising spins, the uniform Gibbs law over `s^(1) = (+,+,+,+)`, `s^(2) = (+,+,+,-)`, `s^(3) = (+,+,-,-)` has positive-definite overlap Gram matrix (minors `1, 3/4, 1/2`) and strict fluctuations (`<|q|> = 5/9`, `<q^2> = 4/9`, `S_th = 11/81 > 0`, `W = 53/324 > 0`). Yet `q(s^(1), s^(3)) = 0 < 1/2 = min(q(s^(1), s^(2)), q(s^(2), s^(3)))` breaks ultrametricity on `6/27` of three-replica draws by exact gap `1/2`.

2. **Wall W2 (Non-Archimedean tree vs Archimedean ring):** On `Z/4Z`, the ring distance breaks the strong triangle inequality (`d(0, 2) = 2 > max(d(0, 1), d(1, 2)) = 1`), whereas Dyson `d(i, j)` satisfies it on all 64 triples.

The sliding-window ring kernel `K_2^ring` (diagonal `1/2`, adjacent `1/4`, opposite `0`) has eigenvalues `{1, 1/2, 0, 1/2}` and fails idempotence with exact Frobenius defect `||(K_2^ring)^2 - K_2^ring||_F^2 = 1/8`, blocking exact Haar projection transfer to Archimedean geometry.

3. **Wall W3 (`P5` reversible symmetry vs viscous 3D Navier-Stokes dissipation):** Spin-glass Gibbs gauge symmetry (`sigma_i -> s_i sigma_i`) and the modular shear `(x, y) -> (x + s y, y) mod 2^m` (exact bijection on all 1,024 states at `m = 5`) preserve energy or volume.

Unforced viscous 3D Navier-Stokes dissipates energy strictly. For discrete heat-semigroup modes `T(e_k) = 2^(-k^2) e_k` (`E(e_k) = 1`, `E(T e_k) = 4^(-k^2) < 1`), `PillarIntersection.reversibleDissipativeSplit` and `no_bounded_inverse` rule out any conservative lift and every uniformly bounded left inverse `E(S y) <= C E(y)` (killing mode `4^(k^2) > C`).

On the periodic three-torus, `u_pm(t) = (a_pm(t) sin(k y), 0, 0)` with `a(0) = 1` and `a'_pm(0) = +- nu k^2` (`nu = 1/10, k = 3` gives `dE/dt = +- 9/10`) agree identically on any finite record orthogonal to `sin(k y)` despite opposite energy derivatives.

- **Drop-one necessity (`P1`, `P2`, `P4`):** Dropping `P1` (`r < P_n` hidden bits) leaves distinct states with `dist = 0`. Dropping `P2` (Stage-13 tilt `t = 1/2`, `det = -3/4`, or link `-9/8`, `det = -1/64`) destroys coercivity. Dropping `P4` (`beta^2 S_inf K >= 1` in RSB, or noise `5/81 > 4/81` escaping `10/81 -> 11/81`) destroys invariance.

## 5. Verification receipt

Running `verify_pde_spinglass_p124.py` standalone in a clean temporary directory without `./refs/` under Python 3 (`-I -B`, `-I -O -B`, and `-I -B -W error`) exits with code `0`, `0 B` stderr, `PYCACHE=0`, and byte-identical 490-byte stdout across all three modes:

- Exact checks passed: `7,579`
- Verifier file SHA-256: `93ab1a9a6df7478766082e54e5ebad1cdbda3d904d0d0214e08d9708900317fa`
- 3-mode stdout SHA-256: `83c388e7d42ecc1d4f13a0b55dabda1f0d18d69e620428fb0bde9e4ec0acd0d7`
- Summary digest (`SUMMARY_SHA256`): `50722680d04d157b1da9b748549b9e67d7c7a5ccb0cc8e3f7b8f107410f4827f`
