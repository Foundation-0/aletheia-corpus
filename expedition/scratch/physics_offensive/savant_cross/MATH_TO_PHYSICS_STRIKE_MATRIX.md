# MATH_TO_PHYSICS_STRIKE_MATRIX

**Experiment:** `EXP-PHYS-SAVANT-CROSS-1` · **Date:** 2026-12-16 · **Operator:** SubQ Savant 1.4 (4M-context interposition run)
**Method:** The Aletheia Method, Law 5 `Stage A -> B` (own-terms-first, zero vocabulary smuggling), `SOP-22b` braids, `SOP-28` orthogonal collisions.

**Physics side (shallow-cloned, pinned heads):** `Foundation-0/continuum`, `Foundation-0/gravity`, `Foundation-0/fractals`, `Foundation-0/physics0` (plus cross-links to `point-charges`, `incentre-lattices`, `bayt-al-hikma`).
**Math side:** `Foundation-0/math0` PRs through `#160` / tracker `#54`, `all-r-fcq`, `Track 1A`, `FS-01..08`, `Q1..Q6`, `math0#160`, `E6` tropicalization / Faulhaber `K=p-1`, `P538` `Q[i]` Cayley scattering, `3-Charge`, Faddeev-LeVerrier, `PQ-07`, `PQ-09`, plus collaborator solves (`lflowers01/oeis-a355350`, `1337isnot1337/*`, `mgpai22/math`, Tao ISP / Fejer-Riesz `math0#135`, Moran-Cordella `arXiv:2612.22234`, `arXiv:2612.21477`, `cameronfreer/vc-simpler`, `elliotglazer/astra-6-3-math`, `dcherrera`, `JENW1N`, `Mira-Cult/math`, `math0#147`).

**Grading.** `N0` default (no prior-art check yet) · `N1` exact local prior art is known/present but the operator certificate is new · `N2` independently verified exact result at the source. Every card carries its prior-art keywords; **no card is upgraded above N0/N1 without that check**.

**Transfer types.** `EXACT_ISOMORPHISM` (same exact algebra, relabelled) · `OBSTRUCTION_WALL` (the transfer stops at a proved obstruction) · `CROSS_THEOREM_BRAID` (two exact theorems from different fronts interlock into one new operator).

---

## Ranked summary (Top 15)

| # | ID | Repo | Transfer | Grade | Exact operator (one line) |
|---|----|------|----------|-------|---------------------------|
| 1 | `G-1` | gravity | CROSS_THEOREM_BRAID | N1 | AeST `H(chi,p,P)` Schur `S_P = Delta_3/Delta_2` + exact inertia trichotomy vs `R_opt` rank envelope |
| 2 | `F-1` | fractals | CROSS_THEOREM_BRAID | N0 | Kerr superradiance boundary `alpha - alpha^3/(2n^2) = m Omega_H`, `Omega_H = Cayley(sqrt(1-chi^2))`, golden `alpha^2+alpha-1=0` |
| 3 | `C-2` | continuum | CROSS_THEOREM_BRAID | N0 | Sherman-Morrison gain envelope `g = g_max tau/(1+tau)`, `g_max = d^2/(R0 R_uw) in [0,1]` |
| 4 | `P-1` | physics0 | CROSS_THEOREM_BRAID | N1 | CHSH Gram Faddeev-LeVerrier char poly + Descartes inertia, boundary `r=1` (Tsirelson) |
| 5 | `C-1` | continuum | EXACT_ISOMORPHISM | N1 | Kron/Schur two-terminal `Lambda = [[1/R,-1/R],[-1/R,1/R]]` + Foster `sum c_e R_e = n-1` |
| 6 | `P-2` | physics0 | EXACT_ISOMORPHISM | N0 | Chandrasekhar H-function moment laws `(varpi_0/2) a_0^2 - 2 a_0 + 2 = 0`, `a_1^2 = 4/3` |
| 7 | `F-2` | fractals | EXACT_ISOMORPHISM | N0 | Sabra helicity ripple `3 k_n Sigma_n = eps - delta(-1/2)^n` with exact 2-adic valuation `v_2 = -2n` |
| 8 | `G-3` | gravity | EXACT_ISOMORPHISM | N0 | Scordatura exponent `k_J(z)/k_J(0) = (1+z)^(-1/4)` from `det K = 16 a^4 B k^2` |
| 9 | `C-3` | continuum | EXACT_ISOMORPHISM | N0 | Hagedorn point `y_H = 2 - sqrt3`, `N(y_H) = 1`, `y_H^2 - 4 y_H + 1 = 0` |
| 10 | `P-3` | physics0 | CROSS_THEOREM_BRAID | N1 | Ising self-dual `t_c = sqrt2 - 1 = tan(pi/8)`, Möbius involution `t -> (1-t)/(1+t)`, `sinh 2K_c = 1` |
| 11 | `F-3` | fractals | EXACT_ISOMORPHISM | N2 | DSI null-equivalence `Pi_p(k) = prod R_{k+j} = 1` for period-`p` ladders |
| 12 | `G-4` | gravity | OBSTRUCTION_WALL | N0 | `~185 km/s` four-way convergence is not certifiable from summary moments (`R_opt` is pointwise sharp) |
| 13 | `C-4` | continuum | CROSS_THEOREM_BRAID | N1 | Leech 11-design covering defect `1 < 4 cos^2 theta_cov <= 3/2 < 2` -> `theta_cov notin pi Q` by Niven |
| 14 | `F-4` | fractals | EXACT_ISOMORPHISM | N2 | Lindblad-Zeno Schur `Gamma_eff = 2 gamma_tid + 2 g^2/(N^2 gamma_1)`, EP2 at `gamma_CM = 2g` |
| 15 | `P-4` | physics0 | EXACT_ISOMORPHISM | N0 | Chandrasekhar-Darboux `V_pm = pm 3M f_C' + 9M^2 f_C^2 + 2 lam(lam+1) f_C` vs Schwarzschild `V(r)` |

Counts: `continuum 4` · `gravity 3` · `fractals 4` · `physics0 4` = **15**. SOP-28 orthogonal collisions: `F-1`, `F-2`, `C-3`, `P-2` (`*` below).

---

## Strike cards

### 1. `G-1` · gravity · CROSS_THEOREM_BRAID · N1 *(Stage-1 probe: `probes/probe_gravity.py`, PROMOTE_TO_STAGE2)*
- **Exact-operator triple.**
  - `R` = Minkowski AeST phase space `(chi, p, P)` with physical wavenumber `r = k^2(1+z)^2`, coupling `0 < B < 2`, `lambda = lambda_s >= -1/2`, `b = 2-B`, `d = 2+B lambda`.
  - `T` = fiber elimination (Schur complement) of the fast `(chi,p)` pair: `S_P = M_PP - M_Pf M_ff^{-1} M_fP`.
  - `C` = exact inertia trichotomy of `H`: `(3,0,0)` iff `S = b r lambda - 4(1+lambda) > 0`; `(2,0,1)` at `S=0`; `(2,1,0)` iff `S<0` (all `Delta_1, Delta_2 > 0` on the domain).
- **Math source.** `AUDIT-011` exact fiber-elimination = Schur-complement unification (gravity row, N2); `AUDIT-002` `R_opt(u,t,S,b)` projected novel-subspace rank envelope (N2), whose `b=0` corollary is the exact Rényi-2 effective-rank inequality `n_+(M) >= (tr M)^2/tr(M^2)`.
- **Physics target.** `gravity/research/robust-spectral-stability-202612/THEORY.md` lines 24-79 ("AeST scalar sector") + `verify.py::hessian()` Legendre polarization.
- **Probe verdict (exact).** 1,068 rational checks: energy-polarized Hessian `=` closed form on 96 `(r,B,lambda)` points; `Delta_1 = 2rbd/B`, `Delta_2 = bT/(4B)`, `Delta_3 = bS/(16Br)`; `S_P = Delta_3/Delta_2 = S/(4rT)`; Sylvester additivity `n(H) = n(H_ff) + n(S_P)`; inertia census `{(3,0,0):16, (2,0,1):2, (2,1,0):78}`; exact boundary cliff at `(B,lambda)=(1,1), r_binding=8` with `(2,1,0) -> (2,0,1) -> (3,0,0)`; effective-rank min slack `169/305`; principal `(p,P)` subblock witness `det = -13/16 < 0` while `c_s^2 = 21/16 > 0` (a subblock-only sign test misreads a conserved-charge direction as a scalar ghost).
- **Prior-art keywords.** "Sylvester law of inertia", "Schur complement", "effective rank", "AeST Hamiltonian reduction".
- **Steelman.** The repo already knows `S_P = Delta_3/Delta_2`; what it does not have is a *certificate* that the full inertia is exactly `(2,0,1) + sign(S)` and that the rank envelope is a valid lower bound for every rational point in the box. That is the difference between a formula and a checked operator.

### 2. `F-1`* · fractals · CROSS_THEOREM_BRAID · N0 *(SOP-28; Stage-1 probe: `probes/probe_fractals.py`, PROMOTE_TO_STAGE2)*
- **Exact-operator triple.**
  - `R` = Kerr horizon data `chi in [0,1]`, `r_g = 1`, plus the bound-level ladder `(n,m)`.
  - `T` = leading-order level operator `omega_n(alpha) = alpha - alpha^3/(2n^2)` compared with the Cayley horizon map `Omega_H(chi) = chi/(2(1+sqrt(1-chi^2))) = (1 - sqrt(1-chi^2))/(2 chi)`.
  - `C` = zero locus `f(alpha) = omega_n(alpha) - m Omega_H = 0` inside the monotone branch `alpha < n sqrt(2/3)`.
- **Math source.** `frontier_portals.md` Portal 16 Pillar 1 (Chandrasekhar exact-operator quintet: exact surface-gravity/angular-velocity operator, Darboux factorization); `P538` `Q[i]` Cayley scattering `S = (Z-I)(Z+I)^{-1}` (math0 tracker `#54`, N2) and `continuum/packages/schur-cayley` for the exact elimination certificates.
- **Physics target.** `fractals/gravitational-atom/atom.js`: `horizon(chi)`, `omegaRg(n,alpha)`, `grows(...)`, `alphaMax(...)` (float bisection today).
- **Probe verdict (exact).** Pythagorean spins `chi = a/c` make `r_+` and `Omega_H` rational; the Cayley identity is exact; five `(n,m,chi)` boundaries bracketed to width `< 2^-90` by exact rational signs. Golden point `(n,m,chi) = (1,1,1)`: `alpha = (sqrt5-1)/2` exactly, satisfies `alpha^2+alpha-1=0` and `alpha - alpha^3/2 = 1/2`; the second root `alpha=1` of the same cubic lies outside the branch (`1^2 > 2/3`). Nulls: `chi=0`, `m=0` give no growth; doubled spin has **no root on the branch** (sharp obstruction).
- **Prior-art keywords.** "Kerr superradiance", "Cayley transform horizon angular velocity", "golden ratio", BCP 2019 eq. 2.1.
- **Steelman.** Number theory (quadratic units, Cayley/Möbius fixed points) colliding with a black-hole horizon: the boundary is a cubic whose smallest positive root is golden at extremal spin, and whose discriminant controls when two levels collide. Nobody looks for golden-ratio structure in superradiance boundaries; the exact certificate makes it checkable.

### 3. `C-2` · continuum · CROSS_THEOREM_BRAID · N0 *(Stage-1 probe: `probes/probe_continuum.py`, PROMOTE_TO_STAGE2)*
- **Exact-operator triple.**
  - `R` = connected rational weighted graph (Laplacian `L`), terminal pair `(s,t)`, edge `(u,w)`.
  - `T` = Sherman-Morrison rank-one pushforward `L -> L + Delta_c b b^T`, `b = e_u - e_w`.
  - `C` = gain envelope `g(Delta_c) = g_max tau/(1+tau)`, `tau = Delta_c R_uw`, `g_max = d^2/(R0 R_uw) in [0,1]`, with `g_max = 1` iff shorting the edge kills all `s-t` resistance.
- **Math source.** `math0/packages/graph-rayleigh-lean` (series-parallel resistance, monotonicity, strict descent; "three observations determine the attainable gain interval at one positive rational contrast; four vertices suffice up to common scaling; three sometimes fail" — tracker `#54`) + `schur-cayley` exact elimination.
- **Physics target.** `continuum/studies/thomson-schur-resistance-gram/verify.py::foster_and_updates` (Sherman-Morrison Rayleigh update at one `Delta_c = 1/2`) and `energy_and_reduction` (Kron identity).
- **Probe verdict (exact).** 8,535 checks on the repo's five verbatim networks: Foster `sum c_e R_e = n-1`; Kron `Lambda = [[1/R,-1/R],[-1/R,1/R]]`; exact SM identity and gain envelope for `Delta_c in {3/7,1/2,1,5,11}` on every edge/pair; strict monotone approach to the ceiling; triangle terminal edge forces `g_max = 1`; four-vertex interior witness `g_max = 27889/38773` (Wheatstone, `(s,t)=(0,1)`, edge `(1,2)`); series/parallel exact reductions. Null: signed conductance gives `min R_eff = -60/413 <= 0`.
- **Prior-art keywords.** "Sherman-Morrison", "Rayleigh monotonicity", "Foster theorem", "effective resistance".
- **Steelman.** The repo verifies the update at one contrast; the envelope theorem says the *whole* attainable interval is determined by three rational observations `(R0, R_uw, d^2)` and its ceiling is an exact shorting certificate `g_max = (R0 - R_short)/R0`. That is the exact form in which the graph-rayleigh "attainable gain interval" can land on a physics repo's resistance Gram study.

### 4. `P-1` · physics0 · CROSS_THEOREM_BRAID · N1 *(Stage-1 probe: `probes/probe_physics0.py`, PROMOTE_TO_STAGE2)*
- **Exact-operator triple.**
  - `R` = 4x4 CHSH Gram matrix `G(r) = [[I_2,E],[E^T,I_2]]`, `E = r[[c,s],[s,-c]]`, `c^2+s^2=1`.
  - `T` = Faddeev-LeVerrier pushforward `A -> (c_1,c_2,c_3,c_4)` of the characteristic polynomial.
  - `C` = inertia boundary: `G >= 0` with eigenvalues `1-r,1-r,1+r,1+r`, rank collapse `4 -> 2` exactly at `r = 1` (Tsirelson), flanked by the Werner PPT threshold `r = 1/3` and the CHSH threshold `r^2 = 1/2`.
- **Math source.** `math0` Faddeev-LeVerrier signs (tracker `#54`); `continuum/studies/hermitian-descartes-abstain` (Descartes bounds and abstention); Schur/inertia unification (Portal 10).
- **Physics target.** `physics0/certs/quantum/quantum-bell-chsh-tsirelson/proof/quantum.py` (`record()` Gram matrix) and `PROOFS.md` ("Tsirelson's bound", "Werner thresholds").
- **Probe verdict (exact).** 209 checks over 4 rational Pythagorean directions x 8 rational `r`: FL coefficients exactly `(-4, 6-2r^2, -4+4r^2, (1-r^2)^2)`; char poly `((lambda-1)^2-r^2)^2`; Descartes sign changes `=` exact `n_+` in all 32 cases; Schur complement `(1-r^2)I_2`; `S^2 = r^2(8-4/D^2)` with exact Tsirelson gaps `8-S^2 = 4/D^2 in {4/25, 4/841, 4/28561, 4/970225}` at `r=1`. Null: PR box has principal 3-minor `-1`, inertia `(2,2,0)`, no PSD completion.
- **Prior-art keywords.** "Descartes rule of signs", "Faddeev-LeVerrier", "Werner CHSH threshold".
- **Steelman.** The repo proves Tsirelson with explicit operator sums of squares; the FL/Descartes route is a *different exact certificate* for the same boundary, and it exposes the physical cliff as an inertia change: violation is possible exactly when the Gram matrix loses positive definiteness. Two independent exact proofs of one boundary is the kind of redundancy the method asks for.

### 5. `C-1` · continuum · EXACT_ISOMORPHISM · N1
- **Triple.** `R` = graph Laplacian with terminals `B` and interior `I`; `T` = Kron/Schur elimination `Lambda = L_BB - L_BI L_II^{-1} L_IB`; `C` = two-terminal identity `Lambda = [[1/R,-1/R],[-1/R,1/R]]` and Foster's `sum_e c_e R_e = n-1`.
- **Source.** `math0/packages/schur-cayley` (31 axiom-free elimination theorems) + `graph-rayleigh-lean`.
- **Target.** `continuum/studies/thomson-schur-resistance-gram/verify.py` lines 324-336 and 361-382.
- **Prior art.** "Kron reduction", "Foster theorem". **Steelman.** The exact energy identity `E(i+d) = E(i)+E(d)` is the Thomson principle; Kron elimination is the same fiber-elimination operator as the eight-way Schur unification, so this is the cleanest `EXACT_ISOMORPHISM` anchor of the whole matrix.

### 6. `P-2`* · physics0 · EXACT_ISOMORPHISM · N0 (SOP-28)
- **Triple.** `R` = radiative-transfer half-space with albedo `varpi_0`; `T` = H-function moment map `alpha_k = int_0^1 x^k H(x) dx`; `C` = exact moment laws `(varpi_0/2) alpha_0^2 - 2 alpha_0 + 2 = 0`, hence `alpha_0 = (2/varpi_0)(1 - sqrt(1-varpi_0))` (rational whenever `1-varpi_0 = q^2`, e.g. `varpi_0 = 3/4 -> 4/3`), and the conservative Hopf invariant `alpha_1^2 = 4/3` at `varpi_0 = 1`.
- **Source.** `frontier_portals.md` Portal 16 Pillar 5 (Chandrasekhar radiative-transfer exact moments + Riccati closure).
- **Target.** `physics0/certs/thermal-statistical/radiative-transfer-chandrasekhar/certs/transport.py` (exact rational angular balance, `I± = J ± sqrt3 H` Gauss closure) and `data/transport.jsonl`.
- **Prior art.** "Chandrasekhar H-function", "Hopf invariant", "discrete ordinates". **Steelman.** The cert repo already computes exact `J,H` moments on Gauss rays; the H-function moment algebra gives an independent closed-form constraint that any discrete-ordinate solution must approach as the quadrature order grows, with an exact algebraic defect at finite order.

### 7. `F-2`* · fractals · EXACT_ISOMORPHISM · N0 (SOP-28)
- **Triple.** `R` = Sabra shell ladder `k_n = 2^n`, `a=1`, `b=c=-1/2`; `T` = third-order correlator `Sigma_n = <Im T_{n-1}>` with the exact flux law `3 k_n Sigma_n = eps - delta (-1/2)^n`; `C` = 2-adic valuation certificate `v_2(Sigma_n) = -2n` when `eps = delta` (since `2^n - (-1)^n` is odd and `v_2(3 k_n) = n`).
- **Source.** `math0` Legendre carry / Faulhaber wall `g_p(d) = d - v_p(d!) = ((p-2)/(p-1))d + s_p(d)/(p-1)` (`#119`, N2), i.e. `v_p(d!) = d - s_p(d)`.
- **Target.** `fractals/turbulence/model.js` lines 17-21 (the exact 4/5-law helicity relation) and `turbulence/seeds.mjs`.
- **Prior art.** "Sabra shell model", "Legendre formula", "4/5 law". **Steelman.** The shell-model ripple `(-1/2)^n` is a 2-adic geometric series; its exact valuation ladder is the same carry arithmetic that governs Faulhaber's first lost digit. A valuation statement is falsifiable on exact rational shell data while the physical cascade stays a model.

### 8. `G-3` · gravity · EXACT_ISOMORPHISM · N0
- **Triple.** `R` = FLRW tracking branch `a = 1/(1+z)` with 2x2 velocity Hessian `K = diag(8a^3, 2aBk^2)`; `T` = determinant pushforward `det K = 16 a^4 B k^2`; `C` = scordatura comoving Jeans exponent `k_J(z)/k_J(0) = (1+z)^(-1/4)`.
- **Source.** Portal 10 exact fiber-elimination = Schur complement (determinant pushforward `det` of a block-diagonal kinetic form); `math0` Schur-Cayley elimination package.
- **Target.** `gravity/wave10_covariant_jeans_unification.py` (C-25) + `research/robust-spectral-stability-202612/THEORY.md` "Expanding AeST tracking branch".
- **Prior art.** "scordatura", "ghost condensate", "comoving Jeans scale". **Steelman.** The exponent `-1/4` is exactly the fourth root of the `a^4` in `det K`; it is not a fit. The obstruction is that `K` is only the velocity block, so the exponent statement is conditional on the gauge reduction (the repo says so explicitly).

### 9. `C-3` · continuum · EXACT_ISOMORPHISM · N0
- **Triple.** `R` = real quadratic field `Q(sqrt3)`; `T` = norm map `N(x) = x x'`; `C` = `y_H = 2 - sqrt3`, `N(y_H) = 1`, minimal polynomial `y^2 - 4y + 1`, `x_H = y_H^2 = 7 - 4 sqrt3`.
- **Source.** `math0` `il#126` `rEis1` (`eta_4 = sqrt2 - 1`, `eta_6 = 2 - sqrt3`) and `pi-packing-covering-dichotomy` Niven-Chebyshev rational-iff classification.
- **Target.** `continuum/studies/schur-hagedorn-cutoff-counterterm` (PT-13 Schur scheme invariance, exact completion `-655`, discriminant separation `-44 < 0` vs `1 > 0`, invariant `A_2 Q_4 + 4 c_3^2 = 317`).
- **Prior art.** "Hagedorn temperature", "fundamental unit", "modular bootstrap". **Steelman.** The Hagedorn point is a norm-one unit, and norm-one units are exactly the fixed points of the involution `x -> 1/x`; the same `2 - sqrt3` is the `eta_6` Eisenstein angle already in the arsenal. The transfer is algebraic, not thermodynamic.

### 10. `P-3` · physics0 · CROSS_THEOREM_BRAID · N1
- **Triple.** `R` = Ising coupling line `t = tanh K`; `T` = Kramers-Wannier involution `t -> (1-t)/(1+t)` (Möbius matrix `[[-1,1],[1,1]]`, `M^2 = 2I`); `C` = fixed point `t_c = sqrt2 - 1 = tan(pi/8)`, `e^{2K_c} = 1+sqrt2`, `sinh 2K_c = 1`, and the zero-field transfer eigenvalue ratio squared `= 2` exactly at `t_c`.
- **Source.** `pi-packing-covering-dichotomy` / `trig-creal` Niven-Chebyshev rational-angle classification; the same Möbius involution as `F-1`'s Cayley horizon.
- **Target.** `physics0/certs/thermal-statistical/ising-transfer-matrix-onsager/certs/duality.py` (exact `Quadratic` arithmetic already certifies `v_c = sqrt2-1`, `e^{2K_c} = 1+sqrt2`, `sinh 2K_c = 1`).
- **Prior art.** "Kramers-Wannier duality", "silver ratio", "Niven theorem". **Steelman.** The critical point is a Möbius fixed point at the angle `pi/8`; the same involution appears in the Kerr horizon Cayley map of `F-1`. That is a genuine cross-repo braid (statistical mechanics <-> black-hole horizon) at the level of the exact operator, with the number-theoretic classification deciding rationality.

### 11. `F-3` · fractals · EXACT_ISOMORPHISM · N2
- **Triple.** `R` = geometric scale ladder `x_k = x_0 lambda^k`; `T` = cross-ratio `R_k = y_{k+1} y_{k-1}/y_k^2`; `C` = period-`p` null-equivalence `Pi_p(k) = prod_{j<p} R_{k+j} = (y_{k+p}/y_k)/(y_{k+p-1}/y_{k-1}) = 1` for every period-`p` DSI sequence.
- **Source.** Portal 2 + `math0` Farkas/quotient-LP package (`PQ-07` caution: keep the null statement separate from any asymptotic claim).
- **Target.** `fractals/studies/expedition-mult-farkas-dsi/verify_mult_farkas_dsi.py` and `MULTIPLICATIVE_FARKAS_DSI_NOTE.md` (already N2 in-repo).
- **Prior art.** already settled in-repo. **Steelman.** Listed to keep the matrix honest about what is already done: this is the one fully independent N2 on the fractals side, and it is the template for `F-1`'s zero-locus style.

### 12. `G-4` · gravity · OBSTRUCTION_WALL · N0
- **Triple.** `R` = four independently defined velocity scales at `z=0` (Wave-9 group onset `180-190 km/s`, Planck-2018 nonlinear collapse `sigma_* = 185.59`, Milgrom `L*` `175.82`, bremsstrahlung cooling `178.42`); `T` = the comparison map at `z=0`; `C` = the wall: they agree numerically but no bound from summary moments `(tr, tr^2, rank)` alone can certify a common mechanism, because `R_opt` is pointwise sharp (explicit diagonal realizations attain every feasible moment tuple).
- **Source.** `AUDIT-002` R_opt pointwise sharpness (N2).
- **Target.** `gravity/CLAIMS.md` C-26/C-27 + `wave10_covariant_jeans_unification.py`.
- **Prior art.** "185 km/s", "four-way convergence". **Steelman.** This is the honest obstruction card: the arithmetic coincidence is real (four rationals within ~5%), but the sharpness theorem proves that moment data cannot distinguish coincidence from mechanism. Any upgrade needs a non-moment observable (a full transfer function or a PDE certificate).

### 13. `C-4` · continuum · CROSS_THEOREM_BRAID · N1
- **Triple.** `R` = minimal shell `Lambda_24(4)` on `S^23` (196,560 vectors, antipodal, `Co_0`-transitive); `T` = degree-10 Sidelnikov moment sum (spherical 11-design identity); `C` = exact interval `1 < 4 cos^2 theta_cov = p_cov/q_cov <= 3/2 < 2`, so `theta_cov notin pi Q` by Niven.
- **Source.** `math0` Delsarte/design packages (`#59/#60`: cross-polytope `N <= 2d`, `240` in the `E_8` case, `N <= 132` on `S^3` at `s = 17/21`) + `pi-packing-covering-dichotomy`.
- **Target.** `continuum/studies/leech-unconditional-pi-defect` (the 459-theorem Lean study).
- **Cross-link.** `point-charges#26` Maxwell `n=8: 51 > 49` (same `E_8` shell/design world, exact Krawczyk-Bareiss certificate) and `incentre-lattices` Voronoi optimality.
- **Prior art.** "Leech lattice", "spherical design", "Niven". **Steelman.** Design-moment positivity is a Delsarte LP statement; the same LP pins both the covering-radius rationality defect and the Maxwell equilibrium count on `E_8`-related shells. Two physical-looking numbers (covering angle, number of equilibria) come from one exact moment certificate.

### 14. `F-4` · fractals · EXACT_ISOMORPHISM · N2
- **Triple.** `R` = 16x16 GKSL Liouville space on `C^2 (x) C^2`; `T` = Schur complement eliminating the witness coherences `V_wit`; `C` = exact effective block `IX,IY = -(2 gamma_tid + 2g^2/(N^2 gamma_1))`, `ZI,ZZ = -2g^2/(N^2 gamma_1 + gamma_tid)`, `II,IZ = 0`, EP2 at `gamma_CM = 2g`.
- **Source.** Portal 3 / `AUDIT-018` (the 8th exact Schur-complement unification, N2).
- **Target.** `fractals/studies/expedition-witness-zeno-schur/probe4_witness_zeno_schur.py` + `witness-map/model.js`.
- **Prior art.** settled in-repo. **Steelman.** The `1/N^2` Zeno sealing is the cleanest physical instance of the same Schur operator that `G-1` and `C-1` use; it is N2 and therefore a calibration standard, not a new claim.

### 15. `P-4` · physics0 · EXACT_ISOMORPHISM · N0
- **Triple.** `R` = Schwarzschild radial ODE space; `T` = Darboux operators `D_pm = pm d/dr_* + W_C`, `W_C = 3M f_C + lambda(lambda+1)/(3M)`, `f_C = (r-2M)/(r^2(lambda r+3M))`, `lambda = (l-1)(l+2)/2`; `C` = `V_pm = pm 3M f_C' + 9M^2 f_C^2 + 2 lambda(lambda+1) f_C` with `V_Z + omega_AS^2 = D_+D_-`, `V_RW + omega_AS^2 = D_-D_+`, `omega_AS = lambda(lambda+1)/(3M)`.
- **Source.** Portal 16 Pillar 1 (Chandrasekhar 1975 MTBH Ch. 4 exact-Q identity, verified over 60 rational triples with 0 residual in the expedition).
- **Target.** `physics0/certs/mechanics-relativity/general-relativity-schwarzschild-geodesic/geometry.py` (`V(r) = f(kappa + J/r^2)`, `J = Mr^2/(r-3M)`, `V'' = 2M(r-6M)/(r^3(r-3M))`, `Omega^2 = M/r^3`).
- **Prior art.** "Chandrasekhar Darboux", "Regge-Wheeler", "Zerilli". **Steelman.** The geodesic cert already proves the ISCO cliff at `6M` by exact rational signs; the Darboux identity is the spectral-mechanics layer above it (isospectrality of axial/polar perturbations). The transfer is exact at the level of rational functions; the physical claim that they govern the same black hole is standard literature.

---

## SOP-28 orthogonal collisions (unexpected / outside the usual vocabulary)

1. **`F-1` number theory x black-hole superradiance.** Quadratic units (`alpha^2+alpha-1`, golden) and the Cayley transform decide a horizon boundary. The usual vocabulary is "spin", "ergosphere", "Penrose"; the exact operator is a Möbius map on `sqrt(1-chi^2)`.
2. **`F-2` 2-adic valuation x turbulence.** Legendre-carry arithmetic (`v_p(d!) = d - s_p(d)`) meets the Sabra 4/5-law helicity ripple `(-1/2)^n`. The usual vocabulary is "intermittency", "anomalous scaling"; the exact operator is `v_2`.
3. **`C-3` Hagedorn x Niven-Chebyshev fundamental units.** A string-theory transition temperature is a norm-one unit `2 - sqrt3` in `Q(sqrt3)`, i.e. the same Eisenstein angle `eta_6` already in the arsenal.
4. **`P-2` Chandrasekhar H-function moments x discrete ordinates.** The Hopf invariant `alpha_1^2 = 4/3` is an exact rational constraint on a quadrature scheme that the cert repo computes in rationals.

---

## Top 5 frontier-prover targets (next deep proof wave)

| # | Target | Why it is prover-ready | Best-suited prover |
|---|--------|------------------------|--------------------|
| 1 | `F-1` full superradiance boundary classification: cubic discriminant, algebraic degree of `alpha_max` for all `(n,m,chi)`, and the exact double-root (EP) locus where two levels collide | finite algebra in `Q(chi)`, exact brackets already built, clear falsifier | `gpt-6.3-astra` |
| 2 | `G-1` symbolic AeST inertia theorem over the whole domain `r>0, 0<B<2, lambda>=-1/2` (SOS decomposition of `Delta_3`, sharpness of the rank envelope) | 3x3 rational matrices, box certificate already exact, boundary isolated | `qwen4-max` |
| 3 | `C-2` exact realizability form of "three observations determine the attainable gain interval; four vertices suffice; three sometimes fail" at the `graph-rayleigh` source, with a minimal 3-vertex counterexample | small rational graphs, exhaustive search tractable, statement already in math0 | `claude-opus-5-5` |
| 4 | `P-2` exact finite-quadrature H-function moment defects at S2/S4/S8 in `Q(sqrt3)` and their rational limit laws | 2x2 algebraic nonlinear system, exact field arithmetic, strong falsifier | `gpt-6.3-astra` |
| 5 | `F-2` all-order 2-adic Legendre-carry law for the Sabra cumulative flux and its `p`-generalization for shell ratio `p` | exact integer sequences, induction on shell index, existing Faulhaber wall to reuse | `qwen4-max` |

---

## Stage-1 probes (this run)

| Probe | Repo | Verdict | Exact checks | R4 parity |
|-------|------|---------|-------------:|-----------|
| `probes/probe_gravity.py` | gravity (`G-1`) | `PROMOTE_TO_STAGE2` | 1,068 | PASS |
| `probes/probe_fractals.py` | fractals (`F-1`) | `PROMOTE_TO_STAGE2` | 63 | PASS |
| `probes/probe_continuum.py` | continuum (`C-2`) | `PROMOTE_TO_STAGE2` | 8,535 | PASS |
| `probes/probe_physics0.py` | physics0 (`P-1`) | `PROMOTE_TO_STAGE2` | 209 | PASS |

All four run standalone under `python3 -I -B`, `-I -O -B`, `-I -B -W error` with byte-identical stdout, zero bare `assert`s, zero floats and zero shared code. Full exact numbers and null controls: `STAGE1_PROBE_VERDICTS.json`.

## Open-frontier intake (open PRs / issues at capture, so no unmerged wall is missed)

| Repo | Open PRs inspected | Open issues inspected | Touched by |
|------|--------------------|-----------------------|------------|
| continuum | `#82 #81 #80 #67 #65 #64 #63 #62 #61 #59 #54 #48 #47 #46 #40` | `#57 #56 #55 #25 #22 #21 #17 #15 #14 #10 #7 #6 #5` | `C-1 C-2 C-3 C-4`; untapped: `#65` Yang-Mills `x^2y^2` exact brackets, `#63` Hankel Wilkinson-tube, `#54` CRNT Descartes/Sturm/Routh-Hurwitz |
| gravity | `#39 #38 #37 #34 #33 #28` | `#20 #7 #6 #5 #3 #2 #1` | `G-1` (`#37` multi-fluid Jeans inertia / symplectic / virial), `G-4` (`#7` 185 km/s), `G-3` (`#28` data tests); untapped: `#38` Wilkinson-tube LEO conjunction, `#2` Lean C-01/C-04 |
| fractals | `#67 #66 #64 #54 #43 #42 #12` | `#65 #63 #61 #55 #50 #48 #47 #46 #40 #38 #3` | `F-3` (DSI), `F-4` (`#54` readable records), `F-1` (gravitational atom); untapped: `#46` Bagla `D_q` pair miscount for `q != 2`, `#48` hard-sphere witness `~22x` too weak, `#55` MHD flare intermittency |
| physics0 | `#18` | `#20 #14 #8` | `P-1 P-2 P-3 P-4`; untapped: `#14` unified quantum-condensate exact no-go `C-04/C-09` + 1-Mpc spectral convergence + 11-decade Bogoliubov |

All items above are **read-only intake**: this run wrote nothing to any of the four repos (exclusive write scope was the `savant_cross/` scratch directory).

## Cross-repo links named in this matrix

- `point-charges` (Maxwell `n=8: 51 > 49`, exact Krawczyk + Bareiss) <-> `C-4` (Leech/E8 designs) and `G-1` (Bareiss inertia).
- `incentre-lattices` (Voronoi optimality, Coxeter shells) <-> `C-4` (Niven covering defect).
- `bayt-al-hikma` (al-Battani chord identities) <-> `P-3` (trig rational-angle ladder `tan(pi/8)`).

## Anti-smuggling ledger

Every card above was written with `R`, `T`, `C` first and the domain words second. The following word-only temptations were **rejected**: "entropy" (no Shannon object is shared by `F-2` and `G-4`), "curvature" (`C-4`'s curvature factor vs `P-4`'s `V''` is not the same operator), "fractal" (`F-3` DSI vs `continuum` fractal dimensions), "spectrum" (`G-1` inertia vs `P-1` eigenvalues are both spectra but the operators differ), and "flow" (`F-2` cascade vs `C-1` current). Each accepted card instead names an explicit rational identity that a short verifier can recompute.
