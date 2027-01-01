# Exact-Operator Unification and Separation Obstructions Across Self-Similar Navier-Stokes Blow-Up, Absolute Shtukas, and Coercive Cluster Collapse

This monograph dissects the bare mathematical operators behind Alpöge and Buckmaster's discretely self-similar three-dimensional Navier-Stokes blow-up proof, Alpöge's absolute shtuka definitions, the `P1 + P2 + P4` cluster-collapse engine, and the continuum resolution-horizon model.

We prove which finite-defect coercive operators transfer identically across these systems and establish four formal obstructions where naive analogies break.

Every structural theorem and counter-model is machine-checked in standalone Lean 4.37.1 ([DilationDefectCoercivityUnification.lean](DilationDefectCoercivityUnification.lean), `import Std` only, zero `sorry`, zero custom axioms, zero `native_decide`).

Two independent zero-shared-code rational suites ([verify_carbon_unification.py](verify_carbon_unification.py) and [verify_carbon_unification_independent.py](verify_carbon_unification_independent.py)) check every rational witness, matrix factorisation, filtration cocycle, and fault injection.

**Scope boundary.** All Lean 4 proofs and rational verifiers establish unconditional theorems for the bare operator equations, rational reduction certificates, and finite-dimensional models.

They do not replay Alpöge and Buckmaster's 1.36 TB external interval-arithmetic dataset (80,670 files verified on eight H200 cards plus 200-bit ball arithmetic), nor do they complete the unfinished CPU re-verification (328 of 866 conditions proved as of 31 December 2026).

---

## 1. Stage A Dissection: Exact Bare Operators in Their Own Terms

Comparing two mathematical programmes that share an author or overlapping words ("dilation", "legs", "coercivity", "defect") requires writing each operator in its exact native signature before testing any bridge.

### 1.1 Alpöge and Buckmaster's Four-Layer Self-Similar Navier-Stokes Stack

Alpöge and Buckmaster prove that for every viscosity $\nu > 0$, there exists smooth, compactly supported, divergence-free initial data on $\mathbb{R}^3$ admitting no global smooth solution of bounded energy, alongside smooth periodic divergence-free data on $\mathbb{T}^3$ admitting no global smooth periodic solution.

The constructed solutions blow up at finite time $T$ at rate $(T - t)^{-1/4}$ and converge in similarity variables $y = x / \sqrt{T - t}$, $s = \log(T / (T - t))$ to a discretely self-similar (DSS) profile. Their proof separates three distinct finite dimensions ($k = 48$, $b = n_-$, and $r_u = \dim V_u$) across four layers.

1. **Discrete multiplicative dilation return (`Challenge.lean`, `Frac/StRealize.lean`).** A smooth divergence-free profile $W(s, y)$ and pressure $q(s, y)$ satisfy twisted periodicity $W(s + P, y) = R\, W(s, R^{-1} y)$ for period $P > 0$ (time ratio $\lambda = e^{-P} \in (0, 1)$, spatial ratio $\sqrt{\lambda}$) and orthogonal isometry $R \in O(3)$:

$$\partial_s W + \tfrac{1}{2} W + \tfrac{1}{2}(y \cdot \nabla) W - \Delta W + (W \cdot \nabla) W + \nabla q = 0, \qquad \nabla \cdot W = 0.$$

Spatial decay obeys $|\nabla^j W(s, y)| \le C(1 + |y|)^{-1 - j}$ ($j = 0, 1, 2$) and $|\nabla q(s, y)| \le C(1 + |y|)^{-3}$. For fractional dissipation $\nu(-\Delta)^\alpha$ ($1 < \alpha < 5/4$, certified at $\alpha = 501/500$), a rotating profile $U(y)$ decays as $|\nabla^j U(y)| \le C(1 + |y|)^{-(2\alpha - 1 + j)}$.

2. **Multiplier-weighted cell coercivity and Stage-13 Schur elimination (`CoerciveChallenge.lean`, `CellLayerChallenge.lean`).** Linearising around a simpler second model $W^s$ on normalised period $\sigma = s / P$ gives $L_{W^s} v = (T_P + C_{W^s}) v$, augmented by $k = 48$ actuator forces $B\kappa = \sum_{i=1}^k \kappa_i b_i$.

Fourier decomposition $\iota = (m_t, n_\theta) \in \mathbb{Z}^2$ in time and cylindrical angle injects the azimuthal Dirichlet gains $(|n_\theta| - 1)^2 / r^2$ and $(|n_\theta| - 2)^2 / r^2$ (`mode_azimuthal_gain`) for $|n_\theta| \ge 2$, rendering high modes pointwise nonnegative.

Resolved modes across 2,548 cylindrical $(r, z)$ cells are bounded below by Hermitian matrices. Joining cell matrices along a rooted elimination tree and taking Schur complements checks $n_- = b \ge k$, certifying coercivity floor $c = 3/50$ and multiplier weight $1000$.

3. **Finite-rank 48-parameter actuator-adjoint box deflation (`ExtendedCertificateChallenge.lean`, `FixedPointBox.lean`).** Over the 48-parameter trial family $W^q = W_0 + \sum_{i=1}^{48} q_i W_i$ ($|q_i| \le r_i$), Banach contraction solves the forced nonlinear perturbation equation at fixed $q$, leaving only $-B(\beta^a(q) + \kappa(q))$.

Pairing against 48 approximate adjoint fields $\zeta_j$ with an invertible $48 \times 48$ frame $U_f$ ($\|U_f^\top U_f - I\|_F < 1$) and verifying 48 Miranda box inclusions forces a zero $q^*$ where $\beta^a(q^*) + \kappa(q^*) = 0$, while $\|\nabla W^q\|_2 > 2\rho / \sqrt{w_0}$ prevents $W^{q^*} + v_{q^*} = 0$.

4. **Riesz unstable-subspace deflation and $\mathbb{R}^3 \to \mathbb{T}^3$ shell transfer (`RealDichotomy.lean`, `BaseInverse.lean`, `InverseAlgebra.lean`).** On $\dot{H}^1_{\mathrm{div}}(\mathbb{R}^3)$, the one-period linearised return map $M = T_0 + C$ is a compact perturbation of rescaled heat contraction $T_0$ ($\|T_0\| \le e^{-P/4} < 1$).

A finite-rank Riesz projection $P_u^2 = P_u$ commuting with $M$ isolates an unstable subspace $V_u$ of finite dimension $r_u$ outside radius $\theta \in (e^{-P/4}, 1)$. Poincaré homotopy cutoffs inside radius $1/8$ ($\sqrt{T}\, b \le 1/8$) and Neumann right-inverse perturbation transfer blow-up from $\mathbb{R}^3$ to $\mathbb{T}^3$.

| Upstream audit item (`tristanbuckmaster/navier-stokes`) | Verbatim specification or status gap | Mathematical impact on operator bridge |
|---|---|---|
| Open issue `#29` | `modelLabels` non-vanishing cell harmonic filter and unwritten Prop. B.14 clauses live only in `CellLayerChallenge.lean` (15 clauses) | `CellSystemCondition` in Lean, rather than paper Appendix B prose alone, is the complete formal certificate specification |
| Open issue `#28` | Pin reparametrisation `targetGap q i = target q i - pinValue (pin i) (grad profile q)` vs $\bar{\ell} \equiv 0$ is undocumented | Requires exact identification `target = ell(W^a)` and separate continuity of `target` across the parameter box |
| Open issue `#27` | At `ad53419`, paper (7.27) had linear $\varepsilon$ vs Lean `small_third` quadratic `sizeBound^2` (updated in `04d6f97` p. 35) | Lean chain is sound; the `ad53419` prose-to-Lean step had an abstract $\varepsilon > 1$ gap that is vacuous in App. B ($\varepsilon < 0.0075$) |
| Open issue `#26` | Helper/corollary theorems lack comparator entries, and `CellLayerChallenge.lean` is not diff-checked against `StatementDefs` | Comparator coverage gap only (`CellLayerChallenge` declarations match internal `StatementDefs` with zero drift) |
| Open issue `#3` & CPU status | Axisymmetric jump $[\partial_z D] = 1/(2r)$ at $z = 0$ ruled out by `plane_joins`; independent CPU verifier at 328/866 conditions (Stage 13 at 0/64) | Confirms boundary-join sensitivity and motivates exact rational pre-congruence for Stage-13 pivot certification |

### 1.2 Alpöge's Two Distinct Absolute Shtuka Operators

In `constantterm/gln` (commit `9924a353b7`), two separate definitions carry the name shtuka, with no formal theorem linking them.

1. **Jet-filtration modifications at real scale legs (`ShtukaCondition`, `Results/Clauses/Shtukas/Defs.lean`).** Let $D = (K^n)^\vee$ ($\operatorname{char} K = 0$). A `JetFiltration` is an antitone chain $D = P^0 \supseteq P^1 \supseteq \cdots$ eventually reaching $0$, with filtration weight $c(P) = \sum_{j \ge 1} \dim_K P^j$.

Intersection dimensions $d_{ij} = \dim_K(P^i \cap Q^j)$ define non-negative second differences $m_{ij} = d_{ij} - d_{i+1,j} - d_{i,j+1} + d_{i+1,j+1}$ and relative position $\mathrm{pos}(P, Q) = \biguplus_{i,j} \{j - i\}^{[m_{ij}]}$ of size $n$, matching $(t)$-adic elementary-divisor valuations of their DVR Rees lattices.

Given a **dense** subgroup $\mathcal{T} \le \mathbb{R}_{>0}^\times$, legs $0 < a_1 < \dots < a_m$, and types $\lambda_i \ne 0^n$, a compactly supported left-constant map $T$ obeys `ShtukaCondition` when small $t \in \mathcal{T} \cap (1, 1 + \varepsilon)$ fix $T(\mu / t) = T(\mu)$ outside $\bigcup_i (a_i, t a_i]$ and satisfy $\mathrm{pos}(T(\mu / t), T(\mu)) = \lambda_i$ on $(a_i, t a_i]$.

2. **Ultrafilter Galois lattice families (`ShtukaOf`, `Motives/.../RepresentationHasShtuka.lean`).** Inside a Gaussian-ranked `HeightedPlaceSystem` $W$ (with multiplicative independent rank $\mathrm{rk}(X \otimes Y) = \mathrm{rk}(X)\mathrm{rk}(Y)$), a shtuka attached to $\rho : G_K \to \mathrm{GL}_{\mathbb{Q}_\ell}(V)$ is a scale family $Z : \mathbb{R} \to W.\mathrm{Boxes}_{\mathbb{Z}_\ell}(\mathrm{Spanned}\,\rho)$.

Conjugation by $\rho(\mathrm{Frob}_p)^j$ gives mutually inverse bounded maps $Z(p^j s) \rightleftarrows Z(s)$ at exponent zero, and low height plus Frobenius shortness uniquely pin $Z$ (`ShtukaOf.unique`). As Peter Scholze noted on 29 December 2026, any relation between `constantterm/gln` and his shtukas over $\operatorname{Spec}\mathbb{Z}$ remains open.

### 1.3 Quantitative `P1 + P2 + P4` Engine and Continuum Resolution Horizon

In `P124MasterEngine.lean`, a valid triple $t = (\omega, \gamma, \varepsilon)$ ($\omega > 0$, $\gamma > 0$, $0 \le \varepsilon < \omega\gamma$) defines margin $M(t) = \omega\gamma - \varepsilon > 0$.

Combining `P2` coercivity ($\omega\gamma\,\mathrm{dist} \le \mathrm{obs}$) with `P4` thin-tail control ($\mathrm{obs} \le \mathrm{budget} + \varepsilon\,\mathrm{dist}$) yields $\mathrm{dist} \le \mathrm{budget} / M(t)$ and uniqueness collapse under `P1` detection, backed by two-stage `HierBlock2` Schur completion.

In `ResolutionHorizonEquilibrium.lean`, the three-mode retraced-damping return $M(\tau)$ at $z = (32/33)^\tau$ crosses $4\|M(\tau)\|_F^2 < 1$ at exact dwell $\tau = 32$, dyadic modular shears conserve $(P_n - r)_+ + B = m - r$ bits, and the quadratic window $Z \le x + \delta + Z^2$, $y \le x/5 + \delta + Z^2$ traps iff $\delta \le 4/81$ ($r_0 = 10/81$, peak $2/9$).

---

## 2. Four Formal Separation Obstructions (`OBSTRUCTION_PROVED` / `NO_FORCED_LINK`)

No functor maps Navier-Stokes profiles to shtukas or deduces PDE blow-up from discrete bit horizons. Four formal obstructions pinpoint every structural break.

| Obstruction ID | Structural mismatch | Formal theorem in `DilationDefectCoercivityUnification.lean` | What is provably blocked |
|---|---|---|---|
| **O1** (`NO_FORCED_LINK`) | Dense subgroup $\mathcal{T} \le \mathbb{R}_{>0}^\times$ + compact scale support vs discrete cyclic DSS $\lambda^{\mathbb{Z}}$ | `obstruction_O1_discrete_subgroup_vacuity`, `obstruction_O1_periodic_compact_support_collapse` | Discrete $\gamma^{\mathbb{Z}}$ ($\gamma > 1$) misses $(1, 1 + (\gamma - 1))$ completely; compact log-scale support kills any periodic DSS profile ($W \equiv 0$) |
| **O2** (`NO_FORCED_LINK`) | Additive `JetFiltration` degree 1-cocycle vs quadratic advection $(W \cdot \nabla)W$ | `shtuka_degPos_cocycle`, `compact_support_leg_degree_zero`, `obstruction_O2_quadratic_non_cocycle_and_escape` | Bilinear cross-term $2\kappa_2 u v \ne 0$ breaks linear cocycle superposition; $4\kappa_2 B_{\mathrm{lin}} > M^2$ destroys all finite trapping balls despite $M > 0$ |
| **O3** (`NO_FORCED_LINK`, `P5`) | Reversible Frobenius transport / modular shear vs parabolic viscous dissipation | `obstruction_O3_viscous_vs_finite_rank_riesz` | Attenuation $4^{-(k+1)}$ refutes conservative lifts and every bounded left inverse on infinite modes; only finite-rank Riesz projection restores bounded inversion ($4^{K_{\mathrm{rank}}}$) |
| **O4** (`NO_FORCED_LINK`) | Supercritical $L^2$ cutoff cancellation ($\alpha < 5/4$) vs Lions hyperdissipation ($\alpha \ge 5/4$) | `obstruction_O4_lions_hyperdissipative_wall` | For $\alpha \ge 5/4$, $L^2$ cutoff exponent $(5 - 4\alpha)/(2\alpha) \le 0$ blocks finite-energy spatial localisation even though $\dot{H}^1$ exponent $\ge 2/5 > 0$ |

**Obstruction O1.** For any discrete cyclic dilation group $\gamma^{\mathbb{Z}}$ ($\gamma = e^P > 1$), setting $\varepsilon = \gamma - 1 > 0$ leaves $(1, 1 + \varepsilon) \cap \gamma^{\mathbb{Z}} = \emptyset$, making `ShtukaCondition.modification` vacuous without denseness.

Conversely, `ShtukaCondition.compact` demands vanishing outside $[x, y]$, whereas any $P$-periodic DSS profile $W(s + P) = R(W(s))$ vanishing above log-scale $B$ vanishes identically at all scales.

**Obstruction O2.** Relative-position degree $\mathrm{degPos}(P, Q) = c(Q) - c(P)$ telescopes identically and sums to zero across any compactly supported band function. Even within `JetFiltration`, our DVR Rees-lattice verifier confirms that full sorted coweight multisets fail naive vector addition on skew flags while scalar degrees add.

In Navier-Stokes, quadratic advection $Q(v) = \kappa_2 v^2$ breaks linear additivity by $Q(u + v) - Q(u) - Q(v) = 2\kappa_2 u v \ne 0$. Whenever $4\kappa_2 B_{\mathrm{lin}} > M^2$, completing the square proves $M r < B_{\mathrm{lin}} + \kappa_2 r^2$ for every $r \in \mathbb{Q}$, refuting linear trapping.

---

## 3. Stage B Bridge: Exact Shared Bare-Operator Theorems

Once false analogies are stripped away, three exact operators transfer unchanged between `P124MasterEngine`, `ResolutionHorizonEquilibrium`, and Alpöge and Buckmaster's certificate equations.

### 3.1 Exact Algebraic Equivalence of `ExtendedCertificateData` and `P124Triple`

In `ExtendedCertificateChallenge.lean`, let $K_{\mathrm{tot}} = \mathrm{coerciveL2} + \mathrm{rowBound} > 0$ be the inverse coercivity constant on $W^s$, and let $c_r = \mathrm{gapSize} \ge 0$ be the linearised convective transfer bound between $W^q$ and $W^s$, with $\vartheta = \mathrm{transferLoss} = K_{\mathrm{tot}} c_r$.

**Theorem 1 (Certificate-to-`P124` Margin and Size Equivalence).** Map `(K_tot, gapSize)` to $t_{\mathrm{cert}} = (\omega, \gamma, \varepsilon) = (1, 1 / K_{\mathrm{tot}}, c_r)$. Then:

1. $1 - \vartheta = K_{\mathrm{tot}}\, M(t_{\mathrm{cert}})$ (`buckmaster_transfer_margin_eq`).

2. `transfer_lt` ($\vartheta < 1$) holds if and only if $t_{\mathrm{cert}}$ is valid with $M(t_{\mathrm{cert}}) > 0$ (`buckmaster_transfer_lt_one_iff_valid`).

3. With $B_{\mathrm{lin}} = B_{\mathrm{raw}} / K_{\mathrm{tot}}$, the certificate `size` clause $B_{\mathrm{raw}} \le (1 - \vartheta)\rho$ is identical to the `P124System` rigidity bound $B_{\mathrm{lin}} / M(t_{\mathrm{cert}}) \le \rho$ (`buckmaster_size_clause_iff_p124_rigidity`).

### 3.2 Unified Quadratic-Extended `P1 + P2 + P4` Coercive Trapping Engine

Adjoining quadratic advection $\kappa_2 d^2$ ($\kappa_2 \ge 0$) to `P124System` upgrades $\omega\gamma d \le \mathrm{obs} \le B_{\mathrm{lin}} + \varepsilon d$ to $M d \le B_{\mathrm{lin}} + \kappa_2 d^2$.

**Theorem 2 (Quadratic `P124` Discriminant Dichotomy and Contractive Ball).** Assume $M = \omega\gamma - \varepsilon > 0$, $\kappa_2 > 0$, and $B_{\mathrm{lin}} \ge 0$.

1. **Exact completion identity (`quadratic_completion_identity`):**

$$4\kappa_2(M r - B_{\mathrm{lin}} - \kappa_2 r^2) = (M^2 - 4\kappa_2 B_{\mathrm{lin}}) - (2\kappa_2 r - M)^2.$$

2. **Sharp existence threshold (`p124_quadratic_trapping_iff`, `p124_quadratic_unique_critical_radius`):** An invariant radius $r \ge 0$ obeying $B_{\mathrm{lin}} + \kappa_2 r^2 \le M r$ exists iff $4\kappa_2 B_{\mathrm{lin}} \le M^2$, uniquely $r_* = M / (2\kappa_2) = 2 B_{\mathrm{lin}} / M$ at equality.

Instantiating $4/81 - (4r/5 - (9r/5)^2) = (9r/5 - 2/9)^2$ recovers the exact continuum resolution-horizon barrier $\delta \le 4/81$ at $r_0 = 10/81$, peak $2/9$, and $\delta = 5/81$ escape to $11/81$ (`continuum_resolution_horizon_barrier`).

3. **Factor-2 Banach contraction and nontriviality (`p124_contractive_ball_and_nontriviality`):** Under $8\kappa_2 B_{\mathrm{lin}} \le M^2$ (`SeqPerturbation.exists_fixed`), $r_{\mathrm{trap}} = 2 B_{\mathrm{lin}} / M$ maps $[0, r_{\mathrm{trap}}]$ into $[0, \frac{3}{2} B_{\mathrm{lin}} / M]$, caps Lipschitz slope $\kappa_2(d_1 + d_2) \le \frac{1}{2} M$, and keeps $\|W^q + v\| > 0$ for $\|W^q\| > r_{\mathrm{trap}}$.

Tightening $t \to t'$ simultaneously shrinks $r_{\mathrm{trap}}$ and raises the quadratic nonlinearity ceiling $M^2 / (8 B_{\mathrm{lin}})$ (`p124_quadratic_simultaneous_sharpen`).

### 3.3 Stage-13 Block-Schur Inertia, Pre-Congruence Recovery, and Azimuthal Cutoff

Eliminating negative blocks $B \prec 0$ raises the retained form $D(p) < D(p) - B(N p, N p)$ (`Stage13Block.neg_boost`) and reduces slice positivity to Schur positivity (`slice_coercivity_iff`). Under-pinning ($m = 1 < n_- = 2$) or misaligned pinning ($m = 1$ on $p^2 - f^2$) leaves a negative kernel vector (`stage13_pinning_obstructions`).

**Theorem 3 (Symbolic Rational Pre-Congruence Remainder).** For a perturbed block pivot $A = A_0 + f$, $B = B_0 + g$, $C = C_0 + j$ with midpoint multiplier $P_0 = B_0 / A_0$ and $S_0 = C_0 - B_0 P_0$, pre-congruence by $T_0 = \left(\begin{smallmatrix} I & -P_0 \\ 0 & I \end{smallmatrix}\right)$ cancels first-order subtraction loss (`symbolic_precongruence_quadratic_remainder`):

$$S - S_0 = j - 2 P_0 g + P_0^2 f - \frac{(g - f P_0)^2}{A_0 + f}.$$

On $(-1) \oplus \left(\begin{smallmatrix} 1 & b \\ b & c \end{smallmatrix}\right)$ with $d = 2^{-56}$, $b = 1 + 3 \cdot 2^{-28}$, and $c = 1 + 3 \cdot 2^{-27} + 2^{-52}$, separate binary64 rounding yields $c - \mathrm{fl}(b^2) = 0$, whereas exact rational pre-congruence recovers $7 d > 0$ (`stage13_binary64_pivot_recovery_witness`).

For azimuthal modes $|n_\theta| \ge 2$, `azimuthalDensityRat_nonneg` proves over $\mathbb{Q}$ that $(|n_\theta| - 1)^2 / r^2$ and $(|n_\theta| - 2)^2 / r^2$ absorb negative stretching. At $c = 3/50$ ($\theta_c = 47/50$, $R_{\max} = 1$, $A = -2, B = -3, C_c = 4$), bare low modes hit $-3 < 0$, while every $|n_\theta| \ge 6$ is nonnegative (`azimuthal_high_mode_cutoff_witness`).

---

## 4. Future-Back Inversion: Sharp Thresholds for Scratch DSS Profiles and $\mathbb{T}^3$ Transfer

Tristan Buckmaster reported finding an approximate DSS profile from scratch using public models and cluster compute while noting that reaching certificate accuracy remains further work.

Future-back inversion of the formal certificate clauses isolates the exact quantitative thresholds separating an exploratory approximate profile from a closed $\mathbb{R}^3$ and $\mathbb{T}^3$ blow-up proof.

### 4.1 Scratch-Profile Accuracy Ceiling and 48-Parameter Miranda/Krawczyk Window

Let $E_{\mathrm{defect}}(\rho) = \ell_j (2\rho)^2 + 2\rho\,\delta_{\mathrm{tot},j} + |m_{0,j}| + \sum_{i \ne j} |m_{1,ji}| r_i$ denote the off-diagonal and PDE defect charge in component $j$ ($1 \le j \le 48$), with slope $s_j > 0$, diagonal slope error $\mathrm{dev}_j = |m_{1,jj} - s_j|$, and quadratic coefficient $Q_j > 0$.

**Theorem 4 (Frame Coercivity and Scratch-Profile Box Window).**

1. **Gram-defect invertibility (`gram_defect_implies_frame_coercive`):** Whenever $\|U_f^\top U_f - I\|_F \le u_{\mathrm{def}} < 1$, $\|U_f x\|_2^2 \ge (1 - u_{\mathrm{def}})\|x\|_2^2$, forcing $\ker U_f = \{0\}$ so $U_f^\top(\beta^a + \kappa) = 0 \implies \beta^a + \kappa = 0$.

2. **Necessary and sufficient box discriminant (`scratch_profile_box_window_iff`):** When $\mathrm{dev}_j < s_j$, a positive radius $r_j > 0$ obeying $E_{\mathrm{defect}}(\rho) + \mathrm{dev}_j r_j + Q_j r_j^2 \le s_j r_j$ exists if and only if

$$4 Q_j E_{\mathrm{defect}}(\rho) \le (s_j - \mathrm{dev}_j)^2.$$

3. **Slope-loss obstruction (`box_deflation_slope_obstruction`):** If $\mathrm{dev}_j \ge s_j$ and $E_{\mathrm{defect}}(\rho) > 0$, no positive radius satisfies inclusion. Under inclusion, the Krawczyk map $g_j(q) = q_j - h_j(q)/s_j$ maps $[-r, r]^k$ to itself with face sign reversal (`miranda_krawczyk_box_properties`).

### 4.2 Scaling-Exponent Conservation Law and $\mathbb{T}^3$ Right-Inverse Transfer

Under fractional self-similar scaling $(\mathcal{D}_{\alpha,\mu} f)(y) = \mu^{1 - 1/(2\alpha)} f(\mu^{1/(2\alpha)} y)$, define four exact rational exponents:

$$\gamma_{\mathrm{dil}}(\alpha) = 1 - \frac{3}{4\alpha}, \qquad \gamma_{L^2}(\alpha) = \frac{5 - 4\alpha}{2\alpha}, \qquad \gamma_{\mathrm{pot}}(\alpha) = 3 - 2\alpha, \qquad \gamma_{\mathrm{nl}}(\alpha) = 2\alpha - 2.$$

**Theorem 5 (Scaling-Exponent Conservation Law and Supercritical Window).**

1. **Exact conservation (`scaling_exponent_conservation_law`):** For every $\alpha \ne 0$, $2\gamma_{\mathrm{dil}}(\alpha) + \gamma_{L^2}(\alpha) = 1 / \alpha$.

2. **Window characterisation (`supercritical_blowup_window_iff`, `fractional_torus_window_iff`):** Positivity of both $\gamma_{\mathrm{dil}}(\alpha)$ ($\dot{H}^1$ blow-up and heat contraction) and $\gamma_{L^2}(\alpha)$ (finite kinetic energy after spatial cutoff) holds iff $3/4 < \alpha < 5/4$. Adjoining $\gamma_{\mathrm{nl}}(\alpha) > 0$ and $\gamma_{\mathrm{pot}}(\alpha) > 0$ isolates $1 < \alpha < 5/4$.

| Dissipation exponent $\alpha$ | $\dot{H}^1$ rate $\gamma_{\mathrm{dil}}(\alpha)$ | $L^2$ mass margin $\gamma_{L^2}(\alpha)$ | Conservation sum $2\gamma_{\mathrm{dil}} + \gamma_{L^2}$ | Nonlocal tail $\gamma_{\mathrm{nl}}(\alpha)$ | Status in `DilationDefectCoercivityUnification.lean` |
|---|---|---|---|---|---|
| $\alpha = 3/4$ ($\dot{H}^1$-critical wall) | $0$ (fails) | $4/3$ | $4/3 = 1 / (3/4)$ | $-1/2$ | **Blocked** (`t0_scaling_exponent_witnesses`) |
| $\alpha = 1$ (classical 3D Navier-Stokes) | $1/4$ | $1/2$ | $1 = 1 / 1$ | $0$ (local $-\Delta$, 0 tail) | **Admissible** (`concreteClosureWitness 1`) |
| $\alpha = 501/500$ (fractional certificate) | $42/167$ | $248/501$ | $500/501 = 1 / \alpha$ | $1/250 > 0$ | **Admissible** (`concreteClosureWitness (501/500)`) |
| $\alpha = 5/4$ (Lions regularity wall) | $2/5$ | $0$ (fails) | $4/5 = 1 / (5/4)$ | $1/2$ | **Blocked** (`obstruction_O4_lions_hyperdissipative_wall`) |

When $64 T b^2 \le 1$ ($\sqrt{T}\, b \le 1/8$), $q_{\mathrm{shift}} < 1$, and $2\delta C_{\mathrm{st}} \le 1/2$, `shell_right_inverse_transfer_pos` certifies positive transferred $\mathbb{T}^3$ right-inverse norm $K_{\mathrm{torus}}$.

Finally, `unified_finite_defect_closure_theorem` joins all six closure bounds in `FiniteDefectClosureCertificate` (witnessed at $\alpha = 1$ and $\alpha = 501/500$ in `concreteClosureWitness_admissible_ns_and_frac`), while `unified_four_gate_drop_one_sharpness` proves drop-one failure of each gate.

---

## 5. Recursive Four-Test Analysis (`T1` to `T4`) Across Six Passes

Each pass fixes the claim and control (**T1**), isolates the algebraic identity (**T2**), breaks naive transfer via one perturbation (**T3**), and states the surviving theorem (**T4**).

1. **Pass 1 (Shared author vs shared operator).** *T1:* Compare `ShtukaCondition` legs against DSS return periods. *T2:* Both localise scale-invariance failure to a finite-rank locus.

*T3:* Replacing dense $\mathcal{T} \le \mathbb{R}_{>0}^\times$ with discrete $\gamma^{\mathbb{Z}}$ makes $(1, \gamma) \cap \gamma^{\mathbb{Z}} = \emptyset$ vacuous, while compact log-scale support kills any periodic DSS profile (`O1`). *T4:* Only finite-codimension coercive reduction transfers.

2. **Pass 2 (Linear degree cocycle vs quadratic advection).** *T1:* Compare `JetFiltration.pos` against $\mathcal{R}(W + v) - \mathcal{R}(W)$. *T2:* $\mathrm{degPos}(P, Q) = c(Q) - c(P)$ is additive, whereas advection obeys $4\kappa_2(M r - B_{\mathrm{lin}} - \kappa_2 r^2) = (M^2 - 4\kappa_2 B_{\mathrm{lin}}) - (2\kappa_2 r - M)^2$.

*T3:* Setting $4\kappa_2 B_{\mathrm{lin}} > M^2$ destroys all trapping balls despite $M > 0$ (`O2`). *T4:* `P124System` closes nonlinear PDE residuals iff $4\kappa_2 B_{\mathrm{lin}} \le M^2$ ($8\kappa_2 B_{\mathrm{lin}} \le M^2$ for contraction).

3. **Pass 3 (Three distinct finite ranks).** *T1:* Compare $k = 48$ parameters, $b = n_-$ Stage-13 free unknowns, and $r_u = \dim V_u$ Riesz modes. *T2:* $n_- = b$ gives linearised coercivity; $k = 48$ cancels artificial forces; $r_u < \infty$ inverts the forward return map for compact/periodic data.

*T3:* Under-pinning $m < n_-$ or misaligning pins leaves a negative kernel vector (`stage13_pinning_obstructions`). *T4:* All three finite-rank reductions are distinct and sequentially necessary.

4. **Pass 4 (Float64 pivot cancellation vs rational pre-congruence).** *T1:* Test $H = \left(\begin{smallmatrix} 1 & b \\ b & c \end{smallmatrix}\right)$ at $b = 1 + 3 \cdot 2^{-28}$, $c = 1 + 3 \cdot 2^{-27} + 2^{-52}$. *T2:* Symbolic pre-congruence $T_0^\top M T_0$ leaves quadratic remainder $-(g - f P_0)^2 / (A_0 + f)$.

*T3:* Separate binary64 rounding yields $c - \mathrm{fl}(b^2) = 0$ and interval $[0, 16 d]$. *T4:* Rational midpoint congruence recovers $7 \cdot 2^{-56} > 0$ and encloses $[6 d, 8 d]$.

5. **Pass 5 (Reversible transport vs parabolic dissipation).** *T1:* Compare `ShtukaOf` Frobenius conjugation and $(\mathbb{Z}/32\mathbb{Z})^2$ modular shear against viscous decay $2^{-(k+1)}$. *T2:* Preserved energy or measure forces $E(T x) = E(x)$.

*T3:* Mode $k_{\mathrm{kill}} = \max(0, \lfloor \log_4 C \rfloor + 1)$ obeys $4^{-(k_{\mathrm{kill}}+1)} C < 1$, killing every bounded left inverse on trigonometric polynomials (`O3`). *T4:* Backward inversion holds exclusively on finite-rank Riesz subspaces ($\le 4^{K_{\mathrm{rank}}}$).

6. **Pass 6 (Why fractional blow-up lives on $1 < \alpha < 5/4$).** *T1:* Track $\dot{H}^1$ blow-up and $L^2$ cutoff energy across $\alpha > 0$. *T2:* $2\gamma_{\mathrm{dil}}(\alpha) + \gamma_{L^2}(\alpha) = 1/\alpha$ splits $1/\alpha$ between $\dot{H}^1$ instability and $L^2$ localisation.

*T3:* At $\alpha = 5/4$, $\gamma_{L^2}(5/4) = 0$ (`O4`); for $\alpha < 1$, nonlocal periodisation $\gamma_{\mathrm{nl}}(\alpha) < 0$ fails ($\alpha = 1$ survives by locality of $-\Delta$). *T4:* $\{\alpha = 1\} \cup (1, 5/4)$ is the exact scaling-admissible set.

---

## 6. Deliverable and Verification Summary

| Deliverable | Role and formal scope | Verification gate |
|---|---|---|
| [DilationDefectCoercivityUnification.lean](DilationDefectCoercivityUnification.lean) | Standalone Lean 4.37.1 (`import Std` only, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`): positive unification theorems + four formal separation obstructions (`O1` to `O4`) | `lean -o` (`RC=0`) + `leanchecker --fresh` (`RC=0`, `0` diagnostics) |
| [verify_carbon_unification.py](verify_carbon_unification.py) | Primary zero-float (`int`/`Fraction`) verifier: Bareiss inertia, 48x48 frame & box deflation, azimuthal cutoff, RREF `JetFiltration.pos`, degree-64 dwell Bernstein signs, 12/12 fault kills | Isolated 3-mode byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), `0 B` stderr, `PYCACHE=0` |
| [verify_carbon_unification_independent.py](verify_carbon_unification_independent.py) | 0-shared-code independent verifier: pure-integer `QNum`, `L D L^T` congruence inertia, DVR `Q[t]_(t)` Rees-lattice Smith valuations, Picard & 48D Krawczyk trajectories, 14/14 tamper kills | Isolated 3-mode byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), `0 B` stderr, `PYCACHE=0` |
| [STRIKE5_RECEIPT.md](STRIKE5_RECEIPT.md) & [SHA256SUMS.txt](SHA256SUMS.txt) | Concise `<= 30`-line verification receipt and full SHA-256 manifest of all deliverables | Prose hygiene gate clean (`0` errors, `0` warnings) + `sha256sum -c` PASS |
