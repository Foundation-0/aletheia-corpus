# One distance law for full-norm arithmetic filtrations

**LPI-153 · Astra 6.3 · Lean 4.36.0**

The common arithmetic geometry has an exact distance formula. Its strongest practical consequence here is that the adelic height cannot see motion in the determining information direction. The existing proofs have **several incomparable last shared theorems**. Calling any one of them the unique parent of RH and abc would misdescribe the dependency graph.

## The headline

Take two digit profiles under one full-norm envelope on the same random vector. Let a uniform variable Z determine that vector. For every real t ≥ 0,

\[
\boxed{0\le d(\zeta_b,\zeta_c\mathbin{\dot+}t\mathcal I(Z))^2=\|b-c\|_{\rm Haar}^2-2t[M(b)-M(c)]+t^2H(Z).}
\]

The right side vanishes exactly when the two displayed cone points coincide. Only the scalar expression uses subtraction. The left side uses the metric, the cone dilation and twice the midpoint. No basis of the filtration cone, choice of digit coordinates for a proof, or inverse of a Gram matrix enters this identity.

[UniversalCurvatureRigidity.lean](UniversalCurvatureRigidity.lean) proves the general curvature formula at line 33 and this exact information case at line 51. The formula combines the repository's results. Neither downstream proof calls this new file.

## Exact hypotheses and derivation

Paths below are relative to `repo/src/` at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` unless identified otherwise.

* Fix a number field F, a filtration cone X over F, finite κ, and V from the discrete sample space to tuples of algebraic integers indexed by κ. Write ζ_b for `X.digitPoint b V`. For a tuple of nonnegative digit profiles a, assume `X.HasFullNorm a V` with **zero error**, and take b,c ≤ a pointwise. They need not be comparable.
* Full norm at `New/Lift/DigitPoint/DigitFiltration.lean:328–334` includes compact support, finite-site dependence and saturation of the squared norm of the **limiting mod-prime filtration** τ. The digit point is its nearest lift at `New/Lift/DigitPoint/Basic.lean:69–73,181`. Passing from τ to ζ requires the lifting theorem `HasFullNorm.reduce_digitPoint` at `New/Lift/FullNorm/Main.lean:476`.
* Write I(b,c) for `profileInner b c`, M(b) for `profileMass b`, H(Z) for `Discrete.entropy Z` and ℐ(Z) for `ModP.info X Z`. The ordinary adelic height below is denoted by h with subscript Λ. It differs from entropy.

\[
 I(b,c)=\sum_{k\in\kappa}\int_{0}^{\infty}\sum_{j\ge0} b_{kj}(\mu)c_{kj}(\mu)\,\frac{d\mu}{\mu},
 \qquad M(b)=I(b,1),\qquad
 \|b-c\|_{\rm Haar}^2=I(b,b)+I(c,c)-2I(b,c).
\]

This expands `logInner`, `logMass`, `profileInner` and `profileMass` at `New/ModP/DigitProfile/Integral.lean:35,39,161–167`. The measure is the exponential pushforward of Lebesgue measure, with the integral and interval rules at `Lib/Analysis/Integral/Profile.lean:28,45,57`. Compact support justifies the sums and products. The constant 1 only tests the mass. We never assume 1 is globally square-integrable. Equality of profiles in the induced metric is up to Haar-null differences.

### The free test point

Put x = ζ_b, y = ζ_c and take **any** z in X. Define

\[
 D(x,y,z)=\langle x,y\mathbin{\dot+}z\rangle-\langle x,y\rangle-\langle x,z\rangle.
\]

The axiom `CatZeroCone.inner_add_inner_le` says D ≥ 0. Polarization and the squared norm formula for a cone sum give

\[
 d(x,y\mathbin{\dot+}z)^2+2D(x,y,z)
 =\|b-c\|_{\rm Haar}^2+\|z\|^2
 -2(\langle x,z\rangle-\langle y,z\rangle).
\]

This is `Astra.universal_curvature_rigidity`. In the expansion of the distance, the excess cancels the mixed pairing with the sum. The remaining pairing ⟨x,y⟩ equals I(b,c) by `HasFullNorm.inner_digitPoint_of_le`. Its proof transports through the isometric reduction, identifies each reduction with its limit and evaluates the limiting pairing. See `Lib/CatZero/Basic.lean:89,128,233`, `New/Lift/DigitPoint/DigitFiltration.lean:793–808` and `New/Lift/FullNorm/Rules.lean:71–77`. At z = 0 this gives `Astra.digit_distance`. At arbitrary z, zero right side forces both distance and defect to vanish.

### Why the information case is exact

For `Uniform Z` and `V.FactorsThrough Z` the following three facts play distinct roles.

1. `HasFullNorm.inner_digitPoint_info` evaluates ⟨ζ_b,ℐ(Z)⟩ as M(b), also for c. The bounds use opposite information and absorption, respectively, at `New/Lift/DigitPoint/Basic.lean:270–289`. The more general comparison with a test y there requires its reduction to absorb the relevant translation.
2. `ModP.norm_info_sq` gives ‖ℐ(Z)‖² = H(Z) for any finite-site Z at `New/ModP/Family/Entropy.lean:290`. Uniformity implies this dependence.
3. The information point and its opposite split both centered digit points, since both depend on Z. By `Splits.of_isOpposite`, scaling and rotation, the pair y and tℐ(Z) splits x. In other words D(x,y,tℐ(Z)) = 0. See `New/ModP/Family/OppositeInfo.lean:141,162`, `Lib/CatZero/Opposite.lean:97` and the proof at lines 60–69 of the new file.

Substitution proves the headline and its equality criterion. Thus the equality uses more than the axiom of superadditivity. A prime-power residue provides one source of full norm, via `IsPeriodSum.hasFullNorm_hom` or `hasFullNorm_val` at `New/Lift/FullNorm/Rules.lean:394,412`. The law itself does not require a particular residue construction.

## What follows universally within this domain

**Parseval and mass.** Set c = 0. At t = 1 the residual is I(b,b) + H(Z) − 2M(b). Its vanishing characterizes ζ_b = ℐ(Z). Testing all t gives M(b)² ≤ I(b,b) H(Z), including zero entropy. For indicator profiles I(b,b) = M(b), hence M(b) ≤ H(Z). Scaling a nonzero full-norm profile by a large constant shows why I(b,b) ≤ H(Z) fails in general. See `Astra.arithmetic_parseval` and `Astra.mass_sq_le` at lines 72 and 88. Period sums with uniform determining residues give a separate sufficient criterion for equality at `New/Lift/FullNorm/Rules.lean:95–103`.

**Finite signed families.** Given fᵢ ≤ a, put Gᵢⱼ = I(fᵢ,fⱼ), mᵢ = M(fᵢ). For real weights w let P and N be the positive and negative coefficient sums of the profiles. P + N is bounded by a times the sum of the absolute coefficients, so `HasFullNorm.of_le_smul` applies. Expand the Haar pairings of P and N by `New/ModP/DigitProfile/Integral.lean:210–223`. For t ≥ 0,

\[
 w^\top G w-2t w^\top m+t^2 H(Z)
 =d(\zeta_P,\zeta_N\mathbin{\dot+}t\mathcal I(Z))^2.
\]

Simultaneous negation of w and t proves nonnegativity for every real t. Equivalently the Gram matrix augmented by the information vector is positive semidefinite. Every finite-site V factors through a uniform site pattern by `Discrete.DependsOnFinite`, so such a witness is available even when only the digit block is wanted. In particular the statement includes arbitrary real linear tests without assuming signed cone operations.

If Gw = m, t = 1 gives **H(Z) − wᵀm ≥ 0**, with equality exactly when ζ_P = ζ_N ∔ ℐ(Z). When invertible this reads mᵀG⁻¹m ≤ H(Z). The Lean proof accepts any solution of the normal equations, even when G is singular. See `Astra.signed_gram_energy`, `Astra.augmented_gram_psd`, `Astra.information_bessel` at lines 108, 151, 165.

**A stronger height estimate.** For the ordinary Lipschitz height with local term zero, adding tℐ(Z) to y costs zero. Subadditivity, homogeneity and zero information height give one direction. Removing information with its opposite gives the other. Apply the Λ-Lipschitz estimate to x and this translate of y. For H(Z) > 0, order the masses by swapping b and c if necessary and choose t = |M(b)−M(c)|/H(Z). Completing the square gives

\[
 |h_\Lambda(\zeta_b)-h_\Lambda(\zeta_c)|^2
 \le \Lambda^2\left(\|b-c\|_{\rm Haar}^2-
 \frac{(M(b)-M(c))^2}{H(Z)}\right).
\]

Thus zero transverse energy forces equal heights. For H = 0 use the unoptimized estimate. This improves the ordinary Lipschitz estimate whenever Λ > 0 and the masses differ. It uses the adelic height axioms at `New/Lift/Height/Lipschitz.lean:137,153,442,620,631`. The new proofs are `Astra.height_variation` and `Astra.height_rigidity` at lines 188 and 214. I found no single statement of this optimized estimate in the checkout. This is a claim about the local formalization, with no claim of priority in the literature.

**Stability of the actual shared height cut.** For independent V,W with full norms at a,b, let b be the weight (b+a) clipped at θ. Assume V+W has full norm on a common envelope for b+a and d, and let a uniform Z of positive entropy determine V+W. The cut theorem bounds the height of ζ_b(W) ∔ ζ_a(V) by that of ζ_{b+a}(V+W). The last display then bounds it by the height of ζ_d(V+W) plus Λ times the square root of the parenthesis for profiles b+a,d. This is `Astra.height_cut_rigidity` at line 236. At d = b+a it recovers the comparison under these hypotheses. The original cut needs no extra entropy assumption. This extension uses an inequality that both branches actually invoke.

**Boundary.** Arbitrary cone Gram matrices need not be positive semidefinite. The three unit rays of the tripod in `Lib/CatZero/Basic.lean:73–79` have diagonal 1 and off-diagonal −1, so the all-ones test gives −3. A constant V cannot support a positive full-norm window. Neither separate full norms on unrelated vectors nor a nonzero error tolerance supplies the joint pairing used here. The construction proves no uniqueness of an adelic model or common fixed point.

## Dirichlet–Bessel and the tripod
Let $b_0=0$, $b_i=\sum_{k=1}^i d_k$ with pairwise Haar-orthogonal increments and compactly supported total.
Set $\delta_k=I(d_k,d_k)$ and $t_i=\sum_{k=1}^i\delta_k$. Then `Astra.filtration_gram_eq_brownian` gives $I(b_i,b_j)=\min(t_i,t_j)$.
Assume $b_m\le a$ under one full-norm envelope, $Z$ uniform determining $V$, and $\delta_k>0$.
`Astra.dirichlet_bessel` gives $\sum_k M(d_k)^2/\delta_k=\sum_k (M(b_k)-M(b_{k-1}))^2/\delta_k\le H(Z)$.
By `Astra.dirichlet_bessel_eq_iff`, equality holds exactly when $\zeta_{\sum_k(M(d_k)/\delta_k)d_k}=\mathcal I(Z)$.
Nested indicators use the Brownian inverse directly, including low-digit windows modulo $q^m$ with step $\log q$.
Order alone fails. Doubling a unit-mass window gives $I(b,2b)=2$ while the smaller squared norm is $1$.
`Astra.tripod_gram_not_psd` uses a complete three-ray cone with $\mathbf1^\top G\mathbf1=-3$, ruling out PSD from the cone axioms alone.
