/- Reading edition
Establishes summability of inverse polynomial weights over integer matrices and uses it to
bound weighted Poincaré-type series and differentiate them termwise, proving a convergence
statement.
-/

import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
import P.PureShimura.P.PoincareSeriesLocalApproximation
import P.PureShimura.W.WronskianJacobianDeterminants
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.BoundedReductionData
open Matrix Filter Topology Metric Siegel4.HasPermutationExpansion
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (arithmeticAction_mem_of_terms arithmeticAction_one_apply arithmeticAction_mul_apply action_mul6 finite_coord_valuations_below_one one_le_one_add_norm3)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)

theorem scaleChain (n : ℕ) : ∃ m : ℕ, ∀ d ≤ n, Summable fun A : SquareMatrix d ℤ => (1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)|)⁻¹ ^ m := by
  have o : ∀ d (A : SquareMatrix d ℤ), 1 ≤ 1 + ∑ p : Fin d × Fin d, |(A p.1 p.2 : ℝ)| := fun d A => le_add_of_nonneg_right (by positivity)
  choose m h using fun d => summable_inv_pow_of_poly_bound (fun (A : SquareMatrix d ℤ) (p : Fin d × Fin d) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
    congrFun e (i, j)) _ 1 1 (o d) fun A p => by
      linarith [Finset.single_le_sum (f := fun p : Fin d × Fin d => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
  exact ⟨(Finset.range (n + 1)).sup m, fun d l => (h d).of_nonneg_of_le (fun _ => by positivity) fun A => pow_le_pow_of_le_one
    (by positivity) (inv_le_one_of_one_le₀ (o d A)) (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)))⟩
theorem boundedStepPoints {G A : Type} [Group G] {X : Set A} {a : G → A → A} {j : G → A → ℂ} {μ t : A → ℝ} (K : transformedPolynomial2 X a j μ t) {h : A → ℂ}
    {c k : ℕ} {u : G → ℝ} (hu : Summable u) (h1 : ∀ γ, ∀ x ∈ X, (t x * t (a γ x))⁻¹ ^ c ≤ u γ) {D : ℝ} (D_one_pos : 0 ≤ D)
    (hD : ∀ y ∈ X, ‖h y‖ * μ y ^ k ≤ D * (t y)⁻¹ ^ (2 * c)) : ∃ B : ℝ, ∀ y ∈ X, ‖exists_bezout_on_zero_locus a j k h y‖ * μ y ^ k ≤ B := by
  refine ⟨∑' γ, D * (2 ^ c * u γ), fun x hx => ?_⟩
  have hOrbitBddBelow : BddBelow (Set.range fun γ : G => t (a γ x)) :=
    ⟨1, Set.forall_mem_range.2 fun γ => (K.pos _ (K.mem γ x hx)).2⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => t (a γ x)) one_pos
  have m := K.mem δ x hx
  obtain ⟨p1, a1⟩ := K.pos _ m
  have h2 : ∀ γ, ‖unipotentCriterion_holds a j k h γ (a δ x) * (μ (a δ x) ^ k : ℝ)‖ ≤ D * (2 ^ c * u γ) := fun γ => by
    have a2 := (K.pos _ (K.mem γ _ m)).2
    have a3 := csInf_le hOrbitBddBelow ⟨γ * δ, rfl⟩
    simp only [(K.mul γ δ x hx).1] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.norm k γ m]
    refine (hD _ (K.mem γ _ m)).trans (mul_le_mul_of_nonneg_left
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ _ m) (by positivity))) D_one_pos)
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ c
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded ((hu.mul_left (2 ^ c)).mul_left D).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, unipotentCriterion_holds a j k h γ (a δ x) = _ from K.extendedGroupLaw k δ hx, norm_mul, norm_pow] at h3
  rw [← K.wittVariables δ x hx]
  exact le_of_eq_of_le (by ring) h3
theorem hasSum_apply_of_summable_bound {D : Datum2} (c : FunctionalTranscendence.ThetaCoordinateChange D) {ι : Type} {F : ι → Vec2 D.n ℝ → ℂ} (h : ∀ i, D.IsHolomorphicAtIdentity (F i)) {u : ι → ℝ} (hu : Summable u) {q : ℕ}
    (b : ∀ i, 0 ≤ u i ∧ ∀ y ∈ D.X, ‖F i y‖ ≤ u i * (1 + ‖y‖) ^ q) {y} (hy : y ∈ D.X) {v} (e : D.pm D.y₀ *ᵥ v = v) :
    HasSum (fun i => W.directionalDeriv D v (F i) y) (W.directionalDeriv D v (fun y => ∑' i, F i y) y) := by
  obtain ⟨w, rfl⟩ : ∃ w, c.B *ᵥ w = v := e ▸ FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top c L.cayley_param_bijection L.lie_domain_chart_structure v
  obtain ⟨r, hRadiusCondition, s, K, k1_2, hApproxBound, hApproxSpec⟩ := EntrywiseAnalyticAt.P.controlled_approx_of_same_point c (c.bij.2 y hy).1
  obtain ⟨R, hR⟩ := hApproxBound.isBounded.exists_norm_le
  have p : ∀ z : ℂ, c.cd y + z • w ∈ ball (c.cd y) r →
      Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + z • c.B *ᵥ w) = c.pt (c.cd y + z • w) := fun z q => by
    rw [← (c.bij.2 y hy).2.2, ← mulVec_smul, ← mulVec_add, ← FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c (s q)]
    exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
      rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
        (c.bij.1 _ (s q)).1
  exact Complex.hasSum_deriv_of_summable_norm (U := {z : ℂ | c.cd y + z • w ∈ ball (c.cd y) r}) (hu.mul_right ((1 + R) ^ q))
    (fun i => (((EntrywiseAnalyticAt.P.holomorphic_iff_chart c).1 (h i)).comp (f := fun z : ℂ => c.cd y + z • w) (by fun_prop) fun z m => s m).congr
      fun z m => congrArg (F i) (p z m)) (isOpen_ball.preimage (f := fun z : ℂ => c.cd y + z • w) (by fun_prop))
    (fun i z m => by
      rw [p z m]
      exact ((b i).2 _ (k1_2 (hApproxSpec m))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (hR _ (hApproxSpec m))) q) (b i).1)) (by simpa using hRadiusCondition)

theorem poincare_series_statement_holds (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : poincareSeriesConverges := fun n => by
  obtain ⟨m, scaleChain⟩ := scaleChain n
  refine ⟨4 * m + 2, by omega, fun D l M a k h C _ _ hh b hBCondition => ?_⟩
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_of_automorph (D := D) L.cayley_param_bijection
  obtain ⟨u, hu, h1⟩ : ∃ u : D.level2 M → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖act2 γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, ((scaleChain _ l).comp_injective (i := fun γ : D.level2 M => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (one_le_one_add_norm3 _) (one_le_one_add_norm3 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (isAut_of_mem_congruence γ.2) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(EntrywiseAnalyticAt.blockMinGram D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : transformedPolynomial2 D.X (fun γ : D.level2 M => act2 γ.1) (fun γ => D.idx5 (domainActionMatrix D γ.1)) (fun y => √(EntrywiseAnalyticAt.blockMinGram D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => arithmeticAction_mem_of_terms (isAut_of_mem_congruence γ.2) u, fun y _ => arithmeticAction_one_apply y, fun γ δ y u => ⟨arithmeticAction_mul_apply _ _ y,
      (congrArg (D.idx5 · y) (action_mul6 γ.1 δ.1)).trans ((finite_coord_valuations_below_one cn (isAut_of_mem_congruence δ.2) u).2.1 _)⟩, fun γ y u => by
        rw [← (finite_coord_valuations_below_one cn (isAut_of_mem_congruence γ.2) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, one_le_one_add_norm3 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, hENonneg, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(EntrywiseAnalyticAt.blockMinGram D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) (show 2 * (a + 2 * m) ≤ k by nlinarith))
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(EntrywiseAnalyticAt.blockMinGram D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : D.level2 M, D.IsHolomorphicAtIdentity (EntrywiseAnalyticAt.certificateBoxes D γ.1 k h) := fun γ => EntrywiseAnalyticAt.P.holomorphic_div_pow (EntrywiseAnalyticAt.P.polyGrowth_comp_arithmeticAction c (isAut_of_mem_congruence γ.2) ⟨hh, C, a, b⟩).1
    (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn _).1 (fun y hy => (finite_coord_valuations_below_one cn (isAut_of_mem_congruence γ.2) hy).1) k
  have hTransformBounds : ∀ γ : D.level2 M, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖EntrywiseAnalyticAt.certificateBoxes D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ EntrywiseAnalyticAt.P.base_point_mem_domain)), fun y hy => by
      obtain ⟨pointWitness, g1, -, g2, -⟩ := g y hy
      have k1_2 := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (one_le_one_add_norm3 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (one_le_one_add_norm3 y)) m)))) hENonneg))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one pointWitness.le g1 two_ne_zero)) pointWitness.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left k1_2 (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  obtain ⟨B, hB⟩ := boundedStepPoints K hu h1 hENonneg hE
  exact ⟨⟨(EntrywiseAnalyticAt.P.tsum_mem_polynomialGrowth c ho (hu.mul_left _) hTransformBounds).1, fun γ i y hy => K.extendedGroupLaw k ⟨γ, i⟩ hy⟩, ⟨B ^ 2, fun y hy => by
    rw [← Real.sq_sqrt (g y hy).1.le, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hB y hy) 2⟩, fun y hy v e => hasSum_apply_of_summable_bound c ho (hu.mul_left _) hTransformBounds hy e⟩

end PureShimura2.SubdataAndModularForms.BoundedReductionData
