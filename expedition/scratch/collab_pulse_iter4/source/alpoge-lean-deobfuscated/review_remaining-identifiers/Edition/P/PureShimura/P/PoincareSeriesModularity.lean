/- Reading edition
Shows a Poincaré-type series built from a holomorphic function of polynomial growth over a
congruence subgroup has polynomial growth and transforms modularly, under a sufficiently
large weight.
-/

import P.SpecialPoints.H.HomogeneousFiberModelStatements
import P.PureShimura.P.PoincareSeriesConvergencePart3
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.L.LocalAnalyticIdealNilpotence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.BoundedReductionData
open Matrix Filter Topology Metric Siegel4.HasPermutationExpansion
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (arithmeticAction_mem_of_terms arithmeticAction_one_apply arithmeticAction_mul_apply action_mul6 finite_coord_valuations_below_one one_le_one_add_norm3)

theorem _root_.PureShimuraBounds2.ThetaEval.BasisChartInverses.poincare_series_mem_growth_and_modular (cn : ProjectiveThetaImageInvariance) {D : Datum2} (c : FunctionalTranscendence.ThetaCoordinateChange D) {M a k : ℕ} {Γ : Subgroup (IntGL D.n)} (le : Γ ≤ D.level2 M)
    {h : Vec2 D.n ℝ → ℂ} {C : ℝ} (hh : D.IsHolomorphicAtIdentity h) (b : ∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) (hcAux7 : 2 * (a + 2 * (D.n * D.n + 2)) ≤ k) :
    HasLocalProductExpansion.tensorEval D Γ k h ∈ D.polynomialGrowthFunctions ∧ HasLocalProductExpansion.AutomorphyHypothesis D Γ k (HasLocalProductExpansion.tensorEval D Γ k h) := by
  have hMatrixWeightSummable : Summable fun A : SquareMatrix D.n ℤ => (1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)|)⁻¹ ^ (D.n * D.n + 2) := by
    haveI : PureShimuraBounds2.WeightedTensor.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
    have o : ∀ A : SquareMatrix D.n ℤ, 1 ≤ 1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)| := fun A => le_add_of_nonneg_right (by positivity)
    have h := summable_inv_pow_of_injective_int_coords (fun (A : SquareMatrix D.n ℤ) (p : Fin D.n × Fin D.n) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
      congrFun e (i, j)) _ 1 1 o fun A p => by
        linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
    rwa [one_mul, Fintype.card_prod, Fintype.card_fin] at h
  generalize D.n * D.n + 2 = m at hMatrixWeightSummable hcAux7
  have la : ∀ γ : Γ, IsAut2 D.L D.y₀ γ.1 := fun γ => FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (le γ.2)
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_of_automorph (D := D) L.cayley_param_bijection
  obtain ⟨u, hu, h1⟩ : ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖act2 γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, (hMatrixWeightSummable.comp_injective (i := fun γ : Γ => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (one_le_one_add_norm3 _) (one_le_one_add_norm3 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (la γ) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(EntrywiseAnalyticAt.blockMinGram D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : transformedPolynomial2 D.X (fun γ : Γ => act2 γ.1) (fun γ => D.idx5 (domainActionMatrix D γ.1)) (fun y => √(EntrywiseAnalyticAt.blockMinGram D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => arithmeticAction_mem_of_terms (la γ) u, fun y _ => arithmeticAction_one_apply y, fun γ δ y u => ⟨arithmeticAction_mul_apply _ _ y,
      (congrArg (D.idx5 · y) (action_mul6 γ.1 δ.1)).trans ((finite_coord_valuations_below_one cn (la δ) u).2.1 _)⟩, fun γ y u => by
        rw [← (finite_coord_valuations_below_one cn (la γ) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, one_le_one_add_norm3 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, hENonneg, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(EntrywiseAnalyticAt.blockMinGram D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) hcAux7)
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(EntrywiseAnalyticAt.blockMinGram D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : Γ, D.IsHolomorphicAtIdentity (EntrywiseAnalyticAt.certificateBoxes D γ.1 k h) := fun γ => EntrywiseAnalyticAt.P.holomorphic_div_pow (EntrywiseAnalyticAt.P.polyGrowth_comp_arithmeticAction c (la γ) ⟨hh, C, a, b⟩).1
    (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn _).1 (fun y hy => (finite_coord_valuations_below_one cn (la γ) hy).1) k
  have hUniformGrowthBound : ∀ γ : Γ, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖EntrywiseAnalyticAt.certificateBoxes D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ EntrywiseAnalyticAt.P.base_point_mem_domain)), fun y hy => by
      obtain ⟨pointWitness, g1, -, g2, -⟩ := g y hy
      have hNormBound := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (one_le_one_add_norm3 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (one_le_one_add_norm3 y)) m)))) hENonneg))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one pointWitness.le g1 two_ne_zero)) pointWitness.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left hNormBound (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  exact ⟨(EntrywiseAnalyticAt.P.tsum_mem_polynomialGrowth c ho (hu.mul_left _) hUniformGrowthBound).1, fun γ i y hy => K.extendedGroupLaw k ⟨γ, i⟩ hy⟩
end PureShimura2.SubdataAndModularForms.BoundedReductionData

namespace PureShimura2.SubdataAndModularForms.J
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance SideFactorFamily)
open EntrywiseAnalyticAt.P (relMatrix arithmeticAction_mem_of_terms arithmeticAction_one_apply arithmeticAction_mul_apply one_le_one_add_norm3 matrixPointMap_one)

theorem _root_.PureShimuraBounds2.ThetaEval.BasisChartInverses.separating_forms_exist (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (fr : Lie.AnalyticFrameCoordinates) (lv : F.CanonicalHeights2) (cn : ProjectiveThetaImageInvariance)
    (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (normExponent : FunctionalTranscendence.DefiningMatrixHeightBound) (guardedPhi : SideFactorFamily) (intCast_mulVec_eq : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (hyPolar : AdaptedProfileScheme) (wz : LinearGroup.WronskianNonvanishing) (he : hadamardDivisionGrowth) (hDistLe6 : ThetaBaseExistence) (dg : growthFunctionVanishingOnZeros) :
    PureShimuraBounds2.ThetaEval.SeparatingFormsExist := by
  intro D M k r s 𝒯 p d _ wt Γ le b w hb hn hr hk hw y hy
  have fs := heightSubmodule.P.automorphic_of_tuple_coord wt
  have h : ∀ j f, D.IsAutomorphicForm M (k * j) f → W.Int D.X Set.univ j f s := fun j f q => by
    obtain ⟨P, p1, p2⟩ := (wt.2 j f).1 q
    refine ⟨Polynomial.X - Polynomial.C P, Polynomial.monic_X_sub_C P, fun m => ⟨?_, fun _ => trivial⟩, fun x hx => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, p2 x hx, sub_self]⟩
    rw [Polynomial.natDegree_X_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simpa using p1.neg
    · simpa using MvPolynomial.isHomogeneous_one (Fin r) ℂ
    · simpa using MvPolynomial.isHomogeneous_zero (Fin r) ℂ 0
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (s_ne_zero2 hDistLe6 p d h hy)
  obtain ⟨μ, hμ⟩ := coord_pow_mem_cross_ideal c hc ce normExponent hDistLe6 wz he p d wt.1 (fun i => (fs i).1.1) h hy n0
  obtain ⟨hOneLeIndex, hThreeLeTwoPowIndex, hOneLeCo, hKMulCoBound⟩ := shifted_domain_open_convex_bounded c hy
  obtain ⟨G, g1, g2, hGEstimate⟩ := dg _ _ ((4 * D.n + 1) * k) _ μ _ hOneLeIndex hThreeLeTwoPowIndex hOneLeCo hKMulCoBound (Nat.mul_pos (Nat.succ_pos _) wt.1) (fun i => by
    have f : D.IsAutomorphicForm M k fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(relMatrix D).sub_mem ((relMatrix D).smul_mem (fs i).1 _)
      ((relMatrix D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := tagCoordMap ch idealUnit cn guardedPhi intCast_mulVec_eq hyPolar p d f
    exact growth_relation_of_poly_bound c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (one_le_one_add_norm3 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := poly_bound_of_growth_relation c hy (FunctionalTranscendence.BoundedDomainChart.radius2 c hc ce fr) g1
  obtain ⟨f1, f2⟩ := PureShimuraBounds2.ThetaEval.BasisChartInverses.poincare_series_mem_growth_and_modular cn c le (holomorphic_pushforward c g1.1) hC (k := w)
    (le_trans (by gcongr) ((PureShimuraBounds2.K.le_ack_six_of_scale_bound hb (2 * (b * ((4 * b + 1) * b) + 2 * (b * b + 2)))).trans hw))
  have hVanishOnNontrivialOrbit : ∀ γ ∈ D.level2 M, γ ≠ 1 → shiftedCoordEval y c G (act2 γ y) = 0 := fun γ i q => by
    have m' := arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) hy
    refine hGEstimate _ (mem_shifted_domain_and_eval c (f := 0) m').1 (fun z => q (congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion lv d hy ⟨γ, i⟩ ?_))) fun j => ?_
    · show act2 γ y = y
      rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(mem_shifted_domain_and_eval c m').2, show s (act2 γ y) j = _ from (fs j).2 γ i y hy, show s (act2 γ y) i₀ = _ from (fs i₀).2 γ i y hy]
      ring
  refine ⟨_, f1, f2, ?_, fun β i q => (tsum_congr fun γ => ?_).trans tsum_zero⟩
  · have e : HasLocalProductExpansion.tensorEval D Γ w (shiftedCoordEval y c G) y = EntrywiseAnalyticAt.certificateBoxes D 1 w (shiftedCoordEval y c G) y := tsum_eq_single (1 : Γ) fun γ q => by
      exact div_eq_zero_iff.2 (.inl (hVanishOnNontrivialOrbit γ (le γ.2) fun e => q (Subtype.ext e)))
    rw [e, EntrywiseAnalyticAt.certificateBoxes, arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, matrixPointMap_one cn hy, one_pow, div_one, shiftedCoordEval, sub_self]
    exact g2
  · rw [← arithmeticAction_mul_apply, hVanishOnNontrivialOrbit _ (mul_mem (le γ.2) i) fun e => q (by rw [eq_inv_of_mul_eq_one_right e]; exact inv_mem γ.2), zero_div]
end PureShimura2.SubdataAndModularForms.J
