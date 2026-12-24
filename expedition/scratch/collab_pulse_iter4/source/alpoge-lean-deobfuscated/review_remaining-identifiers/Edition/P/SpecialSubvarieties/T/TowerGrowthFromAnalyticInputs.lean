/- Reading edition
Combines analytic, Lie theoretic and filtration inputs with divisibility of the level M to
prove an explicit tower growth statement and uniform theta bounds with polynomial
relations.
-/

import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.SpecialSubvarieties.A.AckermannComparisonLemmas
import P.AdditionalResults.P.PolynomialGrowthPredicate
import P.SpecialSubvarieties.E.ExplicitThetaNormBounds

set_option autoImplicit false

noncomputable section
namespace ZilberPink3.G
open Siegel2 Siegel2.N GrowthBounds GrowthBounds.G Matrix

theorem logT_level_properties {k g M : ℕ} (h : logT k g M) : ScaleAtLeast65536 (g + 65536) ∧ (∀ a, 0 < a → a ≤ E k (g + 65536) → a ∣ M) ∧
    E k (g + 65536) ≤ M :=
  ⟨Nat.le_add_left _ _, fun _ h0 l => (Nat.dvd_factorial h0 l).trans h.2,
    (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)⟩

theorem towerGrowth_of_divisibility (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (routingDepth : AnalyticUniformization.RealSpanLieClosure) (hEstimate13 : AnalyticUniformization.hBetaLe5) (conn : AnalyticUniformization.FrameChartExistence) (analytic_arc_lie_bound : AnalyticUniformization.analyticArcLieAlgebraBound)
    (p1 : FrobeniusProjectiveFiltration.hMulBound6) {g M R : ℕ} (hM : 0 < M) (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (coordWeight : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M)
    (hFourDvd : E 4 R ≤ M) : GrowthBounds.Good g M (E 20 M) := by
  obtain ⟨closureWitness, hbase, hconj, hClosureAux, hrel⟩ := closure_subset2
  have bM : ScaleAtLeast65536 M := (hR.E 4).mono hFourDvd
  have depthScaleCeiling : g ≤ M := (le_E_of_le 4 hg).trans hFourDvd
  have hLowerPos := siegelConstant_pos g
  have r1 := eight_mul_le_E_one hR hg
  have hBaseLeM : reduce2 g ≤ M := le_trans (by omega) ((up r1).trans hFourDvd)
  have hProductDvdM : ∀ n, n ≤ E 1 R → admissibleThetaLevel g n * galoisThetaLevel g ∣ M := fun n hn => coordWeight _ (Nat.mul_pos (admissibleThetaLevel_pos g n) (galoisThetaLevel_pos g))
    (up (j := 2) (E_comp 1 1 R ▸ parity_product_le_E_one (hR.E 1) (le_E_of_le 1 hg) (by omega) hn))
  obtain ⟨baseWitness, hBaseSpec, hBaseBound⟩ := hbase g (reduce2 g) M hLowerPos hM ((dvd_mul_right _ _).trans (hProductDvdM _ (by omega)))
  obtain ⟨-, hScaledBaseSpec, -⟩ := hbase g (8 * reduce2 g) M (by omega) hM ((dvd_mul_right _ _).trans (hProductDvdM _ r1))
  have c0 : (0 : ℝ) < 1 / reduce2 g := by positivity
  rw [show (1 : ℝ) / ((8 * reduce2 g : ℕ) : ℝ) = 1 / reduce2 g / 8 by push_cast; ring] at hScaledBaseSpec
  have hL : GradingRep g M (admissibleFamilies g M) := ⟨hM, baseWitness, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((closureWitness g).1 τ hτ).imp fun γ h => (closureWitness g).2 _ h, pairing_box_lower_bound g _ c0, hScaledBaseSpec⟩
  have s1 := (hClosureAux g).2 M hM (coordWeight _ (hClosureAux g).1 (auxFunction_le_E_four towerBounded_heightBound_size hR hg (error_bound_of_large hR)))
  have s2 := context_capacity_le towerBounded_heightBound_size bM depthScaleCeiling le_rfl (error_bound_of_large bM)
  have hRelSpec := (hrel g).2 M hM (coordWeight _ (hrel g).1 (up (auxConstant_le_E_one hR hg)))
  have complement_mul_add : rel g M ≤ E 20 M := up (rel_binomial_map_le_norm_defect bM depthScaleCeiling le_rfl)
  have e1 : exists_scaled_trace_projection g (reduce2 g) ≤ E 20 M := up (scaledTraceProjection_le_E_one bM depthScaleCeiling hBaseLeM)
  have hSizeParamLe : heightCoefficient PolynomialHeightBounds.size g M ≤ E 20 M := up s2.1
  have hSizeLe : heightExponent2 PolynomialHeightBounds.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := le_E 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (low_le bM depthScaleCeiling le_rfl).2
  generalize E 20 M = b at complement_mul_add e1 hSizeParamLe hSizeLe h1 h2 ⊢
  generalize heightCoefficient PolynomialHeightBounds.size g M = A at s1 hSizeParamLe
  generalize heightExponent2 PolynomialHeightBounds.size g = B at s1 hSizeLe
  have e0 : (0 : ℝ) < exists_scaled_trace_projection g (reduce2 g) := Nat.cast_pos.2 (by unfold exists_scaled_trace_projection; positivity)
  have e2 : (exists_scaled_trace_projection g (reduce2 g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have hRecipBLe : 1 / (b : ℝ) ≤ 1 / exists_scaled_trace_projection g (reduce2 g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (low_le hR hg hg).1).trans hFourDvd, ⟨h1, h2⟩, coordWeight 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    GaloisActionOnDomainPoints.normalizedThetaGalois_of_conjugation l1 routing_lower_bound (fun L h h' => ?_) (hconj g) hM (hProductDvdM 1 (by omega)), AnalyticUniformization.analyticUniformization_of_grading hSum8 routingDepth hEstimate13 conn analytic_arc_lie_bound hL,
    ⟨(closureWitness g).1, (closureWitness g).2, hBaseLeM.trans h1⟩, hBaseSpec, fun τ hτ => ?_, fun τ k _ c₀ y k1_2 k2 hLower8 => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨k1_2, k2, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at k2
    exact ⟨k1_2, _, k2⟩
  · obtain ⟨⟨i, k1_2⟩, k2, hLower8⟩ := hBaseBound τ hτ
    refine ⟨⟨i, hRecipBLe.trans k1_2⟩, fun i => (k2 i).trans e2, fun T hT => (hLower8 T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hRecipBLe
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y k1_2 k2 hLower8).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 hSizeParamLe)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) hSizeLe) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, hOrderAux, evaluate2⟩ := hRelSpec.1 c
    exact ⟨P, p0, hOrderAux.mono complement_mul_add (pow_le_pow_right₀ one_le_two complement_mul_add), fun τ hτ s => evaluate2 s τ hτ⟩
  · obtain ⟨P, p0, hOrderAux, evaluate2⟩ := hRelSpec.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ hOrderAux).1.trans complement_mul_add), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hRelation3, ← det_transpose]
      exact evaluate2 s τ hτ

def TowerGrowthStatement : Prop := ∀ g M, logT 5 g M → GrowthBounds.Good g M (E 20 M)

theorem towerGrowth_of_logT_four (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (routingDepth : AnalyticUniformization.RealSpanLieClosure) (hEstimate13 : AnalyticUniformization.hBetaLe5) (conn : AnalyticUniformization.FrameChartExistence) (analytic_arc_lie_bound : AnalyticUniformization.analyticArcLieAlgebraBound)
    (p1 : FrobeniusProjectiveFiltration.hMulBound6) {g M : ℕ} (h : logT 4 g M) : GrowthBounds.Good g M (E 20 M) :=
  towerGrowth_of_divisibility l1 routing_lower_bound hSum8 routingDepth hEstimate13 conn analytic_arc_lie_bound p1 h.1 (logT.hundred_le_lam g) (Nat.le_add_right _ _) (fun _ => h.dvd_of_le) h.le

theorem towerGrowthStatement_proof (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (routingDepth : AnalyticUniformization.RealSpanLieClosure) (hEstimate13 : AnalyticUniformization.hBetaLe5) (conn : AnalyticUniformization.FrameChartExistence) (analytic_arc_lie_bound : AnalyticUniformization.analyticArcLieAlgebraBound)
    (p1 : FrobeniusProjectiveFiltration.hMulBound6) : TowerGrowthStatement := fun _ _ h => towerGrowth_of_logT_four l1 routing_lower_bound hSum8 routingDepth hEstimate13 conn analytic_arc_lie_bound p1 (h.mono (by norm_num) le_rfl)

theorem thetaCoord_eq_shifted {g M : ℕ} (τ : CoordinateFamily g) (c : LayeredIndex g M) (z : Fin g → ℂ) :
    MixedShimura2.Special2.thetaCharAtLevel M τ c z = MixedShimura2.B.shiftedTeich τ (fun i => ((c i : ℕ) : ℝ) / M) z := by
  refine tsum_congr fun n => ?_
  have ha : (fun j => -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = -MixedShimura2.B.finiteness_statement_holds fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [MixedShimura2.B.finiteness_statement_holds]
  have hb : (fun j => ((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = MixedShimura2.B.pre_finiteness_statement_holds fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [MixedShimura2.B.pre_finiteness_statement_holds]
  have hu : (fun j => (n j : ℂ) + -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      MixedShimura2.B.intVecToComplex n - MixedShimura2.B.finiteness_statement_holds fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [MixedShimura2.B.finiteness_statement_holds, MixedShimura2.B.intVecToComplex, sub_eq_add_neg]
  simp only []
  rw [hu, ha, hb, MixedShimura2.B.shiftedThetaSummand, neg_dotProduct]
  congr 1; ring

open Siegel2.Relations2 ArithmeticCore.AbelianHeights2 MvPolynomial in
theorem exists_theta_polynomial_relation2 {g M : ℕ} (hM : 0 < M) (hd : relationLevel g ∣ M) (f : Option (AnalyticUniformization.archimedeanSum g) → LayeredIndex g M) (c : Fin (g + 2) → LayeredIndex g M) :
    ∃ P : MvPolynomial (Option (AnalyticUniformization.archimedeanSum g) ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ FrobeniusProjectiveFiltration.HasPermutationExpansion P (rel g M) (2 ^ rel g M) ∧
      ∀ τ ∈ siegelProof g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
        aeval (Sum.elim (fun i => s * thetaConstantAtLevel M τ (f i)) fun j => s' * MixedShimura2.Special2.thetaCharAtLevel M τ (c j) z) P = 0 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨P, p0, pb, evaluate2⟩ := (BoundedDifferenceChartEquations.allThetaRelationsBounded_of_uniform level_bound2 hM hd).2.2.2 (fun i => selectCoordinateBlock (f i))
    fun j => selectCoordinateBlock (c j)
  obtain ⟨R, hLowerPos, hRAux, hRSpec⟩ := exists_scaled_witness (n := 8 * M ^ 2) (by positivity) p0 (hasPermutationExpansion_of_bounded pb)
    (fun o => (logDeriv2 (Sum.elim f c o))⁻¹) fun o => by rw [inv_pow, phase_pow_eq_one, inv_one]
  refine ⟨R, hLowerPos, hRAux, fun τ hτ z s s' => hRSpec _ ?_⟩
  refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (evaluate2 ((s, s'), τ, z) hτ)
  rcases o with i | j
  · have := blockVector_ne_zero (f i)
    simp only [Sum.elim_inl, theta_eq_phase_mul_constant]; field_simp
  · have := blockVector_ne_zero (c j)
    simp only [Sum.elim_inr, thetaCoord_eq_shifted, MixedShimura2.B.shiftedTheta_level_eq]; field_simp

theorem periodRatioHeight_bounds {R g D : ℕ} (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hD : D ≤ R) : Constants3.thetaLevelThreshold2 g D ≤ E 1 R ∧ Constants3.thetaNormConstantThreshold g D ≤ E 1 R := by
  unfold Constants3.thetaLevelThreshold2 Constants3.thetaNormConstantThreshold
  refine ⟨le_E_one_of_Le hR ?_, le_E_one_of_Le hR ?_⟩
  all_goals repeat' first | exact Le.pairSub (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.factorial3 | apply Le.max | apply Le.sub2 | apply le_div_of_le) | exact Le.discriminant_estimates_le_bound

theorem uniformThetaBounds_proof (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (routingDepth : AnalyticUniformization.RealSpanLieClosure) (hEstimate13 : AnalyticUniformization.hBetaLe5) (conn : AnalyticUniformization.FrameChartExistence) (analytic_arc_lie_bound : AnalyticUniformization.analyticArcLieAlgebraBound)
    (p1 : FrobeniusProjectiveFiltration.hMulBound6) (hq : ∀ g M, 0 < M → ∀ T, T ∈ admissibleFamilies g M ↔ uniformHeightOrSubspace.IsCharacteristicCover T) (exists_scheme_bound_of_orthogonality : KernelAndDescentFromGrowthBounds) (eqn : ThetaRatioEquationsFromGrowthBounds) (ht : algebraicRelationHeightBound) : UniformThetaBoundsAndRelations := by
  intro g M h
  obtain ⟨hR, coordWeight, hRangeAux⟩ := logT_level_properties h
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have hM := h.1
  generalize g + 65536 = R at hR coordWeight hRangeAux hg
  have hRelation3 := towerGrowth_of_divisibility l1 routing_lower_bound hSum8 routingDepth hEstimate13 conn analytic_arc_lie_bound p1 hM hR hg (fun a h0 l => coordWeight a h0 (up l)) ((up le_rfl).trans hRangeAux)
  have bM : ScaleAtLeast65536 M := (hR.E 6).mono hRangeAux
  have depthScaleCeiling : g ≤ M := (le_E_of_le 6 hg).trans hRangeAux
  obtain ⟨e1, -⟩ := exists_scheme_bound_of_orthogonality g M _ hRelation3
  have lv : uniformHeightOrSubspace.logT g M := ⟨dvd_trans ⟨4, rfl⟩ hRelation3.dvd, ⟨_, hRelation3.grading_rep, hq g M hM⟩, hRelation3.is_galois_of_algebraic_alg_closed, _, e1⟩
  have e2 := eqn g M _ hRelation3 lv
  rw [E_comp] at e1 e2
  have hLargeKBound : ∀ k, 50 ≤ k → HeightAlternativeHypotheses g M (E k M) := fun k hk =>
    ⟨hRelation3.mono (E_mono_index (by omega) M), e1.mono (E_mono_index hk M), e2.mono (E_mono_index (by omega) M)⟩
  have h1 := ht g M _ lv (hLargeKBound 55 (by norm_num))
  rw [E_comp] at h1
  have r1 := eight_mul_le_E_one hR hg
  obtain ⟨hWidthBound, hWidthAux⟩ := periodRatioHeight_bounds (D := reduce2 g) (hR.E 1) (le_E_of_le 1 hg) (by omega)
  rw [E_comp] at hWidthBound hWidthAux
  have lw := Constants3.theta_norm_bounds_of_thresholds (C := (E 95 M : ℕ)) (siegelConstant_pos g) ((up hWidthBound).trans hRangeAux) (Nat.cast_le.2 (le_E_of_le 95 ((up hWidthAux).trans hRangeAux)))
  have complement_mul_add : rel g M ≤ E 95 M := up (rel_binomial_map_le_norm_defect bM depthScaleCeiling le_rfl)
  refine ⟨⟨hLargeKBound 95 (by norm_num), h1⟩, ⟨hRelation3.grading_rep, ⟨one_div_pos.2 (Nat.cast_pos.2 (siegelConstant_pos g)), fun τ hτ =>
    (hRelation3.red.1 τ hτ).imp fun γ h => hRelation3.red.2.1 _ h⟩, hRelation3.base, ⟨_, Nat.cast_pos.2 (hM.trans_le (le_E 95 M)), lw⟩, hRelation3.is_galois_of_algebraic_alg_closed⟩,
    lw, fun f c => ?_⟩
  obtain ⟨P, p0, hOrderAux, evaluate2⟩ := exists_theta_polynomial_relation2 hM (coordWeight _ (algebraic_relation_property_holds g).1 (up (auxConstant_le_E_one hR hg))) f c
  exact ⟨P, p0, hOrderAux.mono complement_mul_add (pow_le_pow_right₀ one_le_two complement_mul_add), evaluate2⟩

end ZilberPink3.G
