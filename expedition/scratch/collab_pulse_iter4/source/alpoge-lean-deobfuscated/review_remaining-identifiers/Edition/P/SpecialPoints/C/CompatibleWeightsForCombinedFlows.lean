/- Reading edition
Combines successive flow relations, transfers rational weight equations to real
coordinates, and uses quadratic form estimates to establish compatibility of weights.
-/

import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.SpecialPoints.B.BoundedRationalSlTwoTriples
import P.PureShimura.C.ComplexStructureProjectors
import P.PureShimura.R.RationalSubspaceRealSpans
import P.Siegel.C.CommutantAndKernelBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.RationalSlTwoWeights
open PureShimura2 PureShimura2.L PureShimura2.Datum2 Matrix Complex Finset
open Siegel2 (intMatrixToReal2)

theorem sum_single_mul_eq : IntegralBasisChangeBound := fun n R Q U χ χ' g l d b w w' i j => by
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) g)
  obtain ⟨C, c, H⟩ := Siegel2.ThetaAndLieBounds.T.paired_lie_bounds_of_inputs (κ := Fin n) Siegel2.dominance_closure_properties (c := 1 / R) (by positivity) (GrowthBounds.ScaleAtLeast65536.E g 1)
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact GrowthBounds.le_E_one_of_Le g ((GrowthBounds.Le.add (.pairSub l) (.pairSub l) : GrowthBounds.Le 1 R _).mono))
    (by rw [one_div, inv_inv]; exact GrowthBounds.real_le_E_of_le_base 1 le_rfl)
  have m : ∀ A : SquareMatrix n ℤ, intMatrixToReal2 (U.det • A) = (U.det : ℝ) • intMatrixToReal2 A := fun A => Matrix.ext fun _ _ => Int.cast_mul _ _
  have o : intMatrixToReal2 (1 : SquareMatrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have t : ∀ A B : SquareMatrix n ℤ, intMatrixToReal2 A * intMatrixToReal2 B = intMatrixToReal2 (A * B) := fun A B => (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have b' : |(U.det : ℝ)| ≤ R := by exact_mod_cast b
  have := H _ Q χ' χ (U.det • U) U.adjugate (2 * (R * R * R)) w' w (by positivity)
    (by rw [mul_assoc, t, mul_adjugate, m, m, o, transpose_mul, w.1.eq, transpose_smul, mul_smul_comm, smul_mul_assoc, mul_one]) (by
      rw [m, mul_smul_comm, t, adjugate_mul, m, o, trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
        ← mul_assoc _ _ (n : ℝ), ← abs_mul_abs_self (U.det : ℝ)]
      gcongr) i j
  rw [GrowthBounds.E_comp] at c
  have a := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E 6 R)
  have y : GrowthBounds.E 6 R * (2 * (R * R * R)) ≤ A 1 R := (GrowthBounds.le_E_succ_of_Le g ((GrowthBounds.Le.pairSub le_rfl).mul (GrowthBounds.Le.mul .discriminant_estimates_le_bound
    (((a 0).mul (a _)).mul (a _)))).mono).trans (tower_le_ack_of_index_le_nine_mul_sq g (by unfold ScaleAtLeast65536 at g; nlinarith))
  have z : |(U.det • U) i j| ≤ (GrowthBounds.E 6 R * (2 * (R * R * R)) : ℕ) := by
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul] at z
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (z.trans (Int.ofNat_le.2 y))

variable {D : Datum2} {x x' y h f : Vec2 D.n ℝ}
theorem form_of_real_eq_dot_product (y w : Vec2 D.n ℝ) : supportFiltration D y (permutationTags w) = w ⬝ᵥ D.twistedKillingForm y *ᵥ w := by
  rw [supportFiltration, ← complexify_mulVec2]; simp [permutationTags, dotProduct]
theorem exists_form_le_mul_norm_sq (x : Vec2 D.n ℝ) : ∃ C : ℝ, ∀ v, supportFiltration D x v ≤ C * ‖v‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, ‖(D.twistedKillingForm x).map ofReal i j‖, fun v => (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)⟩
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, Pi.star_apply, norm_star, sq, mul_comm, ← mul_assoc, sum_mul]
  exact mul_le_mul ((norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)))) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
theorem pair2 (m : y ∈ periodPoints2 D.L) (u w : Vec2 D.n ℝ) : 2 * (w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ u) ≤ u ⬝ᵥ D.twistedKillingForm y *ᵥ u + w ⬝ᵥ D.twistedKillingForm y *ᵥ w := by
  have p : 0 ≤ (u + twistMatrix D.L y *ᵥ w) ⬝ᵥ D.twistedKillingForm y *ᵥ (u + twistMatrix D.L y *ᵥ w) := m.2.posSemidef.dotProduct_mulVec_nonneg _
  have s : ∀ a b, a ⬝ᵥ D.twistedKillingForm y *ᵥ b = b ⬝ᵥ D.twistedKillingForm y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.twistedKillingForm y)ᵀ = D.twistedKillingForm y from m.2.1, dotProduct_comm]
  have e : ∀ v, D.twistedKillingForm y *ᵥ v = -(killingMatrix2 D.L ℝ *ᵥ twistMatrix D.L y *ᵥ v) := fun v => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, s (_ *ᵥ w) u, e (_ *ᵥ w), mulVec_mulVec w, involution_mul_self m.1, one_mulVec,
    dotProduct_neg, dotProduct_neg, killing_symm u, killing_symm (_ *ᵥ w)] at p
  rw [e w, dotProduct_neg]
  linarith
section
variable {ι : Type} {r : ι → Vec2 D.n ℝ} {s t u : ι} (e : r u = r s + r t)
  (hr : ∀ s t u, ad D.L ℝ (r s) *ᵥ r t = 0 ∧ ad D.L ℝ (r s) * ad D.L ℝ (r t) * ad D.L ℝ (r u) = 0)
include hr e
theorem flow_comp_of_combined_direction {w : ℂ} (hx : x ∈ D.X) (p : D.IsAdjointDomainShift (w • permutationTags (r t)) x x') (q : D.IsAdjointDomainShift (w • permutationTags (r s)) x' y) : D.IsAdjointDomainShift (w • permutationTags (r u)) x y := by
  obtain ⟨A1, -, hAdEstimate⟩ := domain_automorphism_properties3 D
  have m : ∀ a, ad D.L ℂ (w • permutationTags a) = w • ofRealHom.mapMatrix (ad D.L ℝ a) := fun a => by rw [ad_smul, ad_complexify]; rfl
  have z : ∀ s t u, ad D.L ℂ (w • permutationTags (r s)) * ad D.L ℂ (w • permutationTags (r t)) * ad D.L ℂ (w • permutationTags (r u)) = 0 := fun s t u => by
    simp only [m, smul_mul_assoc, mul_smul_comm, ← map_mul, (hr _ _ _).2, map_zero, smul_zero]
  have k : Commute (ad D.L ℂ (w • permutationTags (r s))) (ad D.L ℂ (w • permutationTags (r t))) := by
    rw [m, m]
    exact ((Commute.map (sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, (hr s t s).1, ad_zero])) _).smul_left _).smul_right _
  have := (((hAdEstimate x hx).2.2.2 _ x' (A1 _ ((pow_three' _).trans (z t t t))) p).2.1 _ y (A1 _ ((pow_three' _).trans (z s s s)))).1 q
  rwa [show D.e2 (w • permutationTags (r s)) * D.e2 (w • permutationTags (r t)) = D.e2 (w • permutationTags (r u)) from (truncExp_add_of_commute k (z _ _ _) (z _ _ _)).symm.trans
    (congrArg quadraticExp (by rw [e, m, m, m, ad_add, map_add, smul_add]))] at this
theorem admissible_combined_direction (p : SlotIndex (r s)) (q : SlotIndex (r t)) : SlotIndex (r u) := fun w a x b =>
  let ⟨_, c⟩ := q w a x b; (p w a _ c.1).imp fun _ => flow_comp_of_combined_direction e hr b c
theorem change_support_weight_bound (hStepAux5 : EventualDomainAndChartBounds) (k1_2 : AdjointPairs) (s1 : WeightedSlTwoNormEstimate) (p : SlotIndex (r s)) (q : SlotIndex (r t)) (T : IsSplitGadget (r u) h f) : ad D.L ℝ h *ᵥ r s = (2 : ℝ) • r s := by
  refine weight_two_of_killing_orthogonal T fun l hl w o => ?_
  by_contra z
  obtain ⟨_, G⟩ := hStepAux5 D
  obtain ⟨b, G, -⟩ := G.exists
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, c⟩ := exists_form_le_mul_norm_sq D.y₀
  obtain ⟨R, hR⟩ := exists_nat_ge (max (max (b : ℝ) (b * C)) (max ‖r u‖ (max ‖h‖ ‖f‖)))
  simp only [max_le_iff, Nat.cast_le] at hR
  obtain ⟨B, hBNonneg, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ slotDegree 4 R * ‖w‖ ^ 2 = B := ⟨_, by positivity, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * (w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ r s) = B + 1 := ⟨_, div_mul_cancel₀ _ z⟩
  obtain ⟨τ, hTauPos, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ μ ^ 2 * A 1 b + B + 1 = τ := ⟨_, by positivity, rfl⟩
  have im : 0 ≤ (I * τ).im := by simpa using hTauPos.le
  obtain ⟨x', a1⟩ := q _ im _ x0
  obtain ⟨y, a2⟩ := p _ im _ a1.1
  have my := connectedComponentIn_subset _ _ a2.1
  have hAdjointEstimate := (k1_2 D b _ G ((pow_three' _).trans (hr s s s).2) p τ hTauPos.le _ a1.1 y a2).2
  have hTauEstimate := s1 D R _ h f y τ (le_trans G.scaleChain.1 hR.1.1) ⟨G.scaleChain.2.1.trans hR.1.1, fun i j k => (G.scaleChain.2.2 i j k).trans (Int.ofNat_le.2 hR.1.1)⟩
    my T hR.2.1 hR.2.2.1 hR.2.2.2 hTauPos.le (fun v => ((k1_2 D b _ G T.1 (admissible_combined_direction e hr p q) τ hTauPos.le _ x0 y (flow_comp_of_combined_direction e hr x0 a1 a2)).1 v).trans
      ((mul_le_mul_of_nonneg_left (c v) b.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right hR.1.2 (sq_nonneg _))))) l w o
  have hScaledRelation := pair2 my ((τ * μ) • r s) w
  rw [form_of_real_eq_dot_product] at hAdjointEstimate hTauEstimate
  have hMulZpowLe := (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (show 1 ≤ 1 + τ by linarith) hl)
    (my.2.posSemidef.dotProduct_mulVec_nonneg w)).trans hTauEstimate
  rw [_root_.zpow_neg_one, mul_inv_le_iff₀ (by positivity), hB] at hMulZpowLe
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hScaledRelation
  rw [mul_assoc τ, hμ] at hScaledRelation
  have hQuadFormLe : w ⬝ᵥ D.twistedKillingForm y *ᵥ w ≤ B * (1 + τ) := hMulZpowLe
  nlinarith [mul_le_mul_of_nonneg_left hAdjointEstimate (sq_nonneg μ), mul_nonneg hBNonneg hTauPos.le]
end

theorem real_weight_iff_rat_weight {h w : Vec2 D.n ℚ} {l : ℤ} : HasAdjointWeight (countable_algebraicClosure_rat h) l (countable_algebraicClosure_rat w) ↔ ad D.L ℚ h *ᵥ w = (l : ℚ) • w := by
  rw [HasAdjointWeight, ad_cast_mulVec_cast, funext_iff, funext_iff]
  simp only [countable_algebraicClosure_rat, Pi.smul_apply, smul_eq_mul]
  norm_cast
theorem compatible_weights_of_flow_estimates (hStepAux5 : EventualDomainAndChartBounds) (k1_2 : AdjointPairs) (s1 : WeightedSlTwoNormEstimate) : CompatibleSlTwoTriples := fun D R a N g s hInput p => by
  have q0 : realMatrix (0 : SquareMatrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have c0 : countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have hAdTripleMulZero : ∀ s t u : Finset (Fin a), ad D.L ℚ (∑ j ∈ s, N j) * ad D.L ℚ (∑ j ∈ t, N j) * ad D.L ℚ (∑ j ∈ u, N j) = 0 :=
    fun s t u => by simp only [ad_sum, sum_mul, mul_sum, (hInput.2.2 _ _ _).2, sum_const_zero]
  have hr : ∀ s t u : Finset (Fin a), ad D.L ℝ (countable_algebraicClosure_rat (∑ j ∈ s, N j)) *ᵥ countable_algebraicClosure_rat (∑ j ∈ t, N j) = 0 ∧
      ad D.L ℝ (countable_algebraicClosure_rat (∑ j ∈ s, N j)) * ad D.L ℝ (countable_algebraicClosure_rat (∑ j ∈ t, N j)) * ad D.L ℝ (countable_algebraicClosure_rat (∑ j ∈ u, N j)) = 0 := fun s t u =>
    ⟨by simp only [ad_cast_mulVec_cast, ad_sum, sum_mulVec, mulVec_sum, fun i j => (hInput.2.2 i j i).1, sum_const_zero, c0],
      by simp only [ad_rat_cast_real, ← ratMatrixToReal_mul, hAdTripleMulZero, q0]⟩
  have hAlgebraicSum : ∀ t : Finset (Fin a), SlotIndex (countable_algebraicClosure_rat (∑ j ∈ t, N j)) := fun t => by
    induction t using Finset.cons_induction with
    | empty =>
      refine fun w _ x m => ⟨x, m, ?_⟩
      rw [sum_empty, c0, show permutationTags (0 : Vec2 D.n ℝ) = 0 from rfl, smul_zero, e2, ad_zero]
      simp
    | cons k t m ih =>
      have := admissible_combined_direction (s := {k}) (t := t) (u := cons k t m) (by rw [sum_cons, sum_singleton, ratCast_add]) hr (by rw [sum_singleton]; exact p k) ih
      exact this
  have hWeightTwoSubsum : ∀ (u : Finset (Fin a)) h f, hBetaLe5 (∑ j ∈ u, N j) h f → ∀ t ⊆ u, HasAdjointWeight (countable_algebraicClosure_rat h) 2 (countable_algebraicClosure_rat (∑ j ∈ t, N j)) := fun u h f T t m => by
    have := change_support_weight_bound (u := u) (s := t) (t := u \ t) (h := countable_algebraicClosure_rat h) (f := countable_algebraicClosure_rat f) (by rw [← ratCast_add, add_comm, sum_sdiff m]) hr hStepAux5 k1_2 s1 (hAlgebraicSum _) (hAlgebraicSum _)
      ⟨(pow_three' _).trans (hr u u u).2, by rw [ad_cast_mulVec_cast, T.2.1], by simpa only [HasAdjointWeight, Int.cast_ofNat] using (real_weight_iff_rat_weight (l := 2)).2 T.2.2.1,
        by simpa only [HasAdjointWeight, Int.cast_neg, Int.cast_ofNat, neg_smul] using (real_weight_iff_rat_weight (l := -2)).2 (T.2.2.2.trans (neg_smul _ _).symm)⟩
    simpa only [HasAdjointWeight, Int.cast_ofNat] using this
  obtain ⟨h, f, P, l, h1, h2, h3, h4, H⟩ := exists_commuting_triples_and_weight_basis g s hInput.1 (e := fun k => ∑ j ∈ Iic k, N j) (fun k i => by
    rw [Finset.sum_apply]
    exact B.tracedHeight.heightAtMost_E_succ (k := 0) g ⟨_, B.heightAtMost_sum _ fun j => height_of_polynomial_bound (hInput.2.1 j i), ((GrowthBounds.Le.pairSub (j := 0) le_rfl).add (.pairSub le_rfl)).pow
      (.pairSub ((card_le_univ _).trans ((Fintype.card_fin a).trans_le hInput.1)))⟩) (fun k => (pow_three' _).trans (hAdTripleMulZero _ _ _))
    fun k h f T j m => real_weight_iff_rat_weight.1 (hWeightTwoSubsum _ h f T _ (Iic_subset_Iic.2 m))
  exact ⟨h, f, P, l, h1, h2, h3, h4, fun k => ⟨(H k).1, fun j m => by
    simpa only [sum_singleton] using hWeightTwoSubsum _ _ _ (H k).1 {j} (by simpa using m),
    fun j => real_weight_iff_rat_weight.2 (((H k).2.1 j).trans (zero_smul ℚ _).symm), fun i => ⟨real_weight_iff_rat_weight.2 ((H k).2.2 i).1, ((H k).2.2 i).2⟩⟩⟩

end PureShimuraBounds2.HeightSizeComparisons.RationalSlTwoWeights
