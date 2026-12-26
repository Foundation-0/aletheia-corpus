/- Reading edition
Shows score functions vanish at bottom and top, expresses Gram pairings with centered
filtrations via first moments, and controls steps of sums scaled by 1/(4R).
-/

module
public import P.AuxiliaryBounds.H.HeightScoreSubmodularity
public import P.AuxiliaryBounds.I.IntegratedReductionGramFormula
public import P.ZeroEstimates.G.GridBoundedConvolutionIntegralBound
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.U.UltraproductFiltrationLimitClosure
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.HeightScores
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

namespace CenteredGram

theorem score_bot_eq_zero (ν : h.LocalPointData) (s : Finset (Place2 L)) (u : ∀ p : Place2 L, (h.A.res p.1.P).M.F) :
    ratIndicator h ν s u ⊥ = 0 := by
  have hr : ∀ p : Place2 L, (h.res p).red (⊥ : h.W.M.Sub Unit) = ⊥ := fun p =>
    CompleteValuedLattice.eq_bot_of_val_nonpos (by
      rw [FiniteRankModel.val_eq_dim, (h.res p).dim_red, FiniteRankModel.dim_bot])
  simp [ratIndicator, h.score_bot, IndexSet.lift_bot, hr, Filtration2.indicator_bot, Closed2.heightAt_bot (ν.n _).pt.2]

theorem score_top_eq_zero (ν : h.LocalPointData) (s : Finset (Place2 L)) (u : ∀ p : Place2 L, (h.A.res p.1.P).M.F)
    (hFirstMomentZero9 : ∀ p, (u p).mean2 = 0) : ratIndicator h ν s u ⊤ = 0 := by
  have hb : ∀ p : Place2 L, (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage ⊤) (ν.n p).pt.1 = 0 := fun p => by
    have h1 := Closed2.heightAt_origin_pow (ι := Unit) (ν.n p).pt.2
    have h2 := ν.volume3 p
    simp only [IndexSet.volume3] at h2
    have hUnitPowEq : SubmoduleModel.Sub.pow Unit (h.stageFactor p).T.o = (h.stageFactor p).T.o := SubmoduleModel.Sub.ext fun x => by
      rw [SubmoduleModel.Sub.mem_step_iff_fixed]
      exact ⟨fun hx => hx (), fun hx _ => hx⟩
    rw [IndexSet.lift_top2]
    rw [hUnitPowEq] at h1
    simpa [h2] using h1
  simp [ratIndicator, h.score_top, hb, (h.res _).red_top, Filtration2.indicator_top, Filtration2.inner_const_left, hFirstMomentZero9]

theorem mass_res_unit_eq_one (p : Place2 L) : mass2 ((h.A.res p.1.P).M.Sub Unit) = 1 := by
  rw [FiniteRankModel.lattice_unitDim_eq]; exact (h.A.res p.1.P).mass

theorem gram_centered_right {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : mass2 𝔏 = 1) (x B : Filtration2 𝔏) :
    pairing2 x B.center2 = pairing2 x B - x.mean2 * B.mean2 := by
  have h1 := Filtration2.inner_truncation hm x B.center2
  have h2 := Filtration2.inner_truncation hm x B
  rw [Filtration2.truncation_idempotent hm, Filtration2.degree_truncation hm, mul_zero, sub_zero] at h1
  linarith

theorem gram_centered_both {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : mass2 𝔏 = 1) (x B : Filtration2 𝔏) :
    pairing2 x.center2 B.center2 = pairing2 x B.center2 := by
  have h1 := Filtration2.inner_truncation hm x B.center2
  rw [Filtration2.truncation_idempotent hm, Filtration2.degree_truncation hm, mul_zero, sub_zero] at h1
  exact h1

theorem norm_centered_box_sq_eq_add_gram {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : mass2 𝔏 = 1) (x y : Filtration2 𝔏) :
    norm2 (x ⊞₂ y).center2 ^ 2 = pairing2 x (x ⊞₂ y).center2 + pairing2 y (x ⊞₂ y).center2 := by
  rw [gram_centered_right hm, gram_centered_right hm, Filtration2.normOf_truncation_sq hm, Ultralimit3.norm_sq_box_eq_gram_add, Filtration2.degree_box,
    inner_comm x, inner_comm y]
  ring

def invFourRadius (R : ℝ) : ℝ≥0 := Real.toNNReal (4 * R)⁻¹

theorem degree_scale_coe {R : ℝ} (hR : 0 < R) : (invFourRadius R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

theorem scaled_centered_step_bounds {𝔏 : Type} [CompleteValuedLattice 𝔏] {B : Filtration2 𝔏} {R : ℝ} (hR : 0 < R) (hB : IsBoundedBy B (R + R)) :
    (invFourRadius R • B.center2).step ((-(2 * R) - B.mean2) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.mean2) / (4 * R) + 1 < a → (invFourRadius R • B.center2).step a = ⊥ := by
  unfold IsBoundedBy at hB
  obtain ⟨hB1, hBSecond⟩ := hB
  have hScaleNeZero : invFourRadius R ≠ 0 := by
    intro h0
    have h1 := degree_scale_coe hR
    rw [h0, NNReal.coe_zero] at h1
    have h2 : (0 : ℝ) < (4 * R)⁻¹ := by positivity
    linarith
  have hScaledStepEq : ∀ a, (invFourRadius R • B.center2).step a = B.step (a * (4 * R) + B.mean2) := fun a => by
    rw [Filtration2.smul_step_of_ne_zero hScaleNeZero, Filtration2.center2, Filtration2.step_translate, degree_scale_coe hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [hScaledStepEq]
    have he : (-(2 * R) - B.mean2) / (4 * R) * (4 * R) + B.mean2 = -(R + R) := by
      rw [div_mul_cancel₀ _ h4.ne']; ring
    rw [he]; exact hB1
  · rw [hScaledStepEq]
    apply hBSecond
    have hm := mul_lt_mul_of_pos_right ha h4
    rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
    linarith

def scaledCenteredSum (y z : h.W.M.F) (R : ℝ) (p : Place2 L) : (h.A.res p.1.P).M.F :=
  invFourRadius R • (h.restrictValue p y ⊞₂ h.restrictValue p z).center2

theorem reduce_add_defect_identity (p : Place2 L) (y z : h.W.M.F) {R : ℝ} (hR : 0 < R) :
    h.reductionDefectTerm p y z R = pairing2 (h.restrictValue p y) (scaledCenteredSum h y z R p) + pairing2 (h.restrictValue p z) (scaledCenteredSum h y z R p) -
      pairing2 (h.restrictValue p (y ⊞₂ z)) (scaledCenteredSum h y z R p) := by
  have hm := mass_res_unit_eq_one h p
  unfold LocalExpansionData.reductionDefectTerm scaledCenteredSum
  rw [inner_smul_right2, inner_smul_right2, inner_smul_right2, degree_scale_coe hR, gram_centered_both hm, norm_centered_box_sq_eq_add_gram hm]
  rw [div_eq_mul_inv]; ring

end CenteredGram

theorem box_estimate_of_components : ∃ c : ℝ, ∀ supportedSet ≥ c, h.BoxDefectLowerBound supportedSet := by
  refine ⟨96, fun supportedSet hDCondition => ?_⟩
  intro y z δ R hδ hDeltaLeR hYCondition hZCondition my hZSpec ν s hs
  have hR : 0 < R := lt_of_lt_of_le hδ hDeltaLeR
  have hFirstMomentZero9 : ∀ p, (CenteredGram.scaledCenteredSum h y z R p).mean2 = 0 := fun p => by
    unfold CenteredGram.scaledCenteredSum
    rw [Filtration2.degree_smul, Filtration2.degree_truncation (CenteredGram.mass_res_unit_eq_one h p), mul_zero]
  have hYBounded : IsBoundedBy y R := by unfold IsBoundedBy; exact ⟨my.2.1, my.2.2⟩
  have hZBounded : IsBoundedBy z R := by unfold IsBoundedBy; exact ⟨hZSpec.2.1, hZSpec.2.2⟩
  have hBoxEstimate := fun p : Place2 L => CenteredGram.scaled_centered_step_bounds hR
    (IsBoundedBy.box ((LocalExpansionData.reduce_range_and_grid h p (y := y) (δ := δ) (R := R)).1 hYBounded)
      ((LocalExpansionData.reduce_range_and_grid h p (y := z) (δ := δ) (R := R)).1 hZBounded))
  have hsup : ∀ S ∈ {S | h.W.Generated S}, ∀ S' ∈ {S | h.W.Generated S},
      ratIndicator h ν s (CenteredGram.scaledCenteredSum h y z R) S + ratIndicator h ν s (CenteredGram.scaledCenteredSum h y z R) S' - 4 ≤
        ratIndicator h ν s (CenteredGram.scaledCenteredSum h y z R) (S ⊔ S') + ratIndicator h ν s (CenteredGram.scaledCenteredSum h y z R) (S ⊓ S') :=
    fun S hS S' hS' => ratIndicator_add_sub_four_le_sup_add_inf h ν s (CenteredGram.scaledCenteredSum h y z R) hs
      (fun p => (-(2 * R) - (h.restrictValue p y ⊞₂ h.restrictValue p z).mean2) / (4 * R)) (fun p => (hBoxEstimate p).1)
      (fun p a ha => (hBoxEstimate p).2 a ha) hFirstMomentZero9 hS hS'
  have hFieldEstimate := ZeroEstimates.Field.integral_conv_ge_add_sub_log_error (ratIndicator h ν s (CenteredGram.scaledCenteredSum h y z R)) {S | h.W.Generated S}
    (fun a ha b hb => SubmoduleModel.Generated.sup ha hb) (fun a ha b hb => SubmoduleModel.Generated.inf ha hb)
    (CenteredGram.score_bot_eq_zero h ν s _) (CenteredGram.score_top_eq_zero h ν s _ hFirstMomentZero9) (by norm_num : (0 : ℝ) ≤ 4)
    hsup (fun a => hYCondition.2 a) (fun a => hZCondition.2 a) hδ hDeltaLeR my hZSpec
  rw [integral_step_eq_neg_add_sum_gram h ν s _ hFirstMomentZero9 hYCondition, integral_step_eq_neg_add_sum_gram h ν s _ hFirstMomentZero9 hZCondition,
    integral_step_eq_neg_add_sum_gram h ν s _ hFirstMomentZero9 (h.is_finite_basic_box hYCondition hZCondition)] at hFieldEstimate
  have hsum : ∑ p ∈ s, h.logPrimeWeight p * h.reductionDefectTerm p y z R =
      ∑ p ∈ s, h.logPrimeWeight p * pairing2 (h.restrictValue p y) (CenteredGram.scaledCenteredSum h y z R p) +
        ∑ p ∈ s, h.logPrimeWeight p * pairing2 (h.restrictValue p z) (CenteredGram.scaledCenteredSum h y z R p) -
        ∑ p ∈ s, h.logPrimeWeight p * pairing2 (h.restrictValue p (y ⊞₂ z)) (CenteredGram.scaledCenteredSum h y z R p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [CenteredGram.reduce_add_defect_identity h p y z hR]; ring
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg hR.le (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ supportedSet * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hDCondition hl
  rw [hsum]
  nlinarith

end ZeroEstimates.Field.HeightScores
