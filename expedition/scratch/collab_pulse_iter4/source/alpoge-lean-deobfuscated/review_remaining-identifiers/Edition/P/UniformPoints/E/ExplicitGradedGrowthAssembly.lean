/- Reading edition
Bounds a composite arithmetic expression by the growth function at parameter 100² and
combines auxiliary estimates to establish the corresponding uniform bound.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.D.DimensionGrowthAndPolynomialRelations
import P.UniformPoints.S.SubsetProductValuationCharts

set_option autoImplicit false
namespace UniformPoints2.GradedDimensionBounds.W
open MvPolynomial Set Submodule
open UniformPoints2.W (Control E)
theorem composite_growth_le_e_hundred_sq {s a c : ℕ} (ha : a ≤ E (100 ^ 1) s) (hc : c ≤ E (100 ^ 1) (s + a * (2 * s + 1))) :
    (s * (2 * s + 1)) ^ s + (c + (s * (2 * s + 1)) ^ s * (a * (2 * s + 1))) ≤ E (100 ^ 2) s := by
  have s0 : ∀ j, Control 7 j s s := fun _ => .pairSub le_rfl
  have j : Control 7 3 s (2 * s + 1) := .succ_of_scale_by_q (.mul .discriminant_estimates_le_bound (s0 _)) (by decide)
  have m : Control 7 101 s (a * (2 * s + 1)) := .mul (Control.mono ha) j.mono
  have b : Control 7 5 s ((s * (2 * s + 1)) ^ s) := .pow (.mul (s0 _) j) (s0 _)
  have c' : Control 7 300 s c := (Control.map_mem2 hc (.add (s0 _) m)).mono
  have d : Control 7 300 s ((s * (2 * s + 1)) ^ s * (a * (2 * s + 1))) := (Control.mul (b.mono (j' := 101)) m).mono
  exact Control.mono (j := 302) (.add b.mono (.add c' d))
theorem copyIndex (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hJacobianBound2 : UniformBounds2.localJacobianBoundProperties) (bounded_common_section_denominator : UniformPoints2.W.sectionsInBoundedSpan) (hQuotientDenominators : UniformPoints2.W.UniformQuotientDenominatorBound) : UniformPoints2.W.boundedSectionSpan := by
  obtain ⟨a, hACompute, ha⟩ := hQuotientDenominators
  obtain ⟨c', cc, hc⟩ := bounded_common_section_denominator
  refine ⟨_, fun s => composite_growth_le_e_hundred_sq (hACompute s) (cc _), fun s => ?_⟩
  clear hACompute cc
  intro k K _ _ _ _ fg σ _ _ z D coordForm ac _ _ M hBoundedData x l u x1 top _ rel transferHeight binaryEncode m hmLt c cs
  obtain ⟨b, hb⟩ := id x1
  obtain ⟨J, tb⟩ := exists_transcendence_basis_subfamily2 coordForm.tb top
  have lt : Fintype.card σ < Fintype.card (Fin M) := Fintype.card_lt_of_injective_of_notMem J tb.1.injective.of_comp (b := b) fun ⟨i, q⟩ =>
    tb.1.transcendental i (by rw [Function.comp_apply, q, hb]; exact isAlgebraic_one)
  have hCardLt := lt.trans_eq (Fintype.card_fin M)
  obtain ⟨g, hGNe, hg⟩ := binaryEncode (l - m) (Nat.sub_pos_of_lt hmLt)
  have e0 := mul_ne_zero (pow_ne_zero (2 * s) transferHeight.2.1) hGNe
  have mem : ∀ h ∈ UniformBounds2.weightedDerivationSpace D m fun O => UniformBounds2.ht x O ^ c, u ^ (2 * s) * g * h ∈ UniformBounds2.inWidth D (l * (2 * s + 1)) := fun h q => killingMatrix2 transferHeight.2.2.1 hmLt cs hg (UniformBounds2.mem_weightedDerivationSpace_iff.1 q)
  generalize (UniformBounds2.weightedDerivationSpace D m fun O => UniformBounds2.ht x O ^ c) = V at mem ⊢
  obtain ⟨_, rk⟩ := finite_and_finrank_le_of_mul_mem (derivation_space_properties_proof k K fg σ z D coordForm _).1 e0 mem
  replace rk := (rk.trans (transferHeight.2.2.2 _ (Nat.succ_pos _))).trans (discriminant_estimates_le_bound (hCardLt.le.trans hBoundedData)).2
  have mu := pow_mem_graded_submodule (UniformBounds2.ResidueFieldSpecialization.taggedIndex_inv_iff.1 transferHeight.2.2.1 none) (2 * s + 1)
  rw [mul_comm (2 * s + 1), Option.elim_none, mul_one] at mu
  have h := ha s k K fg σ z D coordForm (hCardLt.le.trans hBoundedData) (Fin M) x l u b J transferHeight
  simp only [hb, div_one] at h
  obtain ⟨U, hU⟩ := exists_spanning_family_of_finrank_le rk
  choose p p0 pd hSpanSub2 using fun i => h tb.1 _ (Nat.succ_pos _) _ (mem (U i) (hU.le (subset_span (mem_range_self i)))) _ mu
  obtain ⟨D', hDCoord, -⟩ := (hDualDerivations k K fg σ _ tb).1
  have hy : ∀ i, (x ∘ J) i ∈ span k (range x) := fun i => subset_span (mem_range_self _)
  obtain ⟨d, d0, hd⟩ := hc (s + a s * (2 * s + 1)) M (le_add_right hBoundedData) _ (Nat.le_add_left _ _) k K fg σ _ D' hDCoord x (range_comp_subset_range J x) top fun θ q =>
    (exists_relation_of_translation_bound rel tb hy lt.le q).imp fun P r => ⟨r.1, le_add_right r.2.1, r.2.2⟩
  rw [insert_eq_of_mem x1] at hd
  obtain ⟨U', hU'⟩ := exists_spanning_family_of_finrank_le (le_add_right rk)
  refine ⟨(∏ i, aeval (x ∘ J) (p i)) * (d * (u ^ (2 * s) * g / u ^ (2 * s + 1))), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ q => p0 i (tb.1 (q.trans (map_zero _).symm)))
    (mul_ne_zero d0 (div_ne_zero e0 (pow_ne_zero _ transferHeight.2.1))), U', hU', fun i => ?_⟩
  have q : U' i ∈ span k (range U) := hU.ge (hU'.le (subset_span (mem_range_self i)))
  generalize U' i = w at q ⊢
  induction q using span_induction with
  | mem w q =>
    obtain ⟨i, rfl⟩ := q
    rw [mul_assoc]
    refine all (i := i) (subset_span x1) (fun i => aeval_mem9 (subset_span x1) hy (pd i)) ?_
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div]
    exact hd _ fun O o => bound_of_valuation_le_height_pow (hJacobianBound2 k K fg σ _ D' hDCoord O o).1 (range_comp_subset_range J x) hCardLt (hSpanSub2 i O o.2)
  | zero => exact (mul_zero (_ : K)).symm ▸ zero_mem _
  | add w w' _ _ q q' => exact (mul_add (_ : K) w w').symm ▸ add_mem q q'
  | smul r w _ q => exact (mul_smul_comm r (_ : K) w).symm ▸ smul_mem _ r q
end UniformPoints2.GradedDimensionBounds.W
