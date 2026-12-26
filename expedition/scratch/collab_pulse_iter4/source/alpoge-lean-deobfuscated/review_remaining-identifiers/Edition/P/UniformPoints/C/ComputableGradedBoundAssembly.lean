/- Reading edition
Combines computability assumptions, reduction properties, Jacobian estimates, and an
independent input to derive the stated uniform points bound.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.D.DimensionGrowthAndPolynomialRelations

set_option autoImplicit false
namespace UniformPoints2.GradedDimensionBounds
open MvPolynomial Set Submodule
theorem copyIndex (hArithmetic5 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAnalytic54 : UniformBounds2.localJacobianBoundProperties) (hSectionsBounded : UniformPoints2.sectionsInBoundedSpan) (jac : UniformPoints2.existsUnitJacobianMinor) (left_independent_input_proof : UniformPoints2.ComputableQuotientDenominatorBound) : UniformPoints2.boundedSectionSpan := by
  obtain ⟨a, hACompute, ha⟩ := left_independent_input_proof
  obtain ⟨c', cc, hc⟩ := hSectionsBounded
  have c1 : Computable fun s : ℕ => 2 * s + 1 := Computable.succ.comp ((hArithmetic5 _ id).2 (Computable.const 2) Computable.id).2.1
  have c2 : Computable fun s : ℕ => a s * (2 * s + 1) := ((hArithmetic5 _ _).2 hACompute c1).2.1
  have hPowComp : Computable fun s : ℕ => (s * (2 * s + 1)) ^ s := ((hArithmetic5 _ id).2 ((hArithmetic5 id _).2 Computable.id c1).2.1 Computable.id).2.2.1
  have hCComp : Computable fun s : ℕ => c' (s + a s * (2 * s + 1)) := cc.comp ((hArithmetic5 id _).2 Computable.id c2).1
  refine ⟨_, ((hArithmetic5 _ _).2 hPowComp ((hArithmetic5 _ _).2 hCComp ((hArithmetic5 _ _).2 hPowComp c2).2.1).1).1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D hCoordForm ac _ M hBoundedModel x l u x1 top hScaleChain rel hTransfer hBinEncode m hShiftEq c cs
  obtain ⟨b, hB⟩ := id x1
  have tg := (hScaleChain b).2
  simp only [hB, div_one] at tg
  obtain ⟨J, -, -, -, tb⟩ := jac k K fg σ z D hCoordForm (Fin M) x top ac tg ⊤ (fun _ => ValuationSubring.mem_top _) fun _ => ValuationSubring.mem_top _
  have lt : Fintype.card σ < Fintype.card (Fin M) := Fintype.card_lt_of_injective_of_notMem J tb.1.injective.of_comp (b := b) fun ⟨i, q⟩ =>
    tb.1.transcendental i (by rw [Function.comp_apply, q, hB]; exact isAlgebraic_one)
  have hCardLt := lt.trans_eq (Fintype.card_fin M)
  obtain ⟨g, hGNe, hg⟩ := hBinEncode (l - m) (Nat.sub_pos_of_lt hShiftEq)
  have e0 := mul_ne_zero (pow_ne_zero (2 * s) hTransfer.2.1) hGNe
  have mem : ∀ h ∈ UniformBounds2.weightedDerivationSpace D m fun O => UniformBounds2.ht x O ^ c, u ^ (2 * s) * g * h ∈ UniformBounds2.inWidth D (l * (2 * s + 1)) := fun h q => killingMatrix2 hTransfer.2.2.1 hShiftEq cs hg (UniformBounds2.mem_weightedDerivationSpace_iff.1 q)
  generalize (UniformBounds2.weightedDerivationSpace D m fun O => UniformBounds2.ht x O ^ c) = V at mem ⊢
  obtain ⟨_, rk⟩ := finite_and_finrank_le_of_mul_mem (derivation_space_properties_proof k K fg σ z D hCoordForm _).1 e0 mem
  replace rk := (rk.trans (hTransfer.2.2.2 _ (Nat.succ_pos _))).trans (discriminant_estimates_le_bound (hCardLt.le.trans hBoundedModel)).2
  have mu := pow_mem_graded_submodule (UniformBounds2.ResidueFieldSpecialization.taggedIndex_inv_iff.1 hTransfer.2.2.1 none) (2 * s + 1)
  rw [mul_comm (2 * s + 1), Option.elim_none, mul_one] at mu
  have h := ha s k K fg σ z D hCoordForm (hCardLt.le.trans hBoundedModel) (Fin M) x l u b J hTransfer
  simp only [hB, div_one] at h
  obtain ⟨U, hU⟩ := exists_spanning_family_of_finrank_le rk
  choose p p0 pd hSpanSub2 using fun i => h tb.1 _ (Nat.succ_pos _) _ (mem (U i) (hU.le (subset_span (mem_range_self i)))) _ mu
  obtain ⟨D', hDCoord, -⟩ := (hDualDerivations k K fg σ _ tb).1
  have hy : ∀ i, (x ∘ J) i ∈ span k (range x) := fun i => subset_span (mem_range_self _)
  obtain ⟨d, d0, hd⟩ := hc (s + a s * (2 * s + 1)) M (le_add_right hBoundedModel) _ (Nat.le_add_left _ _) k K fg σ _ D' hDCoord x (range_comp_subset_range J x) top fun θ q =>
    (exists_relation_of_translation_bound rel tb hy lt.le q).imp fun P r => ⟨r.1, le_add_right r.2.1, r.2.2⟩
  rw [insert_eq_of_mem x1] at hd
  obtain ⟨U', hU'⟩ := exists_spanning_family_of_finrank_le (le_add_right rk)
  refine ⟨(∏ i, aeval (x ∘ J) (p i)) * (d * (u ^ (2 * s) * g / u ^ (2 * s + 1))), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ q => p0 i (tb.1 (q.trans (map_zero _).symm)))
    (mul_ne_zero d0 (div_ne_zero e0 (pow_ne_zero _ hTransfer.2.1))), U', hU', fun i => ?_⟩
  have q : U' i ∈ span k (range U) := hU.ge (hU'.le (subset_span (mem_range_self i)))
  generalize U' i = w at q ⊢
  induction q using span_induction with
  | mem w q =>
    obtain ⟨i, rfl⟩ := q
    rw [mul_assoc]
    refine all (i := i) (subset_span x1) (fun i => aeval_mem9 (subset_span x1) hy (pd i)) ?_
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div]
    exact hd _ fun O o => bound_of_valuation_le_height_pow (hAnalytic54 k K fg σ _ D' hDCoord O o).1 (range_comp_subset_range J x) hCardLt (hSpanSub2 i O o.2)
  | zero => exact (mul_zero (_ : K)).symm ▸ zero_mem _
  | add w w' _ _ q q' => exact (mul_add (_ : K) w w').symm ▸ add_mem q q'
  | smul r w _ q => exact (mul_smul_comm r (_ : K) w).symm ▸ smul_mem _ r q
end UniformPoints2.GradedDimensionBounds
