/- Reading edition
Combines irreducible ideal facts with analytic frame coordinates to prove that sections
with poles of controlled chart exponents cannot be regular with unit weight.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.D.DiscreteValuationAtSmoothPoints

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FieldDescent
open MvPolynomial IntermediateField Set
open DerivationHeights.Frame2.J (map_log_jacobian_det jacobian_val_le_of_perm_bound)

theorem chart_exponents_obstruct_sections (irreducible_ideal_facts_proof : UniformPoints2.irreducibleIdealFacts) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.chartExponentsObstructSections := by
  intro k K _ _ _ _ fg σ _ _ u D hDSpec m f pole hTarget
  obtain ⟨η, q, χ, A, B, i, D', top, hExtInput, hTorsionEval, z, q0, hBoundedPreds, hBSpec, twistedPotential, e⟩ := pole
  have id := ((irreducible_ideal_facts_proof k K σ).2 η hExtInput.tb.1).1 χ z hTorsionEval
  obtain ⟨O, coordWeight, m1, hSecondFactor, hRhoInvMul, st⟩ := exists_derivation_stable_valuation_subring top (o := none) (i := some i) (Option.some_ne_none i).symm (hExtInput.tb.1.ne_zero i) z
    (fun a p => Ideal.mem_span_singleton.1 (id.le p)) q0 hBoundedPreds twistedPotential
  obtain ⟨w, hw, l⟩ := hTarget O ⟨coordWeight, fun c => by simpa using m1 (C c)⟩
  have ch := ((hDualDerivations k K fg σ u hDSpec.tb).2 _ D' hExtInput).2 D hDSpec w
  have hValLeOne : O.valuation (map_log_jacobian_det D' w) ≤ 1 := jacobian_val_le_of_perm_bound w fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 (st _ (fun j p => by
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 p
    rw [show D' (τ b) (η (some j)) = _ from hExtInput.dual (τ b) j]
    split_ifs
    · exact one_mem _
    · exact zero_mem _) _ (hw b))
  have hMulMem : f * map_log_jacobian_det D' u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    rw [one_mul] at l
    refine (mul_le_mul' l le_rfl).trans ?_
    rw [← mul_pow, ← map_mul, mul_comm, ← ch]
    exact pow_le_one' hValLeOne m
  obtain ⟨hPartOne, hPartTwo⟩ := hRhoInvMul B hBSpec
  refine hSecondFactor ?_
  rw [show (η (some i))⁻¹ = aeval η A * (f * map_log_jacobian_det D' u ^ m) * (aeval η B)⁻¹ from inv_eq_of_mul_eq_one_right (by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← e, mul_inv_cancel₀ hPartOne])]
  exact mul_mem (mul_mem (m1 A) hMulMem) hPartTwo
end UniformPoints2.FieldDescent
