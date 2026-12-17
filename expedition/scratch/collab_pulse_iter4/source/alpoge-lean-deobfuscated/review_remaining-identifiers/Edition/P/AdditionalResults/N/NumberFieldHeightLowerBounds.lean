/- Reading edition
A number field version of the rescaling, ratio lower bound and monotonicity results,
assembled into the main bounded height input over the chosen field.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.N.NumberFieldHeightEstimates
import P.AdditionalResults.A.AffineWeightedSystemHeightBounds
set_option autoImplicit false

attribute [local irreducible] SupplementaryConsequences.slotDegree

namespace ValuationHeights3.Setting
end ValuationHeights3.Setting
namespace DynamicalHeightDescent.Setting
open ValuationHeights3 ValuationHeights3.Setting
variable [HeightEliminationData]
open MvPolynomial Height Matrix
open ArithmeticBackground (Qbar)
noncomputable section

theorem toFiltration_smul2 {M : ℕ} (I : Ideal (MvPolynomial (Fin (M + 1)) Qbar)) (hI : BoundContext.Hom I)
    (x : Fin (M + 1) → Qbar) (t : Qbar) (h : I ≤ BoundContext.defectIdeal Qbar x) : I ≤ BoundContext.defectIdeal Qbar (t • x) := by
  intro P hP
  have key : ∀ m, aeval (t • x) (homogeneousComponent m P) = 0 := fun m => by
    rw [ArithmeticBackground.aeval_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous m P)]
    have := h (hI P hP m)
    simp only [BoundContext.defectIdeal, RingHom.mem_ker] at this
    rw [this, mul_zero]
  simp only [BoundContext.defectIdeal, RingHom.mem_ker]
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun m _ => key m

theorem lower_of_div_coordinate {M : ℕ} (r : Fin (M + 1) → BaseField) (j : Fin (M + 1)) :
    DynamicalHeightDescent.M.Lower (SupplementaryConditions.logHouse r) (fun i => r i / r j) := fun i => log_house_one_div_le r i j

theorem lo_le_p_mul_lo {ι : Type} {U V : ℝ} {q : ι → BaseField} (h : DynamicalHeightDescent.M.Lower U q) (hUV : U ≤ V) : DynamicalHeightDescent.M.Lower V q := by
  intro i
  exact (h i).trans hUV

theorem point2 : DynamicalHeightDescent.M.BoundedPointLowerBound := by
  intro M κ δ D k G hValid hDataAux U hUSpec H hH
  have := hValid.le
  have := D.two
  obtain ⟨x, hxP, hxH⟩ := hValid.dense H hH
  obtain ⟨-, e, -, he⟩ := hH
  obtain ⟨c, hcNext⟩ := hValid.next (l := 1) (D.lower_left_trace_eq_zero (by omega) hxP)
  have hxU := hUSpec x (D.lower_left_trace_eq_zero (by omega) hxP)
  have hyU := hUSpec _ hcNext
  rw [Matrix.one_mulVec] at hxU hyU
  obtain ⟨hx0, hxI, hxq, -⟩ := hxP
  obtain ⟨hy0, -, hxqSpec, -⟩ := hcNext
  choose q hq using hxq
  choose q' hq' using hxqSpec
  have ex : x = algebraMap BaseField Qbar ∘ q := funext hq
  have hScaledEq : c • DerivationHeights.map_mem2 D.F x = algebraMap BaseField Qbar ∘ q' := funext hq'
  rw [ex, SupplementaryConsequences.C.PolynomialHeightBounds.affineHeight_comp_embedding] at hxU
  rw [hScaledEq, SupplementaryConsequences.C.PolynomialHeightBounds.affineHeight_comp_embedding] at hyU
  obtain ⟨m, hm⟩ : ∃ m, q m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext fun i => (hq i).trans (by simp [h i]))
  obtain ⟨m', hm'⟩ : ∃ m, q' m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext fun i => (hq' i).trans (by simp [h i]))
  have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
  have hm0 : ((q m : BaseField) : Qbar) ≠ 0 := cast_ne_zero2 hm
  have hqNe : ((q' m' : BaseField) : Qbar) ≠ 0 := cast_ne_zero2 hm'
  have hInvNe : ((q m : BaseField) : Qbar)⁻¹ ≠ 0 := inv_ne_zero hm0
  have hRatioEq : (fun i => ((q i / q m : BaseField) : Qbar)) = ((q m : BaseField) : Qbar)⁻¹ • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hq i, cast_div2, div_eq_inv_mul]
  refine ⟨fun i => ((q i / q m : BaseField) : Qbar), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨by rw [hRatioEq]; exact toFiltration_smul2 D.I D.hom x _ hxI, fun i => q i / q m, fun i => q' i / q' m',
      c * (((q m : BaseField) : Qbar)⁻¹ ^ δ)⁻¹ * ((q' m' : BaseField) : Qbar)⁻¹,
      lo_le_p_mul_lo (lower_of_div_coordinate q m) hxU, lo_le_p_mul_lo (lower_of_div_coordinate q' m') hyU,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hInvNe))) (inv_ne_zero hqNe), rfl, ?_⟩
    funext j
    dsimp only
    have happ : DerivationHeights.map_mem2 D.F (((q m : BaseField) : Qbar)⁻¹ • x) j =
        ((q m : BaseField) : Qbar)⁻¹ ^ δ * DerivationHeights.map_mem2 D.F x j := ArithmeticBackground.aeval_smul_of_is_homogeneous (D.mapFilt j) _ x
    have hCoordEq : c * DerivationHeights.map_mem2 D.F x j = ((q' j : BaseField) : Qbar) := hq' j
    have htd : ((q m : BaseField) : Qbar)⁻¹ ^ δ ≠ 0 := pow_ne_zero _ hInvNe
    rw [hRatioEq, Pi.smul_apply, smul_eq_mul, happ, cast_div2, div_eq_mul_inv, ← hCoordEq]
    rw [show c * (((q m : BaseField) : Qbar)⁻¹ ^ δ)⁻¹ * ((q' m' : BaseField) : Qbar)⁻¹ *
        (((q m : BaseField) : Qbar)⁻¹ ^ δ * DerivationHeights.map_mem2 D.F x j) = c * DerivationHeights.map_mem2 D.F x j * ((q' m' : BaseField) : Qbar)⁻¹ *
        ((((q m : BaseField) : Qbar)⁻¹ ^ δ) * (((q m : BaseField) : Qbar)⁻¹ ^ δ)⁻¹) by ring,
      mul_inv_cancel₀ htd, mul_one]
  · rw [hRatioEq, SupplementaryConditions.eval_smul_of_isHomogeneous2 he]
    exact mul_ne_zero (pow_ne_zero _ hInvNe) hxH

end
end DynamicalHeightDescent.Setting
