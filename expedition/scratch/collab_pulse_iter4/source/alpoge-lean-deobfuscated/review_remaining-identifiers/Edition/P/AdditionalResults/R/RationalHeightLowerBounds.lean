/- Reading edition
Shows that defining ideals are stable under scalar rescaling of points, that ratio vectors
of rationals satisfy a height-based lower bound, and that such bounds are monotone in the
threshold.
-/

import P.AdditionalResults.R.RationalHeightEstimates
import P.AdditionalResults.A.AffineWeightedSystemHeightBounds
set_option autoImplicit false

attribute [local irreducible] SupplementaryConsequences.slotDegree

namespace ValuationHeights3.HeightInputs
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

theorem lower_ratio_of_logHeight {M : ℕ} (r : Fin (M + 1) → ℚ) (j : Fin (M + 1)) :
    ValuationHeights3.M.Lower (SupplementaryConditions.logHouse r) (fun i => r i / r j) := by
  intro i
  show SupplementaryConditions.logHouse ![1, r i / r j] ≤ SupplementaryConditions.logHouse r
  rw [logHouse_one_eq_logHeight, logHeight₁_div_eq_logHeight, logHouse_eq_logHeight]
  calc logHeight ![r i, r j] = logHeight (r ∘ ![i, j]) := by
        congr 1; funext l; fin_cases l <;> rfl
    _ ≤ logHeight r := logHeight_comp_le _ _

theorem lo_le_p_mul_lo {ι : Type} {U V : ℝ} {q : ι → ℚ} (h : ValuationHeights3.M.Lower U q) (hUV : U ≤ V) : ValuationHeights3.M.Lower V q := by
  intro i
  exact (h i).trans hUV

theorem point2 : ValuationHeights3.M.RationalPeriodicPointsBounded := by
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
  have ex : x = algebraMap ℚ Qbar ∘ q := funext fun i => by rw [hq i]; simp
  have hScaledEq : c • DerivationHeights.map_mem2 D.F x = algebraMap ℚ Qbar ∘ q' := funext fun i => by rw [hq' i]; simp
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
  have hm0 : ((q m : ℚ) : Qbar) ≠ 0 := Rat.cast_ne_zero.2 hm
  have hqmNeZero : ((q' m' : ℚ) : Qbar) ≠ 0 := Rat.cast_ne_zero.2 hm'
  have hInvNeZero : ((q m : ℚ) : Qbar)⁻¹ ≠ 0 := inv_ne_zero hm0
  have hRatioSmul : (fun i => ((q i / q m : ℚ) : Qbar)) = ((q m : ℚ) : Qbar)⁻¹ • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hq i, Rat.cast_div, div_eq_inv_mul]
  refine ⟨fun i => ((q i / q m : ℚ) : Qbar), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨by rw [hRatioSmul]; exact toFiltration_smul2 D.I D.hom x _ hxI, fun i => q i / q m, fun i => q' i / q' m',
      c * (((q m : ℚ) : Qbar)⁻¹ ^ δ)⁻¹ * ((q' m' : ℚ) : Qbar)⁻¹,
      lo_le_p_mul_lo (lower_ratio_of_logHeight q m) hxU, lo_le_p_mul_lo (lower_ratio_of_logHeight q' m') hyU,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hInvNeZero))) (inv_ne_zero hqmNeZero), rfl, ?_⟩
    funext j
    dsimp only
    have happ : DerivationHeights.map_mem2 D.F (((q m : ℚ) : Qbar)⁻¹ • x) j =
        ((q m : ℚ) : Qbar)⁻¹ ^ δ * DerivationHeights.map_mem2 D.F x j := ArithmeticBackground.aeval_smul_of_is_homogeneous (D.mapFilt j) _ x
    have hcCoeff : c * DerivationHeights.map_mem2 D.F x j = ((q' j : ℚ) : Qbar) := hq' j
    have htd : ((q m : ℚ) : Qbar)⁻¹ ^ δ ≠ 0 := pow_ne_zero _ hInvNeZero
    rw [hRatioSmul, Pi.smul_apply, smul_eq_mul, happ, Rat.cast_div, div_eq_mul_inv, ← hcCoeff]
    rw [show c * (((q m : ℚ) : Qbar)⁻¹ ^ δ)⁻¹ * ((q' m' : ℚ) : Qbar)⁻¹ *
        (((q m : ℚ) : Qbar)⁻¹ ^ δ * DerivationHeights.map_mem2 D.F x j) = c * DerivationHeights.map_mem2 D.F x j * ((q' m' : ℚ) : Qbar)⁻¹ *
        ((((q m : ℚ) : Qbar)⁻¹ ^ δ) * (((q m : ℚ) : Qbar)⁻¹ ^ δ)⁻¹) by ring,
      mul_inv_cancel₀ htd, mul_one]
  · rw [hRatioSmul, SupplementaryConditions.eval_smul_of_isHomogeneous2 he]
    exact mul_ne_zero (pow_ne_zero _ hInvNeZero) hxH

end
end ValuationHeights3.HeightInputs
