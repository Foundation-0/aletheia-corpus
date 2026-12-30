module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
public import AbcConjecture.Foundations.Places.FiberBounds.NodeFibers
public import AbcConjecture.Foundations.Places.FiberBounds.NodeFibers.Sum
public import AbcConjecture.Foundations.Places.FiberBounds.Contact
public import AbcConjecture.Foundations.Places.FiberBounds.Contact.Fiber
public import AbcConjecture.Foundations.Places.FiberBounds.Contact.TorsionSum
public import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.LowerBound
public import AbcConjecture.Foundations.Places.VolumeMonotonicity
public import AbcConjecture.Foundations.Places.VolumeMonotonicity.Tower
public import AbcConjecture.NumberFields.Effective.NumericalConstants.ReductionLaws
public import AbcConjecture.NumberFields.Effective.NumericalConstants.NodeBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
variable {A : Arith} (d : Degree A)
theorem _root_.AbcNumberFields.E.Numerals.nodeLaw_of {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (gam : d.GamRedLaw C₀) (hC : 16 * C₀ + 416 ≤ C) : d.NodeLaw C := by
  intro k E p hp
  exact ⟨Arith.fin_h_fib E.toData E.fin (NodeFibers.cast_ne_zero ℚ hp), NodeFibers.node_bounds d E h₀ gam hC hp⟩


theorem _root_.AbcNumberFields.E.Numerals.nodeLaw_ge {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.NodeLaw C :=
  AbcNumberFields.E.Numerals.nodeLaw_of d (h₀ := by norm_num) (gam := AbcNumberFields.E.Numerals.gamRedLaw_ge d (le_refl (90 : ℝ))) hC


theorem _root_.AbcNumberFields.E.Numerals.contactLaw_of {C₀ C : ℝ} (hC₀ : d.GamRedLaw C₀) (hC : C₀ + 96 ≤ C) : d.ContactLaw C := by
  intro k E h₀
  exact ⟨Contact.evalZeroTorsion E, Contact.evalZeroTorsion_nonneg E, Contact.sum_evalZeroTorsion_le_of_deg_Gamma d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => Contact.le_b_fib d E ℓ h₀ hu hoff fin hz⟩


theorem _root_.AbcNumberFields.E.Numerals.contactLaw_ge {C : ℝ} (hC : 90 + 96 ≤ C) : d.ContactLaw C :=
  AbcNumberFields.E.Numerals.contactLaw_of d (hC₀ := AbcNumberFields.E.Numerals.gamRedLaw_ge d (le_refl (90 : ℝ))) hC


theorem _root_.AbcNumberFields.E.Numerals.abcPointLaw_of {C₁ C₂ C₃ C : ℝ} (star : d.PointEvalLaw C₁) (hC₁ : 0 ≤ C₁) (gam : d.GamLaw C₂) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (inf4 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.Fin' z → HarderNarasimhan.IsIntegerLabel z R → 1 ≤ |x| →
      d.ratVolume (Arith.towerSub z R) (towerRow x R) ≤ z.mean * Real.log |(x : ℝ)| + C₃ * R ^ 2 * Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.AbcPointLaw C := by
  intro a b c E R₀ R₁ ν ha hab add cop hR₀ hR₁
    fin range rows off
  have h : AbcPoint.Four a b c E R₀ R₁ ν := ⟨ha, hab, add, cop, hR₀, hR₁, fin, range, rows, off⟩
  have RR := h.RR
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have tower := inf4 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at tower
  have above := h.above d star
  have below := h.below d tower
  have sections := gam h.three ν (2 * E.RR) (by rw [h.three_totalRange_eq]; omega)
  simp only [AbcPoint.Four.three, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degTw ν (h.three.Gam (2 * E.RR)) at sections
  have m₁ := AbcPoint.margin_le_of_le_eight_mul_sq (m := 2 * E.RR + 2 * R₁) (n := E.RR) (by omega) (by nlinarith)
  have m₂ := AbcPoint.margin_le_of_le_eight_mul_sq (m := 4 * R₀ + 3) (n := E.RR) (by omega) (by nlinarith)
  have m₃ := AbcPoint.margin_le_of_le_eight_mul_sq (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.RR + 2 * R₁)) (n := E.RR) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.RR := by exact_mod_cast (by omega : R₀ ≤ E.RR)
  have n₁ : (R₁ : ℝ) ≤ E.RR := by exact_mod_cast (by omega : R₁ ≤ E.RR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.RR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have cube : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * mg (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := margin_nonneg₂ (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left cube hC₁
  have e₆ := mul_le_mul_of_nonneg_left cube hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith


theorem _root_.AbcNumberFields.E.Numerals.abcPointLaw_ge {C : ℝ} (hC : 200 + 8 * 90 + 2 * 160 + 329 ≤ C) : d.AbcPointLaw C :=
  AbcNumberFields.E.Numerals.abcPointLaw_of d (star := AbcNumberFields.E.Numerals.pointEvalLaw_ge d (le_refl (200 : ℝ))) (hC₁ := by norm_num) (gam := AbcNumberFields.E.Numerals.gamLaw_ge d (le_refl (90 : ℝ))) (hC₂ := by norm_num) (hC₃ := by norm_num)
    (inf4 := fun _ _ _ hfin hz hx => VolMon.ratVolume_towerRow_le_explicit d hfin hz hx) hC

end Degree
end AbcFoundations
