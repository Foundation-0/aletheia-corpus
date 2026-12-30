module

public import AbcConjecture.Foundations.Places.FiberBounds.PointEvaluation
import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.LowerBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
variable {A : Arith} (d : Degree A)

theorem abcPointLaw : ∀ᶠ C in atTop, d.AbcPointLaw C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.pointEvalLaw.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, gam, hC₂⟩ := (d.gamLaw.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, hC₃, inf4⟩ := d.ratVolume_towerRow_le
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add cop hR₀ hR₁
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

end Degree
end AbcFoundations
