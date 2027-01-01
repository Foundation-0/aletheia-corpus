import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary bounds for the standard additive character on a finite cycle. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical Real
noncomputable section

variable {R : ℕ} [NeZero R]
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod R) ℂ)


@[simp] theorem char_norm (z : ZMod R) : ‖χ z‖ = 1 :=
  Circle.norm_coe _

theorem char_chord (z : ZMod R) :
    4 * |(z.valMinAbs : ℝ)| ≤ ‖χ z - 1‖ * R := by
  have hR : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have hb : |(z.valMinAbs : ℝ)| * 2 ≤ (R : ℝ) := by
    have h := z.valMinAbs_mem_Ioc
    have : |z.valMinAbs| * 2 ≤ (R : ℤ) := by
      rw [← abs_of_nonneg (by decide : (0 : ℤ) ≤ 2), ← abs_mul]
      exact abs_le.mpr ⟨h.1.le,h.2⟩
    exact_mod_cast this
  let x := π * z.valMinAbs / R
  have hx : |x| = π * |(z.valMinAbs : ℝ)| / R := by
    unfold x
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hR]
  have hle : |x| ≤ π/2 := by
    rw [hx,div_le_iff₀ hR]
    nlinarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  have hχ : χ z = Complex.exp (Complex.I * ((2*x : ℝ) : ℂ)) := by
    have h := ZMod.stdAddChar_coe (N := R) z.valMinAbs
    rw [ZMod.coe_valMinAbs] at h
    rw [h]
    unfold x
    push_cast
    congr 1
    ring
  rw [hχ,Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num),
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (hle.trans (by linarith [Real.pi_pos]))]
  calc
    _ = 2 * (2/π * |x|) * R := by rw [hx]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.mul_le_sin (abs_nonneg _) hle) (by norm_num)) hR.le

theorem char_mul (z : ZMod R) (i : ℕ) : χ (i*z) = (χ z)^i := by
  rw [← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]

theorem char_geom (z : ZMod R) (n : ℕ) :
    ‖∑ i ∈ range n, χ (i*z)‖ * ‖χ z - 1‖ ≤ 2 := by
  simp only [char_mul]
  rw [← norm_mul,geom_sum_mul]
  simpa [one_add_one_eq_two] using (norm_sub_le ((χ z)^n) 1)

theorem char_shift_geom (z : ZMod R) (n : ℕ) :
    ‖∑ i ∈ range n, χ ((i+1)*z)‖ * ‖χ z - 1‖ ≤ 2 := by
  simp only [add_mul, one_mul, AddChar.map_add_eq_mul, ← sum_mul,norm_mul,char_norm,mul_one]
  exact char_geom z n

end
end Erdos1183.Slot
