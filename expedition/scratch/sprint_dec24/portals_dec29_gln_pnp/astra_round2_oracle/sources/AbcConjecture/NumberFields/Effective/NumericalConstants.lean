module

public import AbcConjecture.NumberFields.Effective.NumericalConstants.HeightLaws
public import AbcConjecture.Foundations.Preliminaries.Probability.NormalMoments

@[expose] public section

noncomputable section
namespace AbcNumberFields.E.Numerals
open AbcFoundations

theorem normalM4_eq : normalM4 = 3 := by
  have h := AbcFoundations.integral_even_pow_normal 2
  norm_num [Nat.doubleFactorial] at h
  simpa [AbcFoundations.normalM4] using h

theorem add_sqrt_normalM4_mul_pi_le_for_party : (3 + 4 * √normalM4) * Real.pi ≤ 2000 := by
  rw [normalM4_eq]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four Real.pi_pos.le (by norm_num)
  linarith

theorem heightLaws_2000 {A : Arith} (d : Degree A) : d.HeightLaws 2000 :=
  heightLaws_ge d add_sqrt_normalM4_mul_pi_le_for_party (by norm_num)

end AbcNumberFields.E.Numerals
