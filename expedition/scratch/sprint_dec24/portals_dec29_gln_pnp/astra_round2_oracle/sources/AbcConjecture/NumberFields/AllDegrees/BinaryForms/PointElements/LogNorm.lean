import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement
import AbcConjecture.NumberFields.FieldSide.HouseCalculus

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree

namespace LogNormLaws

variable {F : Type} [Field F] [NumberField F]

theorem lp_norm_eq (x : 𝓞 F) (hx : x ≠ 0) :
    AbcNumberFields.lp (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := AbcNumberFields.F.HouseCalculusAux.one_le_absNorm x hx
  unfold AbcNumberFields.lp
  rw [max_eq_right h1]

theorem log_norm_eq (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [lp_norm_eq x hx, mul_div_cancel₀ _ hd.ne']

theorem logNorm_eq (x : 𝓞 F) (hx : x ≠ 0) :
    logNorm x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold logNorm
  rw [lp_norm_eq x hx]

end LogNormLaws

open LogNormLaws in
theorem logNormLaws : LogNormLaws := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (AbcNumberFields.F.houseCalculus F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, log_norm_eq x hx⟩
  · rw [logNorm_eq x hx]
    exact div_nonneg hlo hd.le
  · rw [logNorm_eq x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [logNorm_eq x hx, logNorm_eq y hy, logNorm_eq (x * y) (mul_ne_zero hx hy), ← add_div, map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [logNorm_eq x hx, logNorm_eq (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow, Real.log_pow,
      mul_div_assoc]

end AbcNumberFields.DegreeFree.Form.Data
