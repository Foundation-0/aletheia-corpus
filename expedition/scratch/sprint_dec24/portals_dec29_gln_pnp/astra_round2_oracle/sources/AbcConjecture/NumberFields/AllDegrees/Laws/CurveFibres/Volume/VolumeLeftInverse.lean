import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer Matrix

namespace VolImg

theorem mulVec_injective {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec := fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem left_inverse {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • intCastMatrix₂ F s) * intCastMatrix₂ F g = 1 := by
  have hmul : intCastMatrix₂ F s * intCastMatrix₂ F g = (c : F) • 1 := by
    calc intCastMatrix₂ F s * intCastMatrix₂ F g = intCastMatrix₂ F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [intCastMatrix₂, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end VolImg

theorem volImg (zero : DegBotTop) : VolImg := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have himg := A.dg.img g S hS (VolImg.mulVec_injective hc hs)
  have hlog := mul_le_mul_of_nonneg_left (IntegerMatrixVolume.log_supNorm_le hq) (FiniteLengthSystem.length_nonneg₃ S)
  rw [volume, PP.Sub.ker_eq_bot (VolImg.left_inverse hc hs), inf_bot_eq, (zero A).1]
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
