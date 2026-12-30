import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer PP PP.Sub

theorem tauAtSplit (bar : BarBasics) : TauAtSplit := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : intCastMatrix₂ A.F s * intCastMatrix₂ A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - intCastMatrix₂ A.F t * intCastMatrix₂ A.F s = intCastMatrix₂ A.F (1 - t * s) := by
    ext i j
    simp [intCastMatrix₂, Matrix.mul_apply, Matrix.one_apply]
  have himg : S.map (intCastMatrix₂ A.F t) = (⊤ ⊓ S.comap (intCastMatrix₂ A.F s)) ⊓ Sub.comap (intCastMatrix₂ A.F (1 - t * s)) ⊥ := by
    rw [map_split hc, top_inf_eq, inf_comm, e]
  have hbar : A.B.bar ℓ (S.map (intCastMatrix₂ A.F t)) ≤ (A.B.bar ℓ S).map t := by
    rw [himg, (bar A ℓ (1 - t * s) _).2.2.1, A.B.bar_comap, map_split h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.pl ℓ).T.rel_of_le hbar

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
