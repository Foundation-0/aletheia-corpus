import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

theorem barInf : BarInf := by
  intro A ℓ U U'
  have h := A.B.bar_comap ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : intCastMatrix₂ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [PP.Sub.comap_one] using h

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
