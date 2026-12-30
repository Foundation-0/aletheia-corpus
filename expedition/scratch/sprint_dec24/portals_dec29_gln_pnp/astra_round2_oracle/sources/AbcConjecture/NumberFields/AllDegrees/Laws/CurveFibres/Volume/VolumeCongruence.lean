import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

theorem volCongr : TauAtCongr → VolCongr := by
  intro congr A ι κ _ _ t t' S h
  have htau : A.B.tau t S = A.B.tau t' S := by
    unfold ArithOver.tau
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold volume
  rw [IntegerMatrixVolume.ker_congr h, IntegerMatrixVolume.map_congr h, htau]

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
