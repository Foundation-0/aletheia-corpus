import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace TauAtCongr

theorem intMatrixCast_sub (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    intCastMatrix₂ R (t - t') = intCastMatrix₂ R t - intCastMatrix₂ R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem bar_le_comap_sub (bar : BarBasics) (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ PP.Sub.comap (intCastMatrix₂ A.F t - intCastMatrix₂ A.F t') (⊥ : A.M.Sub κ)) :
    A.B.bar ℓ S ≤ PP.Sub.comap (t - t') ⊥ := by
  rw [← intMatrixCast_sub] at h
  have hker := (bar A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at hker
  rw [hker]
  exact inf_le_right

end TauAtCongr

theorem tauAtCongr (bar : BarBasics) : TauAtCongr := by
  intro A ℓ ι κ _ _ t t' S h
  rw [ArithOver.tauAtE, ArithOver.tauAtE, IntegerMatrixVolume.map_congr h,
    IntegerMatrixVolume.map_congr (TauAtCongr.bar_le_comap_sub bar A ℓ h)]

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
