import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace BarBasics

variable (A : Host) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem bar_top : A.B.bar ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  PlaceTorsion.eq_of_pure (A.B.bar_pure ℓ ⊤).1 PlaceTorsion.pure_o (A.B.bar_pure ℓ ⊤).1.2.1 (by
    rw [(A.B.bar_pure ℓ ⊤).2, PlaceTorsion.rk_o, FiniteLengthSystem.length_top_eq, A.mass, mul_one])

theorem bar_bot : A.B.bar ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (PlaceTorsion.eq_of_pure PlaceTorsion.pure_bot (A.B.bar_pure ℓ ⊥).1 bot_le
    (by rw [(A.B.bar_pure ℓ ⊥).2, PlaceTorsion.rk_bot, FiniteLengthSystem.length_bot₂])).symm

theorem bar_ker (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.bar ℓ (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ)) = A.B.bar ℓ S ⊓ PP.Sub.comap t ⊥ := by
  rw [A.B.bar_comap, bar_bot]

omit [Fintype ι] [Fintype κ] in
theorem toField_intMatrixCast_eq_field (t : Matrix κ ι ℤ) : toField (intCastMatrix₂ (𝓞 A.F) t) = intCastMatrix₂ A.F t := by
  ext k i
  simp [toField, intCastMatrix₂]

theorem map_bar_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.bar ℓ S).map t ≤ A.B.bar ℓ (S.map (intCastMatrix₂ A.F t)) :=
  calc (A.B.bar ℓ S).map t = A.B.op ℓ (intCastMatrix₂ (𝓞 A.F) t) (A.B.bar ℓ S) := (A.B.op_int ℓ t _).symm
    _ ≤ A.B.bar ℓ (S.map (toField (intCastMatrix₂ (𝓞 A.F) t))) := A.B.bar_op ℓ _ S
    _ = A.B.bar ℓ (S.map (intCastMatrix₂ A.F t)) := by rw [toField_intMatrixCast_eq_field]

end BarBasics

theorem barBasics : BarBasics := fun A ℓ _ _ _ _ t S =>
  ⟨BarBasics.bar_top A ℓ, BarBasics.bar_bot A ℓ, BarBasics.bar_ker A ℓ t S, BarBasics.map_bar_le A ℓ t S⟩

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
