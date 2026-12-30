import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Statement

open scoped ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistA
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace SupDefSummable

theorem tauAtE_fromCols (A : Host) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.tauAtE ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.oplus S') =
      (A.B.pl ℓ).T.rel (A.B.bar ℓ (S ⊔ S')) (A.B.bar ℓ S ⊔ A.B.bar ℓ S') := by
  have cast : intCastMatrix₂ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [ArithOver.tauAtE, cast, A.B.bar_oplus, PP.Sub.map_fromCols, PP.Sub.map_fromCols, PP.Sub.map_one,
    PP.Sub.map_one, PP.Sub.map_one, PP.Sub.map_one]

theorem log_mul_supDef (A : Host) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.supDef ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.tauAtE ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.oplus S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), tauAtE_fromCols]
  rfl

end SupDefSummable

theorem supDefSummable : SupDefSummable := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.oplus S')
    (PP.Word.oplus h h')
  simpa only [SupDefSummable.log_mul_supDef] using ENNReal.summable_toReal fin

end AbcNumberFields.DegreeFree.Laws.TwistA
