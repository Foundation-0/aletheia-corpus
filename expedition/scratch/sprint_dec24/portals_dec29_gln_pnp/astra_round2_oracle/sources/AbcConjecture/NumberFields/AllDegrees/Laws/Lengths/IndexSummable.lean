import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcNumberFields.DegreeFree.Laws

namespace SupDefSummable

theorem tauAtE_add (A : Host) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.tauAtE ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.oplus U') =
      (A.pl ℓ).T.rel (A.B.bar ℓ (U ⊔ U')) (A.B.bar ℓ U ⊔ A.B.bar ℓ U') := by
  have cast : intCastMatrix₂ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [ArithOver.tauAtE, cast, A.B.bar_oplus, PP.Sub.map_fromCols, PP.Sub.map_one]

theorem extendedTorsion_add_ne_top (A : Host) {U U' : A.M.Sub Unit} (hU : A.Word U) (hU' : A.Word U') :
    A.B.extendedTorsion (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.oplus U') ≠ ∞ :=
  A.dg.summable _ _ (PP.Word.oplus hU hU')

theorem term_ne_top {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem summable_toReal {f : Nat.Primes → ℝ≥0∞} (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end SupDefSummable

open SupDefSummable in
theorem supDefSummable : SupDefSummable := by
  intro A U U' hU hU'
  have h := extendedTorsion_add_ne_top A hU hU'
  simp only [ArithOver.extendedTorsion, tauAtE_add] at h
  exact ⟨term_ne_top h, summable_toReal h⟩

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
