import AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcNumberFields.DegreeFree.Laws

theorem supDefSumLe (h : SupDefSummable) : SupDefSumLe := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.supDef ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.supDef ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold ArithOver.iotaOff ArithOver.iota
  linarith

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
