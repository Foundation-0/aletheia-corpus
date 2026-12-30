import AbcConjecture.NumberFields.Effective.Exact.StatementCurveLemma
import AbcConjecture.Foundations.Places.Volume
import AbcConjecture.Foundations.Places.FiltrationHeights.Local
import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone

theorem iotaOff_nonneg {A : Arith} (d : Degree A) (q : Nat.Primes) {S T : A.M.Sub Unit} (hS : A.Word S)
    (hT : A.Word T) : 0 ≤ iotaOff A q S T := by
  have h : Real.log q * A.supDef q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ S T := by
    have h' := (WindowLength.summable_supDef d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold iotaOff Steps.iotaAt
  linarith

theorem phi_add_iotaOff_le : T4 := by
  intro A d q n S T hS hT
  refine ⟨iotaOff_nonneg d q hS hT, ?_⟩
  have hdeg := d.sup_le hS hT
  have hb := Arith.bAt_sup q d hS hT n
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb hlog
  simp only [Fintype.card_unit, Nat.cast_one] at hdeg
  unfold Phi iotaOff Steps.iotaAt
  linarith [hb', hdeg]

end AbcNumberFields.E.Exact
