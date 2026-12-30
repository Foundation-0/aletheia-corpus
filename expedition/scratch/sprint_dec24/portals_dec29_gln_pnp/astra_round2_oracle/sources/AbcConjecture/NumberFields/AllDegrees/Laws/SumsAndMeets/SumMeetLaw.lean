import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.SumMeetStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace SupInfLaw

private theorem log_mul_supDef_nonneg (A : Host) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.supDef ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem iota_nonneg (A : Host) (U U' : A.M.Sub Unit) : 0 ≤ A.B.iota U U' :=
  tsum_nonneg fun ℓ => log_mul_supDef_nonneg A ℓ U U'

end SupInfLaw

open SupInfLaw in
theorem supInfLaw_of (parts : Box.SupInfParts) : SupInfLaw := by
  obtain ⟨hdeg, hsum, hred⟩ := parts
  intro A U U' hU hU'
  have hsup := hdeg A U U' hU hU'
  have hs := A.deg_nonpos (A.word_sup hU hU')
  have hi := A.deg_nonpos (A.word_inf hU hU')
  have hio := iota_nonneg A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, hred A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.supDef ℓ U U' ≤ A.B.iota U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => log_mul_supDef_nonneg A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.supDef ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.supDef ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end AbcNumberFields.DegreeFree.Laws
