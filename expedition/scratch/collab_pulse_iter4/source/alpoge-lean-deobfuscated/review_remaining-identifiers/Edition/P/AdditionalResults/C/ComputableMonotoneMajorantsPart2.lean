/- Reading edition
Constructs a computable monotone majorant strictly above the identity by recursively
accumulating values of an arbitrary computable natural number function.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.T.ThetaGrowthAndLatticeConditions

namespace Model4.H

open NumberField AbelianVarietyArithmetic Hypotheses Matrix Complex
open Transcendence.K (V LayeredIndex CellAssignment thetaChar translateWitt point2 localShiftPoint sym remaining_condition scaledTranslatedThetaChar ex IsHolomorphicAtIdentity)

theorem exists_computable_monotone_majorant {Φ : ℕ → ℕ} (h : Computable Φ) : ∃ Ψ, IsComputableIncreasingBound Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end Model4.H
