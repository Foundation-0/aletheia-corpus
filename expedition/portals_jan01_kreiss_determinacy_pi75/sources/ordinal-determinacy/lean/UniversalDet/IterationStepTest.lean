import UniversalDet.StageData
import UniversalDet.StageCuts

/-! Two first-order tests for a single recursive step, given its order.
All parameters are sets. In particular the limit parameter is the union
of the old row bounds, not a supremum computed in an outer structure. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing Order
variable {M H I P R t K Y X : Z} {α : Type} {S : Series} {i j σ κ : Ord}

def Vacant (I : Z) := ¬ ∃ x ∈ I, x = x
def Last (I j : Z) := ∀ x ∈ I, x = j ∨ x ∈ j
def SupTest (M H I X : Z) :=
  ∀ x ∈ M, x ∈ X ↔ ∃ j ∈ I, Over M H j fun _ _ K _ _ => x ∈ K

def StepOrdinal (M H I P R t K : Z) :=
  (Vacant I ∧ ∃ ω ∈ M, Seed.Omega ω ∧ Rows.NextTest M ω K) ∨
  (∃ j ∈ I, Last I j ∧ Over M H j fun _ _ _ D _ => K = D) ∨
  (Limit.NoLast I ∧ ∃ X ∈ M, SupTest M H I X ∧ Rows.Decision M P R t X K)

def StepValue (M H I P R t Y : Z) :=
  ∃ K ∈ M, ∃ D ∈ M, ∃ U ∈ M, StepOrdinal M H I P R t K ∧
    Seed.Chosen M P R t K D ∧ Row.Reservoir M P R t D U ∧ Y = record P R K D U

theorem supTest_code (h i x : α) :
    Expressible (fun W v => SupTest W (v h) (v i) (v x)) := by
  unfold SupTest
  apply Expressible.univ
  apply Expressible.iff
  · apply Expressible.member
  apply Expressible.bounded
  openStage
  apply Expressible.member

theorem stepOrdinal_code (h i p r t k : α) :
    Expressible (fun W v => StepOrdinal W (v h) (v i) (v p) (v r) (v t) (v k)) := by
  unfold StepOrdinal
  apply Expressible.disj
  · apply Expressible.conj
    · unfold Vacant; firstOrder
    apply Expressible.bound
    apply Expressible.conj
    · apply Seed.omega_code
    apply Rows.next_code
  apply Expressible.disj
  · apply Expressible.bounded
    apply Expressible.conj
    · unfold Last; firstOrder
    openStage
    apply Expressible.eq
  apply Expressible.conj
  · unfold Limit.NoLast; firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply supTest_code
  apply Rows.decision_code

theorem stepValue_code (h i p r t y : α) :
    Expressible (fun W v => StepValue W (v h) (v i) (v p) (v r) (v t) (v y)) := by
  unfold StepValue
  iterate 3 apply Expressible.bound
  apply Expressible.conj
  · apply stepOrdinal_code
  apply Expressible.conj
  · apply Seed.chosen_code
  apply Expressible.conj
  · apply Row.reservoir_code
  apply record_code

end
end UniversalDet.Stages
