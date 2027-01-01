import Continuum.Comparison158
import Continuum.IntermediateTheorem
namespace CanonicalContinuum.Canonical
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Foundations UniversalDet.Foundations.Sealing UniversalDet.Foundations.Persist
open UniversalDet.Foundations.Berkeley UniversalDet.Successor
open CanonicalContinuum.Collapse CanonicalContinuum.Definition CanonicalContinuum.Geology
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q H D E S J : Z}
variable {α β κ ι δ η : UniversalDet.Ord}
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H


open UniversalDet.Companion

theorem nested : NestedGrounds := fun V _ => Intermediate.downward V

theorem two_inputs (index : UniformGrounds) (least : LeastGround)
    (m : ModelsZFC B) (n : (B : Set Z).Countable) (l : UnboundedExtendibles B) :
    ∃ C, Stages B C ∧ Rich C ∧ CH C ∧ B ⊆ C ∧ Class C ZFSet.IsOrdinal B ∧
      (∀ ν : UniversalDet.Ord, ν.toZFSet ∈ C ↔ ν.toZFSet ∈ B) ∧
      (∀ s : ℕ → UniversalDet.Ord, seqZ (fun i => (s i).toZFSet) ∈ C ↔
        seqZ (fun i => (s i).toZFSet) ∈ B) ∧ reals C = reals B ∧
      HOD C = HOD B ∧ Identity B C ∧
      (∀ X ∈ B, ∀ Y, (IsPayoff C X Y ∧ OD C Y) ↔ (IsPayoff B X Y ∧ OD B Y)) ∧
      (∀ X ∈ B, ∀ Y, ∀ s : ℕ → Z, seqZ s ∈ C → (∀ i, (s i).IsOrdinal) →
        seqZ s ∈ B ∧ ((IsPayoff C X Y ∧ Def C (With (seqZ s)) Y) ↔
          (IsPayoff B X Y ∧ Def B (With (seqZ s)) Y))) ∧
      (∀ X ∈ B, ∀ Y, IsPayoff B X Y → IsPayoff C X Y ∧
        (∀ i, Wins C X Y i ↔ Wins B X Y i) ∧ (WinnerIn C X Y ↔ WinnerIn B X Y) ∧
        (¬ WinnerIn C X Y ↔ ¬ WinnerIn B X Y) ∧ ¬ (Wins C X Y .first ∧ Wins C X Y .second)) ∧
      (UniversalOD C ↔ UniversalOD B) :=
  comparison158 index least nested m n l

theorem reduction_two (index : UniformGrounds) (least : LeastGround) (extra : Z → Prop) :
    (∃ B, Long extra B) ↔ ∃ B C, Long extra B ∧ MatchPair B C :=
  reduction (combine index least nested) extra
end
end CanonicalContinuum.Canonical
