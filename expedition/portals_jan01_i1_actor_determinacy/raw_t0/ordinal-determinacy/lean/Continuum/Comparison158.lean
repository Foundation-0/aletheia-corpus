import Continuum.Reduction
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

def Rich (V : Z) :=
  ModelsZFC V ∧ (V : Set Z).Countable ∧ UnboundedExtendibles V

def UniformGrounds := ∀ V, Rich V → Uniform V
def LeastGround := ∀ V, Rich V → ∃ M, Minimum M V
def NestedGrounds := ∀ V, Rich V → Downward V

theorem combine (index : UniformGrounds) (least : LeastGround) (nested : NestedGrounds) :
    GeologicalPrinciple :=
  fun V m n l => ⟨index V ⟨m,n,l⟩,least V ⟨m,n,l⟩,nested V ⟨m,n,l⟩⟩

/-- Conditional only on the three named geology results. No hypothesis of
determinacy, an OD definition of the ground or a winner for an old game. -/
theorem comparison158 (index : UniformGrounds) (least : LeastGround) (nested : NestedGrounds)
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
      (UniversalOD C ↔ UniversalOD B) := by
  obtain ⟨C,u⟩ := Geology.compare (combine index least nested) m n l
  have s := u.shared
  exact ⟨C,u.stages,⟨s.model,s.count,u.unbounded⟩,u.ch,s.ground,u.recovered,s.ordinals,
    s.ordinal_lists m.1,u.reals_same,u.hod,stages_identity u.stages,fun _ h _ => u.payoffs h,
    fun _ h _ => u.sequences h,fun _ h _ => u.outcomes h,u.determined⟩
end
end CanonicalContinuum.Canonical
