import Continuum.DirectPair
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

/-- The comparison from a countable transitive input. The construction
chooses both generics and a common bound for the two ground definitions. -/
theorem same_canonical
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
  obtain ⟨C,u⟩ := direct m n l
  have s := u.shared
  exact ⟨C,u.stages,⟨s.model,s.count,u.unbounded⟩,u.ch,s.ground,u.recovered,s.ordinals,
    s.ordinal_lists m.1,u.reals_same,u.hod,stages_identity u.stages,fun _ h _ => u.payoffs h,
    fun _ h _ => u.sequences h,fun _ h _ => u.outcomes h,u.determined⟩

/-- Nonexistence of a suitable long side is left possible. -/
theorem different_continua {extra : Z → Prop} (l : Long extra B) :
    ∃ C, MatchPair B C := by
  obtain ⟨m,n,u,c,_,d⟩ := l
  obtain ⟨C,v⟩ := direct m n u
  refine ⟨C,v,stages_identity v.stages,v.determined.mpr d,⟨two_not_ch m.1 c,v.ch⟩,
    fun _ x _ a => ⟨(v.outcomes x a).2.1,(v.outcomes x a).2.2.2.1⟩,
    fun _ x _ _ => v.payoffs x,?_⟩
  intro ν x p A a o
  obtain ⟨y,z⟩ := (v.payoffs x).mp ⟨a,o⟩
  rcases d ν x p A y z with j|j
  · exact ⟨.first,((v.outcomes x y).2.1 .first).mpr j,j⟩
  exact ⟨.second,((v.outcomes x y).2.1 .second).mpr j,j⟩

theorem one_model (extra : Z → Prop) :
    (∃ B, Long extra B) ↔ ∃ B C, Long extra B ∧ MatchPair B C := by
  refine ⟨?_,fun ⟨B,_,h,_⟩ => ⟨B,h⟩⟩
  rintro ⟨B,l⟩
  obtain ⟨C,w⟩ := different_continua l
  exact ⟨B,C,l,w⟩

end
end CanonicalContinuum.Canonical
