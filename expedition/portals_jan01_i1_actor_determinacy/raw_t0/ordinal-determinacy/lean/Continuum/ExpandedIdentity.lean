import Continuum.CanonicalAgreement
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

open UniversalDet.Companion UniversalDet.Search.Code.Small

structure Identity (B C : Z) : Prop where
  expanded : Berkeley.N B = Berkeley.N C
  samples : ∀ X ∈ B, CountableIn C X = CountableIn B X
  clubs : ∀ X ∈ B, ∀ Y ∈ B, Y ⊆ CountableIn B X → (OnClub C X Y ↔ OnClub B X Y)
  sets : ∀ η : UniversalDet.Ord, η.toZFSet ∈ B →
    Berkeley.sets B η.toZFSet = Berkeley.sets C η.toZFSet
  trace : ∀ η : UniversalDet.Ord, η.toZFSet ∈ B →
    Berkeley.filter C η.toZFSet ∩ B = Berkeley.filter B η.toZFSet
  levels : ∀ η : UniversalDet.Ord, η.toZFSet ∈ B → ∀ α : UniversalDet.Ord, α.toZFSet ∈ B →
    Berkeley.level C η.toZFSet α = Berkeley.level B η.toZFSet α

theorem identity_of_agreement (a : Agreement B C) : Identity B C :=
  ⟨a.expanded,fun _ i => same_countable a.small a.sub a.old i,
    fun _ i _ j s => ⟨a.correct _ i _ j s,club_up a.small a.sub a.old i⟩,a.letters,
    fun _ h => a.trace h,fun _ h _ k => a.levels h k⟩

theorem full_identity (u : Pairing B ι δ G β κ H) : Identity B C₁ :=
  identity_of_agreement (double u)

theorem stages_identity (p : Stages B C) : Identity B C := by
  obtain ⟨_,_,_,_,_,_,u,_,rfl,_⟩ := p
  exact full_identity u

/-- This part has no geological or determinacy assumption. -/
theorem unconditional (m : ModelsZFC B) (n : (B : Set Z).Countable)
    (l : UnboundedExtendibles B) (b : β.toZFSet ∈ B) :
    ∃ ι δ G κ H, Pairing B ι δ G β κ H ∧
      let C := extension (extension B G) H
      ModelsZFC C ∧ CH C ∧ UnboundedExtendibles C ∧ Identity B C ∧
      Transfer B C ∧ reals C = reals B ∧
      (∀ ν : UniversalDet.Ord, ν.toZFSet ∈ C ↔ ν.toZFSet ∈ B) ∧
      (∀ s : ℕ → UniversalDet.Ord, seqZ (fun i => (s i).toZFSet) ∈ C ↔
        seqZ (fun i => (s i).toZFSet) ∈ B) ∧
      (∀ X ∈ B, ∀ A, IsPayoff B X A → IsPayoff C X A ∧
        (∀ i, Wins C X A i ↔ Wins B X A i) ∧ (WinnerIn C X A ↔ WinnerIn B X A) ∧
        (¬ WinnerIn C X A ↔ ¬ WinnerIn B X A) ∧ ¬ (Wins C X A .first ∧ Wins C X A .second)) ∧
      (UniversalOD B → UniversalOD C) := by
  obtain ⟨ι,δ,G,_,_,_,q⟩ := production m n l
  obtain ⟨κ,H,u⟩ := q _ b
  have t := u.transfer
  have s := t.shared
  exact ⟨ι,δ,G,κ,H,u,s.model,u.end_ch,u.final_large,full_identity u,t,
    reals_eq m.1 s.model.1 s.ground s.plays,s.ordinals,s.ordinal_lists m.1,
    fun _ i _ h => s.games m.1 i h,t.determined⟩

theorem paper {Ω : Cardinal.{0}} (w : Integration.Joint Ω D K B) (u : Pairing B ι δ G β κ H)
    (a : η.toZFSet ∈ C₁) (p : 0 < η) (r : IsPayoff C₁ η.toZFSet X)
    (s : ℕ → Z) (h : seqZ s ∈ C₁) (o : ∀ i, (s i).IsOrdinal)
    (d : Def C₁ (With (seqZ s)) X) :
    Berkeley.N B = Berkeley.N C₁ ∧ seqZ s ∈ D ∧ X ∈ D ∧
    WinnerIn B η.toZFSet X ∧ WinnerIn C₁ η.toZFSet X ∧
    (∀ i, Wins C₁ η.toZFSet X i ↔ Wins B η.toZFSet X i) :=
  ⟨(full_identity u).expanded,u.transfer.paper w a p r s h o d⟩
end
end CanonicalContinuum.Canonical
