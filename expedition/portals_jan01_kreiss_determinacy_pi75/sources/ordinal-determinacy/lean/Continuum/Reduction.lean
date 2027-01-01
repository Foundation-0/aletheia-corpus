import Continuum.ExpandedIdentity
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

open UniversalDet.Companion UniversalDet.Limit.Packing
def ContinuumTwo (B : Z) :=
  ∃ ι δ, Next B Ordinal.omega0 ι ∧ Next B ι δ ∧
    ∃ F ∈ B, Approx.Surjects δ.toZFSet (reals B) F ∧ One δ.toZFSet F

theorem two_not_ch (m : ModelsZF B) (c : ContinuumTwo B) : ¬ CH B := by
  obtain ⟨ι,δ,l,n,f,h,g,u⟩ := c
  rintro ⟨τ,o,t,w,v,_⟩
  have e : τ = ι := by
    rcases lt_trichotomy τ ι with i|i|i
    · exact (o.large (l.small _ i)).elim
    · exact i
    exact (l.large (o.small _ i)).elim
  subst τ
  have r := reverse_list m n.mem (reals_mem m) h g.1 u
  have s : Lists B ι.toZFSet (reals B) := ⟨t,w,isFunc_unique v.1,v.2⟩
  exact n.large (s.chain r m l.mem (reals_mem m) n.mem)

/-- Extra predicates concern B only. -/
def Long (extra : Z → Prop) (B : Z) :=
  ModelsZFC B ∧ (B : Set Z).Countable ∧ UnboundedExtendibles B ∧
    ContinuumTwo B ∧ extra B ∧ UniversalOD B

structure MatchPair (B C : Z) : Prop where
  comparison : Compared B C
  canonical : Identity B C
  determined : UniversalOD C
  different : ¬ CH B ∧ CH C
  old : ∀ X ∈ B, ∀ A, IsPayoff B X A →
    (∀ i, Wins C X A i ↔ Wins B X A i) ∧ (¬ WinnerIn C X A ↔ ¬ WinnerIn B X A)
  games : ∀ ν : UniversalDet.Ord, ν.toZFSet ∈ B → 0 < ν → ∀ A,
    (IsPayoff C ν.toZFSet A ∧ OD C A) ↔ (IsPayoff B ν.toZFSet A ∧ OD B A)
  wins : ∀ ν : UniversalDet.Ord, ν.toZFSet ∈ B → 0 < ν → ∀ A,
    IsPayoff C ν.toZFSet A → OD C A → ∃ i, Wins C ν.toZFSet A i ∧ Wins B ν.toZFSet A i

theorem long_pair (geo : GeologicalPrinciple) {extra : Z → Prop} (l : Long extra B) :
    ∃ C, MatchPair B C := by
  obtain ⟨m,n,u,c,_,d⟩ := l
  obtain ⟨C,v⟩ := Geology.compare geo m n u
  refine ⟨C,v,stages_identity v.stages,v.determined.mpr d,⟨two_not_ch m.1 c,v.ch⟩,
    fun _ x _ a => ⟨(v.outcomes x a).2.1,(v.outcomes x a).2.2.2.1⟩,
    fun _ x _ _ => v.payoffs x,?_⟩
  intro ν x p A a o
  obtain ⟨y,z⟩ := (v.payoffs x).mp ⟨a,o⟩
  rcases d ν x p A y z with j|j
  · exact ⟨.first,((v.outcomes x y).2.1 .first).mpr j,j⟩
  exact ⟨.second,((v.outcomes x y).2.1 .second).mpr j,j⟩

theorem reduction (geo : GeologicalPrinciple) (extra : Z → Prop) :
    (∃ B, Long extra B) ↔ ∃ B C, Long extra B ∧ MatchPair B C := by
  refine ⟨?_,fun ⟨B,_,h,_⟩ => ⟨B,h⟩⟩
  rintro ⟨B,l⟩
  obtain ⟨C,w⟩ := long_pair geo l
  exact ⟨B,C,l,w⟩
end
end CanonicalContinuum.Canonical
