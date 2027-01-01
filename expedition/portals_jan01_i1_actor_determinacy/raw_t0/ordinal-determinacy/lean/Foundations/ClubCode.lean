import UniversalDet.SuccessorPromise
import UniversalDet.SuccessorInverse

/-! First-order definitions of the countable-subset space and its
club filter, including the empty support. -/
namespace UniversalDet.Foundations.ClubCode
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M X V C A : Z} {ι : Type}

def Space (M w X V : Z) :=
  ∀ a ∈ M, a ∈ V ↔ (∀ x ∈ a, x ∈ X) ∧ CountTest M w a

def Club (M w X C : Z) := ∃ V ∈ M, Space M w X V ∧ Promise M w V C C

def Contains (M w X A : Z) := ∃ C ∈ M, Club M w X C ∧ ∀ a ∈ C, a ∈ A

theorem space_code (w x v : ι) : Expressible (fun M r => Space M (r w) (r x) (r v)) := by
  unfold Space CountTest
  firstOrder

theorem club_code (w x c : ι) : Expressible (fun M r => Club M (r w) (r x) (r c)) := by
  unfold Club
  apply Expressible.bound
  apply Expressible.conj (space_code _ _ _)
  unfold Promise Succ
  firstOrder

theorem contains_code (w x a : ι) :
    Expressible (fun M r => Contains M (r w) (r x) (r a)) := by
  unfold Contains
  apply Expressible.bound
  apply Expressible.conj (club_code _ _ _)
  firstOrder

theorem space (M X : Z) : Space M omegaZ X (CountableIn M X) := by
  intro a ha
  exact ⟨fun h => ⟨fun _ k => (countable_parts h).2 k,countTest h⟩,
    fun h => mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun {_} => h.1 _),ha⟩,h.2⟩⟩

theorem unique (m : ModelsZF M) (hv : V ∈ M) (h : Space M omegaZ X V) :
    V = CountableIn M X := by
  ext a
  constructor
  · intro k
    have l := m.trans _ hv k
    exact (space M X _ l).mpr ((h _ l).mp k)
  intro k
  have l := (countable_parts k).1
  exact (h _ l).mpr ((space M X _ l).mp k)

theorem club (m : ModelsZF M) (hx : X ∈ M) (hc : C ∈ M) :
    Club M omegaZ X C ↔ ClosedUnbounded M X C := by
  constructor
  · rintro ⟨V,hv,t,p⟩
    obtain rfl := unique m hv t
    refine ⟨hc,fun {_} => p.1 _,?_,?_⟩
    · intro a ha
      obtain ⟨b,hb,h⟩ := p.2.1 a ha
      exact ⟨_,hb,fun {_} => h _⟩
    intro w hw c k
    let f : Play (Letter C) := fun n => ⟨w n,c n⟩
    exact p.close m hc hc f hw k
  intro h
  exact ⟨_,countable_in m hx,space M X,Promise.of_club h (fun _ k => k)⟩

theorem contains (m : ModelsZF M) (hx : X ∈ M) :
    Contains M omegaZ X A ↔ OnClub M X A := by
  constructor
  · rintro ⟨C,hc,k,sub⟩
    exact ⟨_,(club m hx hc).mp k,fun {_} => sub _⟩
  rintro ⟨C,c,sub⟩
  exact ⟨_,c.member,(club m hx c.member).mpr c,fun _ h => sub h⟩

end
end UniversalDet.Foundations.ClubCode
