import UniversalDet.ClubDecisions

/-! W and the original exterior need only have the same ground plays
and agree on winning sides. No transfer of their actual clubs or
individual strategies between the two is asserted. -/
namespace UniversalDet.ClubGame
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor Companion
variable {D W K X A : Z}

def Sides (D K W : Z) := ∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff D X A →
    ∃ b, Wins K X A b ∧ Wins W X A b

def Agree (D K W : Z) := ∀ X ∈ D, ∀ A ∈ D, OnClub K X A ↔ OnClub W X A

theorem iff_first (m : ModelsZFC W) (cnt : (W : Set Z).Countable) (high : Abundant W)
    (sub : D ⊆ W) (old : OldPlays D W) (hx : X ∈ D)
    {b : Seat} (h : Wins W X (payoff D X A) b) :
    OnClub W X A ↔ b = .first := by
  obtain ⟨C,c,e⟩ := wins_club m.1 high.towers (sub hx) h
  constructor
  · rintro ⟨E,v,k⟩
    obtain ⟨a,ha,l⟩ := common m cnt high (sub hx) c v
    obtain ⟨p,hp,u,t⟩ := fill m.1 (c.domain ha) (e _ ha)
    have yes := (won old hx (countable_parts (c.domain ha)).2 hp u).mpr (k l)
    cases b
    · rfl
    exact (t yes).elim
  rintro rfl
  refine ⟨C,c,?_⟩
  intro a ha
  obtain ⟨p,hp,u,t⟩ := fill m.1 (c.domain ha) (e _ ha)
  exact (won old hx (countable_parts (c.domain ha)).2 hp u).mp t

theorem empty_iff (m : ModelsZF W) (hx : X ∈ W) (ne : ¬ X.Nonempty) :
    OnClub W X A ↔ X ∈ A := by
  have h : X ∈ CountableIn W X := mem_sep.mpr
    ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ k => k),hx⟩,
      .inl (fun ⟨_,k,_⟩ => ne ⟨_,k⟩)⟩
  constructor
  · rintro ⟨C,c,l⟩
    obtain ⟨a,k,u⟩ := c.cofinal _ h
    have e : X = a := ZFSet.ext fun _ => ⟨fun z => u z,fun z => (countable_parts (c.domain k)).2 z⟩
    rw [e]
    exact l k
  exact fun k => ⟨_,singleton_club m h,fun _ u => mem_singleton.mp u ▸ k⟩

theorem agreement (d : ModelsZF D) (k : ModelsZFC K) (a : (K : Set Z).Countable)
    (h : Abundant K) (le : D ⊆ K) (o : OldPlays D K)
    (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (high : Abundant W) (sub : D ⊆ W) (old : OldPlays D W)
    (sides : Sides D K W) : Agree D K W := by
  intro X hx A ha
  by_cases ne : X.Nonempty
  · obtain ⟨i,u,v⟩ := sides _ hx ne _ (game d hx ha)
    exact (iff_first k a h le o hx u).trans (iff_first m cnt high sub old hx v).symm
  exact (empty_iff k.1 (le hx) ne).trans (empty_iff m.1 (sub hx) ne).symm

end
end UniversalDet.ClubGame
