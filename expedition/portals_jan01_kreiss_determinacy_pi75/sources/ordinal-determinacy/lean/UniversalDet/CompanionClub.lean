import UniversalDet.CompanionRestrict
import UniversalDet.LimitPacking

/-!
# The club and stationary tests for a fixed side

A restricted play is a graph on the smaller alphabet. Membership of
that same graph in A tests the restricted payoff. Both the club and each
winning strategy are sets in W. Determinacy of the restricted games is
not needed for the converse implications.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor Order
variable {W D X A : Z} {N : Z → Expanded} {L : Language}

def Abundant (W : Z) :=
  ∀ α : Ord, α.toZFSet ∈ W → ∃ δ > α, IsSuccLimit δ ∧ Nonempty (OrdinaryTower W δ)

theorem Abundant.towers (h : Abundant W) : Towers W := by
  intro a ha
  obtain ⟨δ,lt,_,k⟩ := h _ ha
  exact ⟨δ,lt,k⟩

theorem abundant (m : ModelsZF W) (large : UnboundedExtendibles W) (b : Berkeley W N L) :
    Abundant W := by
  intro a ha
  obtain ⟨δ,lt,e⟩ := large _ ha
  obtain ⟨t,_⟩ := b.towers _ e
  exact ⟨δ,lt,e.2.1.limit m e.1.le,⟨t⟩⟩

def ClubMany (W X : Z) (p : Z → Prop) :=
  ∃ C, ClosedUnbounded W X C ∧ ∀ a ∈ C, p a

def Often (W X : Z) (p : Z → Prop) :=
  ∀ C, ClosedUnbounded W X C → ∃ a ∈ C, p a

theorem common (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (high : Abundant W) (hx : X ∈ W)
    {C E : Z} (c : ClosedUnbounded W X C) (e : ClosedUnbounded W X E) :
    ∃ a ∈ C, a ∈ E := by
  obtain ⟨δ,lt,lim,⟨t⟩⟩ := high _ (m.1.rankOrdinal hx)
  obtain ⟨k⟩ := t.system.some_index cnt
  have code : Expressible (fun _ (v : Fin 2 → Z) => ∃ a ∈ v 0, a ∈ v 1) := by firstOrder
  have hv : InModel W ![C,E] := by intro i; fin_cases i; exact c.member; exact e.member
  exact (code.transfer (t.images k).elem m.1.trans (t.images k).trans _ hv).mpr
    ⟨_,seed_club m hx lim lt t k c,seed_club m hx lim lt t k e⟩

theorem frequently (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (high : Abundant W) (hx : X ∈ W) {p : Z → Prop}
    (h : ClubMany W X p) : Often W X p := by
  obtain ⟨C,c,e⟩ := h
  intro E k
  obtain ⟨a,ha,u⟩ := common m cnt high hx k c
  exact ⟨a,ha,e _ u⟩

def opposite : Seat → Seat
  | .first => .second
  | .second => .first

theorem no_both (m : ModelsZF W) (hx : X ∈ W)
    {i : Seat} (h : Wins W X A i) (k : Wins W X A (opposite i)) : False := by
  cases i
  · exact exclusive m hx h k
  · exact exclusive m hx k h

theorem either (h : WinnerIn W X A) (i : Seat) :
    Wins W X A i ∨ Wins W X A (opposite i) := by
  cases i
  · exact h
  · exact Or.symm h

def Local (W A : Z) (i : Seat) (a : Z) := a.Nonempty ∧ Wins W a A i

theorem wins_club (m : ModelsZF W) (high : Towers W) (hx : X ∈ W)
    {i : Seat} (h : Wins W X A i) : ClubMany W X (Local W A i) := by
  obtain ⟨s,hs,win⟩ := h
  obtain ⟨C,club,sub⟩ := strategy_club m high hx s hs
  exact ⟨C,club,fun _ k => local_wins m s hs win (sub k)⟩

theorem wins_often (m : ModelsZF W) (high : Towers W) (hx : X ∈ W)
    (h : WinnerIn W X A) {i : Seat} (p : Often W X (Local W A i)) :
    Wins W X A i := by
  rcases either h i with k|k
  · exact k
  obtain ⟨C,club,all⟩ := wins_club m high hx k
  obtain ⟨a,ha,_,w⟩ := p C club
  exact (no_both m (countable_parts (club.domain ha)).1 w (all a ha).2).elim

theorem subalphabet (m : ModelsZFC W) (cnt : (W : Set Z).Countable) (high : Abundant W)
    (hx : X ∈ W) (h : WinnerIn W X A) (i : Seat) :
    (Wins W X A i ↔ ClubMany W X (Local W A i)) ∧
      (Wins W X A i ↔ Often W X (Local W A i)) := by
  have f := wins_club (i := i) (A := A) m.1 high.towers hx
  have g := frequently (p := Local W A i) m cnt high hx
  have k := wins_often (i := i) m.1 high.towers hx h
  exact ⟨⟨f,fun x => k (g x)⟩,⟨fun x => g (f x),k⟩⟩

theorem external_clubs (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (large : UnboundedExtendibles W) (s : Source W D) (neeman : NeemanAtExtendibles)
    (hx : X ∈ D) (ne : X.Nonempty) (ha : IsPayoff D X A) (i : Seat) :
    (Wins W X A i ↔ ClubMany W X (Local W A i)) ∧
      (Wins W X A i ↔ Often W X (Local W A i)) := by
  have h := external_games m cnt large s neeman _ hx ne _ ha
  obtain ⟨⟨_,_,rfl,b⟩,_⟩ := s
  exact subalphabet m cnt (abundant m.1 large b) (b.canonical.describes.sub hx) h i

end
end UniversalDet.Companion
