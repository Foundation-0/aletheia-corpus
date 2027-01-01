import UniversalDet.ClubEnumerate
import UniversalDet.SuccessorInverse

/-! The club filter of W decides each individual D-set of countable
subsets of an arbitrary ground set, including the empty support. -/
namespace UniversalDet.ClubGame
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor Companion
variable {W D X A a b p : Z}

def payoff (D X A : Z) := (sequences D X).sep (fun p => ∃ a ∈ A, Onto omegaZ a p)

theorem game (d : ModelsZF D) (hx : X ∈ D) (ha : A ∈ D) :
    IsPayoff D X (payoff D X A) := by
  have test : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ t ∈ v (some 0), Onto (v (some 1)) t (v none)) := by unfold Onto; firstOrder
  exact ⟨test.sep d (sequences_in d hx) ![A,omegaZ]
     (by intro i; fin_cases i; exact ha; exact d.omega_mem),
    fun _ h => isFunc_iff_play.mp (mem_sep.mp (sep_subset h)).2⟩

theorem ran_unique (u : Onto omegaZ a p) (v : Onto omegaZ b p) : a = b := by
  ext x
  constructor
  · intro k
    obtain ⟨n,_,e⟩ := u.2 _ k
    exact (pair_mem_prod.mp (v.1.1 e)).2
  intro k
  obtain ⟨n,_,e⟩ := v.2 _ k
  exact (pair_mem_prod.mp (u.1.1 e)).2

theorem won (old : OldPlays D W) (hx : X ∈ D) (sub : a ⊆ X) (hp : p ∈ W)
    (u : Onto omegaZ a p) : p ∈ payoff D X A ↔ a ∈ A := by
  constructor
  · intro h
    obtain ⟨b,hb,v⟩ := (mem_sep.mp h).2
    exact (ran_unique v u) ▸ hb
  intro h
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp (widen sub u.1)
  exact mem_sep.mpr ⟨all_sequences x (old _ hx x hp),_,h,u⟩

def Decisions (D W : Z) :=
  ∀ X ∈ D, ∀ A ∈ D, ∃ yes : Bool, ClubMany W X (fun a => sign yes a A)

theorem decide (d : ModelsZF D) (m : ModelsZF W) (sub : D ⊆ W)
    (old : OldPlays D W) (high : Towers W) (games : AllGroundGames D W) :
    Decisions D W := by
  intro X hx A ha
  by_cases ne : X.Nonempty
  · have win := games _ hx ne _ (game d hx ha)
    rcases either win .first with s|s
    · obtain ⟨C,c,h⟩ := wins_club m high (sub hx) s
      refine ⟨true,_,c,?_⟩
      intro a k
      obtain ⟨p,hp,u,t⟩ := fill m (c.domain k) (h _ k)
      exact (won old hx (countable_parts (c.domain k)).2 hp u).mp t
    obtain ⟨C,c,h⟩ := wins_club m high (sub hx) s
    refine ⟨false,_,c,?_⟩
    intro a k
    obtain ⟨p,hp,u,t⟩ := fill m (c.domain k) (h _ k)
    exact fun e => t ((won old hx (countable_parts (c.domain k)).2 hp u).mpr e)
  have h : X ∈ CountableIn W X := mem_sep.mpr
    ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ k => k),sub hx⟩,
      .inl (fun ⟨_,k,_⟩ => ne ⟨_,k⟩)⟩
  by_cases e : X ∈ A
  · exact ⟨true,_,singleton_club m h,fun _ k => mem_singleton.mp k ▸ e⟩
  exact ⟨false,_,singleton_club m h,fun _ k => mem_singleton.mp k ▸ e⟩

end
end UniversalDet.ClubGame
