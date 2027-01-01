import SieveInventory
import TransportZF

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

def side : Seat → Sieve.Side | .first => .first | .second => .second
theorem side_cases (s : Sieve.Side) : ∃ t, side t = s := by
  cases s
  · exact ⟨.first,rfl⟩
  · exact ⟨.second,rfl⟩
theorem turn_iff (t : Seat) (n : ℕ) : Sieve.movesAt (side t) (natZ n) ↔ turn n = t := by
  simp only [Sieve.movesAt,num_iff,natZ_inj,turn]
  split <;> cases t <;> simp [side] <;> omega
theorem outcome_iff (t : Seat) : Sieve.awarded (side t) A x ↔ Weak.Outcome t x A := by
  cases t <;> simp [side,Sieve.awarded,Weak.Outcome]

theorem hist_iff (m : ModelsZF W) (hx : X ∈ W) (t : Seat) :
    Sieve.history (Sieve.inside W) X (side t) i ↔
      ∃ l : List (Letter X), posZ l = i ∧ turn l.length = t := by
  constructor
  · rintro ⟨a,_,⟨n,h,u⟩,f⟩
    rw [num_iff] at h
    subst a
    obtain ⟨l,hl,e⟩ := posZ_onto (maps_iff.mp f).2
    refine ⟨l,e,?_⟩
    rw [hl,←turn_iff]
    exact ⟨n,num_iff.mpr rfl,u⟩
  · rintro ⟨l,rfl,h⟩
    exact ⟨_,natZ_mem m _,(turn_iff _ _).mpr h,
      maps_iff.mpr ⟨posZ_internal m hx _,posZ_isFunc l⟩⟩

def onTurn (W X : Z) (t : Seat) := (Companion.Positions W X).sep fun p =>
  ∃ i ∈ Weak.Device.rounds t W, IsFunc i X p

theorem onTurn_mem (m : ModelsZF W) (hx : X ∈ W) (t : Seat) : onTurn W X t ∈ W := by
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), IsFunc i (v (some 1)) (v none)) := by firstOrder
  exact h.sep m (Companion.positions_in m hx) ![Weak.Device.rounds t W,X]
    (by intro i; fin_cases i; exact Weak.Device.rounds_mem m _; exact hx)

theorem onTurn_iff (m : ModelsZF W) (hx : X ∈ W) (t : Seat) :
    i ∈ onTurn W X t ↔ Sieve.history (Sieve.inside W) X (side t) i := by
  rw [hist_iff m hx,onTurn,mem_sep]
  constructor
  · rintro ⟨_,a,ha,f⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases (mem_sep.mp ha).1
    obtain ⟨l,hl,e⟩ := posZ_onto f
    exact ⟨l,e,hl.symm ▸ (Weak.Device.round_iff m _).mp ha⟩
  · rintro ⟨l,rfl,h⟩
    exact ⟨Companion.position m hx l,_,(Weak.Device.round_iff m _).mpr h,posZ_isFunc l⟩

theorem pos_turn_iff (m : ModelsZF W) (hx : X ∈ W) (t : Seat) (l : List (Letter X)) :
    posZ l ∈ onTurn W X t ↔ turn l.length = t := by
  simp only [onTurn_iff m hx,hist_iff m hx,posZ_injective.eq_iff,exists_eq_left]

theorem restrict_play (m : ModelsZF W) (hx : X ∈ W) (z : Play (Letter X)) (n : ℕ) :
    Sieve.restricts (Sieve.inside W) (playZ z) (natZ n) i ↔ i = posZ (prefixAt z n) := by
  have h : Sieve.restricts (Sieve.inside W) (playZ z) (natZ n) (posZ (prefixAt z n)) := by
    refine ⟨((maps_iff (M := Sieve.inside W)).mpr
      ⟨posZ_internal m hx _,Match.history z n⟩).1,?_⟩
    intro j hj y
    obtain ⟨k,hk,rfl⟩ := natZ_cases hj
    simp [at_iff,Match.history_mem,natZ_inj,hk,playZ,seqZ_apply,eq_comm]
  refine ⟨fun g => ?_,by rintro rfl; exact h⟩
  ext p
  constructor
  · intro hp
    obtain ⟨j,y,hj,e⟩ := g.1.2.1 p hp
    rw [pair_iff.mp e] at hp ⊢
    exact at_iff.mp ((h.2 j hj y).mpr ((g.2 j hj y).mp (at_iff.mpr hp)))
  · intro hp
    obtain ⟨j,y,hj,e⟩ := h.1.2.1 p hp
    rw [pair_iff.mp e] at hp ⊢
    exact at_iff.mp ((g.2 j hj y).mpr ((h.2 j hj y).mp (at_iff.mpr hp)))

theorem ordinary_of (m : ModelsZF W) (hx : X ∈ W) (t : Seat)
    (h : Companion.Wins W X A t) :
    Sieve.ordinary (Sieve.inside W) X A (side t) := by
  obtain ⟨s,hs,win⟩ := h
  let σ := strategyZ s ∩ prod (onTurn W X t) X
  have hσ : σ ∈ W := by
    let V := prod (onTurn W X t) X
    have g := (Expressible.member none (some (0 : Fin 1))).sep m hs ![V]
      (by intro i; fin_cases i; exact m.product (onTurn_mem m hx t) hx)
    have e : σ = (strategyZ s).sep (fun p => p ∈ V) :=
      ZFSet.ext fun _ => mem_inter.trans mem_sep.symm
    exact e.symm ▸ g
  refine ⟨σ,⟨hσ,?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨u,hu,y,_,rfl⟩ := mem_prod.mp (mem_inter.mp hp).2
    exact ⟨u,y,(onTurn_iff m hx t).mp hu,pair_iff.mpr rfl⟩
  · intro p hp
    obtain ⟨l,rfl,h⟩ := (hist_iff m hx t).mp hp
    refine ⟨(s l).val,at_iff.mpr (mem_inter.mpr ⟨(strategyZ_at _ _ _).mpr rfl,
      pair_mem_prod.mpr ⟨(pos_turn_iff m hx _ _).mpr h,(s l).property⟩⟩),?_⟩
    exact fun a ha => ((strategyZ_at _ _ _).mp (mem_inter.mp (at_iff.mp ha)).1).symm
  · exact fun _ _ ha => (pair_mem_prod.mp (mem_inter.mp (at_iff.mp ha)).2).2
  · intro z hz fl
    obtain ⟨hz,x,rfl⟩ := (play_iff m).mp hz
    have f : Follows t s x := by
      intro n hn
      have k := fl _ (x n).val _ (at_iff.mpr ((seqZ_apply _ n _).mpr rfl))
        ((turn_iff _ _).mpr hn) ((restrict_play m hx x n).mpr rfl)
      exact Subtype.ext ((strategyZ_at _ _ _).mp (mem_inter.mp (at_iff.mp k)).1).symm
    apply (outcome_iff t).mpr
    cases t <;> exact win x hz f

theorem ordinaryWinner (m : ModelsZF W) (hx : X ∈ W) (h : WinnerIn W X A) :
    Sieve.determined (Sieve.inside W) X A := by
  rcases h with h|h
  · exact ⟨_,ordinary_of m hx .first h⟩
  · exact ⟨_,ordinary_of m hx .second h⟩

end
end SieveTransport
