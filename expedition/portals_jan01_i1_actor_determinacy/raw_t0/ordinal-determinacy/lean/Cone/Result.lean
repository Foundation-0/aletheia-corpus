import Cone.Game

/-!
Martin's cone theorem in the given transitive model. Read a play as the set
of indices carrying the move 1. The player opposing a winning strategy writes
an arbitrary real that computes its code. The entire play can be simulated
from that real, which is itself read back from the opponent's coordinates.
-/
namespace UniversalDet.Stronger.Cone
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Boundary.ChoiceGame
open Classical
variable {D A x y z H : Z}

theorem first_match (m : ModelsZF D) (hx : x ∈ Cantor D) (s : Strat)
    (hs : strategyZ s ∈ D) (h : Computes x (negative D (strategyZ s))) :
    degree D (digits (playZ (against s (send D x)))) = degree D x := by
  let p := against s (send D x)
  have old := Match.internal m m.omega_mem hs (send_old m hx)
  have play (n : ℕ) : val (p n) =
      if n % 2 = 0 then val (s (prefixAt p n)) else bit x (n / 2) := by
    split
    · rename_i e
      rw [show p n = _ from against_first s (send D x) n (by simp [turn,e])]
    · rename_i e
      rw [show p n = _ from against_second s (send D x) n (by simp [turn,e]),
        send_val m hx,Search.prefix_length]
  apply (degree_equiv (digits_real m old) hx).mpr
  refine ⟨computes_play m s h p 0 play,extracts p 1 ?_⟩
  intro i
  rw [play,ite_eq_right (by omega),show (i+i+1)/2 = i by omega]

theorem second_match (m : ModelsZF D) (hx : x ∈ Cantor D) (s : Strat)
    (hs : strategyZ s ∈ D) (h : Computes x (negative D (strategyZ s))) :
    degree D (digits (playZ (against (send D x) s))) = degree D x := by
  let p := against (send D x) s
  have old := Match.internal m m.omega_mem (send_old m hx) hs
  have play (n : ℕ) : val (p n) =
      if n % 2 = 1 then val (s (prefixAt p n)) else bit x (n / 2) := by
    split
    · rename_i e
      rw [show p n = _ from against_second (send D x) s n (by simp [turn,e])]
    · rename_i e
      rw [show p n = _ from against_first (send D x) s n (by simp [turn,show n % 2 = 0 by omega]),
        send_val m hx,Search.prefix_length]
  apply (degree_equiv (digits_real m old) hx).mpr
  refine ⟨computes_play m s h p 1 play,extracts p 0 ?_⟩
  intro i
  rw [play,ite_eq_right (by omega),show (i+i+0)/2 = i by omega]

theorem proved : Boundary.ConeTheorem := by
  intro D m ad A h
  have a := (mem_powers.mp h).1
  rcases ad _ (legal m a) with ⟨s,hs,w⟩|⟨s,hs,w⟩
  · left
    apply mem_sep.mpr
    refine ⟨h,_,negative_real m hs,?_⟩
    intro d hd b
    obtain ⟨x,hx,rfl⟩ := im_iff.mp hd
    have old := Match.internal m m.omega_mem hs (send_old m hx)
    have t := (arena_iff m _ old).mp (w _ old (against_first _ _))
    rwa [first_match m hx s hs (mem_sep.mp b).2] at t
  · right
    apply mem_sep.mpr
    refine ⟨mem_powers.mpr ⟨m.difference (degrees_old m) a,fun _ k => (mem_sdiff.mp k).1⟩,
      _,negative_real m hs,?_⟩
    intro d hd b
    refine mem_sdiff.mpr ⟨hd,?_⟩
    obtain ⟨x,hx,rfl⟩ := im_iff.mp hd
    have old := Match.internal m m.omega_mem (send_old m hx) hs
    intro t
    apply w _ old (against_second _ _)
    apply (arena_iff m _ old).mpr
    rwa [second_match m hx s hs (mem_sep.mp b).2]

end
end UniversalDet.Stronger.Cone
