import Boundary.ChoiceGame
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

namespace ChoiceGame
open Companion

def asks (n : Letter omegaZ) : Strat := fun _ => n
def demand (D i : Z) := graphOn (Positions D omegaZ) (fun _ => i)

theorem demand_eq (m : ModelsZF D) (n : Letter omegaZ) : strategyZ (asks n) = demand D n.val :=
  graph_of m _ (fun _ => n.val) (fun _ => rfl)

theorem ask_old (m : ModelsZF D) (n : Letter omegaZ) : strategyZ (asks n) ∈ D := by
  rw [demand_eq m]
  exact graph_mem (q := fun _ => n.val) m (positions_in m m.omega_mem)
    (Tm.const (m.trans _ m.omega_mem n.property))

def game (D T i : Z) := (prod omegaZ omegaZ).sep fun z =>
  ∃ k ∈ omegaZ, ∃ y ∈ omegaZ, z = pair k y ∧
    ∃ n ∈ omegaZ, ∃ p ∈ D, ∃ c ∈ D, k ∈ n ∧ pair k y ∈ p ∧
      Match.Certificate D omegaZ (demand D i) T (natZ 0) n p c

theorem game_fn (m : ModelsZF D) (ht : t ∈ D) : Fn D (game D t) := by
  have w := m.omega_mem
  have r := positions_in m w
  have e := m.empty
  have z := natZ_mem m 0
  unfold game Match.Certificate Match.alt demand
  uniform

theorem game_eq (m : ModelsZF D) (n : Letter omegaZ) (t : Strat) :
    playZ (against (asks n) t) = game D (strategyZ t) n.val := by
  ext z
  rw [game,mem_sep,← demand_eq m n]
  constructor
  · intro h
    refine ⟨(play_isFunc _).1 h,?_⟩
    obtain ⟨k,rfl⟩ := mem_range.mp h
    exact ⟨natZ k,natZ_in_omega k,(against (asks n) t k).val,(against (asks n) t k).property,rfl,
      natZ (k+1),natZ_in_omega _,_,posZ_internal m m.omega_mem (prefixAt (against (asks n) t) (k+1)),
      _,Match.ticks_mem m (k+1),natZ_lt.mpr (Nat.lt_succ_self k),
      (Match.history_mem _ _ _).mpr ⟨k,Nat.lt_succ_self k,rfl⟩,Match.cert_exists m m.omega_mem _ _ _⟩
  · rintro ⟨_,i,_,y,_,rfl,j,hj,p,_,c,_,hi,hp,h⟩
    obtain ⟨k,rfl⟩ := omegaZ_cases hj
    obtain ⟨l,hl,rfl⟩ := natZ_cases hi
    exact (seqZ_apply _ _ _).mpr ((isFunc_iff.mp h.2.1).2.1 (Match.cert_entry h l hl) hp)

theorem second_wins (m : ModelsZF D) (ad : AD D) (h : RealFamily D F) :
    ∃ t : Strat, strategyZ t ∈ D ∧ ∀ i : Letter omegaZ,
      answer D (game D (strategyZ t) i.val) ∈ ev F i.val := by
  rcases ad _ (payoff m h.1) with ⟨s,hs,w⟩|⟨t,ht,w⟩
  · obtain ⟨x,a⟩ := h.2.2 _ (s []).property
    have b := (mem_powers.mp (value h.2.1 (s []).property)).2 a
    have old := Match.internal m m.omega_mem hs (internal m b)
    have k := w _ old (against_first _ _)
    exfalso
    apply (outcome F _ old).mpr _ k
    rw [writes m b s hs,against_first _ _ 0 rfl]
    exact a
  · refine ⟨t,ht,fun i => ?_⟩
    rw [← game_eq m i t]
    have old := Match.internal m m.omega_mem (ask_old m i) ht
    have k := (outcome F _ old).mp (w _ old (against_second _ _))
    rw [against_first _ _ 0 rfl] at k
    exact k

end ChoiceGame

open ChoiceGame

theorem ad_real_choice (m : ModelsZF D) (ad : AD D) (h : RealFamily D F) :
    ∃ G ∈ D, IsFunc omegaZ (Cantor D) G ∧ ∀ i ∈ omegaZ, ev G i ∈ ev F i := by
  obtain ⟨t,ht,w⟩ := second_wins m ad h
  have f := game_fn m ht
  let q := fun i => answer D (game D (strategyZ t) i)
  have o := m.omega_mem
  have a := m.empty
  have z := natZ_mem m 0
  have r := natZ_mem m 1
  have u : Fn D q := by unfold q answer odd plus; uniform
  refine ⟨_,graph_mem (q := q) m o u,graph_fn ?_,?_⟩
  · exact fun _ b => (mem_powers.mp (value h.2.1 b)).2 (w ⟨_,b⟩)
  intro i b
  rw [ev_graph b]
  exact w ⟨_,b⟩


end
end UniversalDet.Boundary

