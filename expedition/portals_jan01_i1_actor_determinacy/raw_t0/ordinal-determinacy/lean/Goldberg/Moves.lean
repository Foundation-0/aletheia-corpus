import Goldberg.Turns

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Stronger.Cone Boundary.ChoiceGame Companion
open Literature.Game
variable {σ : Strat} {α β : Seat} {f g : PlayNat} {n : ℕ}

def output (D : Z) (α : Seat) (σ : Strat) (x : Z) :=
  side α (playZ (Run D x α σ))

def writeGraph (D x : Z) := graphOn (Positions D omegaZ) (reply D x)

theorem write_fn (m : ModelsZF D) : Fn D (writeGraph D) := by
  have o := m.omega_mem
  have a := m.empty
  have b := positions_in m o
  have z := natZ_mem m 0
  have t := natZ_mem m 1
  unfold writeGraph Stronger.Cone.reply plus
  uniform

theorem write_eq (m : ModelsZF D) (x) : strategyZ (send D x) = writeGraph D x :=
  graph_of m _ (reply D x) fun _ => rfl

def graph (D : Z) (α : Seat) (σ : Strat) :=
  (prod (Cantor D) (Cantor D)).sep fun p =>
    ∃ w ∈ replies D α σ, w ∈ replies D (opp α) (send D (left p)) ∧ side α w = right p

theorem old (m : ModelsZF D) (s : strategyZ σ ∈ D) (α : Seat) : graph D α σ ∈ D := by
  have a := cantor_mem m
  have b := replies_old m s α
  have c := side_fn m α
  have q := write_fn m
  have u := sequences_in m m.omega_mem
  have g := Weak.Device.rounds_mem m (opp α)
  apply Rel.sep m (m.product a a)
  have t (x) : replies D (opp α) (send D x) = (sequences D omegaZ).sep fun w =>
      ∀ i ∈ Weak.Device.rounds (opp α) D, pair (graphOn i (ev w)) (ev w i) ∈ writeGraph D x := by
    unfold replies
    rw [write_eq m]
  simp_rw [t]
  have w := m.omega_mem
  have z := m.empty
  have one := natZ_mem m 1
  have o := Companion.rounds_mem m α
  repeat' first | apply q.use | apply c.use | modelStep

theorem graph_iff (m : ModelsZF D) (s : strategyZ σ ∈ D) (α : Seat) :
    pair x y ∈ graph D α σ ↔ x ∈ Cantor D ∧ output D α σ x = y := by
  simp only [graph,mem_sep,left_pair,right_pair,pair_mem_prod]
  constructor
  · rintro ⟨⟨h,_⟩,_,t,b,rfl⟩
    obtain ⟨p,old',p',rfl⟩ := follow_play m t
    exact ⟨h,by rw [unique_play p' ((follows m old').mp b)]; rfl⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨u,v,w⟩ := plays m h s α
    exact ⟨⟨h,side_real m α u⟩,_,(follows m u).mpr v,(follows m u).mpr w,rfl⟩

theorem results (m : ModelsZF D) (s : strategyZ σ ∈ D) (α : Seat) :
    IsFunc (Cantor D) (Cantor D) (graph D α σ) ∧
      ∀ x ∈ Cantor D, ev (graph D α σ) x = output D α σ x := by
  have a : IsFunc (Cantor D) (Cantor D) (graph D α σ) :=
    ⟨sep_subset,fun _ h => ⟨_,(graph_iff m s α).mpr ⟨h,rfl⟩,
      fun _ e => ((graph_iff m s α).mp e).2.symm⟩⟩
  exact ⟨a,fun _ h => ev_eq (isFunc_iff.mp a).2.1 ((graph_iff m s α).mpr ⟨h,rfl⟩)⟩

end
end VerificationMaster.Goldberg
