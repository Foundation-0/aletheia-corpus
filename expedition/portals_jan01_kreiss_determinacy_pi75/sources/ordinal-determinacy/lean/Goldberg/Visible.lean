import Goldberg.Continuations

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def visible (D t : Z) := graphOn omegaZ fun i => ev t (num D i (natZ 0))

theorem visible_at (m : ModelsZF D) (n' : n ∈ omegaZ) :
    ∃ l ∈ omegaZ, n ⊆ l ∧ ∀ i ∈ n, num D i (natZ 0) ∈ l := by
  obtain ⟨n,rfl⟩ := omegaZ_cases n'
  have o := (natural_bound m).ord
  have w : Soon fun r => ∀ i ∈ natZ n, num D i (natZ 0) ∈ natZ r := by
    apply Soon.finite (p := fun i r => num D i (natZ 0) ∈ natZ r) n'
    intro i t
    obtain ⟨j,e⟩ := omegaZ_cases (num_mem m (o.mem_trans t n') (natZ_in_omega 0))
    exact ⟨j+1,fun _ r => by rw [← e]; exact natZ_lt.mpr r⟩
  obtain ⟨p,h⟩ := w
  have v := natZ_in_omega (max p (n+1))
  exact ⟨_,v,(o.mem v).subset_of_mem (natZ_lt.mpr (show n < max p (n+1) by omega)),
    h _ (le_max_left _ _)⟩

def nearEdge (D A R E x z t : Z) := ∀ n ∈ omegaZ, ∃ a ∈ A, ∃ b ∈ Cantor D, ∃ y ∈ A,
  pair (pair a b) y ∈ R ∧ SameTo n x a ∧ Prefix b z n ∧
    SameTo n (visible D t) y ∧ SameTo n t (ev E y)


namespace Report
variable (rp : Report D A R L K S H E)
include rp

theorem see (h : Approaches D A R E x z t) : nearEdge D A R E x z t := by
  have m := rp.active.model
  intro n q
  obtain ⟨l,j,s,w⟩ := visible_at m q
  obtain ⟨a,u,b,c,y,e,r,d,f,g⟩ := h _ j
  refine ⟨_,u,_,c,_,e,r,fun _ i => d _ (s i),fun _ i => f _ (s i),?_,fun _ i => g _ (s i)⟩
  intro i p
  have v := (natural_bound m).ord.mem_trans p q
  rw [visible,ev_graph v,g _ (w _ p),rp.reads _ e _ v]

theorem state (a : t ∈ sequences D K) (h : nearEdge D A R E x z t) :
    visible D t ∈ sequences D L := by
  have m := rp.active.model
  have u := (stream.mp a).1
  apply stream.mpr
  refine ⟨graph_mem m m.omega_mem ?_,graph_fn ?_⟩
  · have b := table_mem m
    have y := natZ_mem m 0
    unfold num
    model
  intro i p
  obtain ⟨i,rfl⟩ := omegaZ_cases p
  obtain ⟨_,_,_,_,y,e,_,_,_,v,_⟩ := h _ (natZ_in_omega (i+1))
  have g := v _ (natZ_lt.mpr (Nat.lt_succ_self i))
  rw [visible,ev_graph p] at g
  rw [g]
  exact value (stream.mp (rp.states e)).2 p
end Report

end
end VerificationMaster.Goldberg
