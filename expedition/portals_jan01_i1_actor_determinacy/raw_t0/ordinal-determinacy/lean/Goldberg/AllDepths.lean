import Goldberg.Coherent

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

namespace Arena
variable (ar : Arena D A R K S O)
include ar

theorem all_depths : ∃ H, Assign D A K H ∧
    ∀ n ∈ omegaZ, Pending D A R H (instrument D A K S O) n := by
  obtain ⟨F,f,l,v⟩ := ar.tower
  have m := ar.model
  have w := m.omega_mem
  let H := diagonalBook D A F
  have h : H ∈ D := by
    apply graph_mem m (m.product ar.states (cantor_mem m))
    uniform
  have a : Assign D A K H := by
    refine ⟨h,?_⟩
    intro x b z c
    apply stream.mpr
    refine ⟨(show Fn D (ev H) by model).val (m.ordered (m.trans _ ar.states b)
      (mem_powers.mp c).1),?_⟩
    rw [show H = diagonalBook D A F from rfl,diagonalBook,ev_graph (pair_mem_prod.mpr ⟨b,c⟩)]
    apply graph_fn
    intro i t
    obtain ⟨i,rfl⟩ := omegaZ_cases t
    rw [← natZ_step]
    exact value (stream.mp ((l (i+1)).1.2 _ b _ c)).2 t
  refine ⟨H,a,?_⟩
  intro n q x e z y
  obtain ⟨n,rfl⟩ := omegaZ_cases q
  obtain ⟨j,t,r,g⟩ := (l n).2 _ e _ y
  refine ⟨_,t,r,?_⟩
  intro i b
  exact ((agrees n v _ e _ y _ b).symm.trans (g _ b)).trans
    (signal_agree m ar.dc ar.labels.1 ar.labels.2.1 ar.samples (l n).1 a q
      (agrees n v) (mem_insert_of_mem _ b))

theorem information : ∃ H, ∃ E ∈ D, Assign D A K H ∧
    (∀ x ∈ A, ev E x ∈ sequences D K) ∧
    (∀ x ∈ A, ∀ i ∈ omegaZ, ev (ev E x) (num D i (natZ 0)) = ev (ev O x) i ∧
      ev (ev E x) (tagMark D i) = mark D A K S H i x) ∧
    ∀ x ∈ A, ∀ z ∈ Cantor D, ∀ n ∈ omegaZ, ∃ y ∈ A,
      pair (pair x z) y ∈ R ∧ SameTo n (ev H (pair x z)) (ev E y) := by
  obtain ⟨H,h,l⟩ := ar.all_depths
  let E := record D A K S O H
  have m := ar.model
  have g : E ∈ D := recording m ar.labels.1 ar.states ar.samples.1 ar.obs h.1
  have v (x) (t : x ∈ A) (i) (q : i ∈ omegaZ) :
      ev (ev E x) i = signal D A K S O H i x := by
    rw [show E = record D A K S O H from rfl,record,ev_graph t,gesture,ev_graph q]
  refine ⟨H,E,g,h,?_,?_,?_⟩
  · intro x b
    apply stream.mpr
    refine ⟨(show Fn D (ev E) by model).val (m.trans _ ar.states b),?_⟩
    rw [show E = record D A K S O H from rfl,record,ev_graph b]
    exact graph_fn fun _ _ => signal_small m ar.dc ar.ad ar.states ar.labels ar.samples h ar.visible b
  · intro x b i t
    rw [v _ b _ (num_mem m t (natZ_in_omega _)),v _ b _ (tag_in m t),signal_eq,signal_eq,
      observed m t,scored m t]
    exact ⟨rfl,rfl⟩
  intro x b z e n t
  obtain ⟨y,r,s,p⟩ := l _ t _ b _ e
  exact ⟨_,r,s,fun i j => (p _ j).trans
    (v _ r _ ((natural_bound m).ord.mem_trans j t)).symm⟩

end Arena

end
end VerificationMaster.Goldberg
