import Goldberg.Drift

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

structure Report (D A R L K S H E : Z) : Prop where
  active : Arena D A R K S (graphOn A id)
  states : A ⊆ sequences D L
  bound : L ∈ D
  replies : Assign D A K H
  old : E ∈ D
  typed : ∀ x ∈ A, ev E x ∈ sequences D K
  reads : ∀ x ∈ A, ∀ i ∈ omegaZ, ev (ev E x) (num D i (natZ 0)) = ev x i
  scores : Registers D A K S H E
  realizes_prefix : ∀ x ∈ A, ∀ z ∈ Cantor D, ∀ n ∈ omegaZ, ∃ y ∈ A,
      pair (pair x z) y ∈ R ∧ SameTo n (ev H (pair x z)) (ev E y)

theorem report (m : ModelsZF D) (dc : DC D) (ad : AD D) (a : A ∈ D) (r : R ∈ D)
    (l : L ∈ D) (o : L.IsOrdinal) (u : A ⊆ sequences D L)
    (w : ∀ x ∈ A, ∀ z ∈ Cantor D, ∃ y ∈ A, pair (pair x z) y ∈ R) :
    ∃ K S H E, Report D A R L K S H E := by
  obtain ⟨K,k,v⟩ := envelope m a l o
  obtain ⟨S,s⟩ := dense m dc
  have f : Arena D A R K S (graphOn A id) := by
    refine ⟨m,dc,ad,a,r,k,s,graph_mem m a (by unfold id; model),?_,w⟩
    intro x b
    rw [ev_graph b,id_eq]
    obtain ⟨p,t,q⟩ := stream.mp (u b)
    apply stream.mpr
    refine ⟨p,?_,q⟩
    intro y j
    obtain ⟨i,e,z,h,rfl⟩ := mem_prod.mp (t j)
    exact pair_mem_prod.mpr ⟨e,v h⟩
  obtain ⟨H,E,b,h,p,q,g⟩ := f.information
  refine ⟨K,S,H,E,f,u,l,h,b,p,?_,fun _ y _ i => (q _ y _ i).2,g⟩
  intro x e i j
  rw [(q _ e _ j).1,ev_graph e,id_eq]

def Approaches (D A R E x z t : Z) := ∀ n ∈ omegaZ, ∃ a ∈ A, ∃ b ∈ Cantor D, ∃ y ∈ A,
  pair (pair a b) y ∈ R ∧ SameTo n x a ∧ Prefix b z n ∧ SameTo n t (ev E y)

end
end VerificationMaster.Goldberg
