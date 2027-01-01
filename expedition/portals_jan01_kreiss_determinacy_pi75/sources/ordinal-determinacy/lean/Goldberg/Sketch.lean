import Goldberg.Extension

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

structure Arena (D A R K S O : Z) : Prop where
  model : ModelsZF D
  dc : DC D
  ad : AD D
  states : A ∈ D
  edges : R ∈ D
  labels : Envelope D A K
  samples : Dense D S
  obs : O ∈ D
  visible : ∀ x ∈ A, ev O x ∈ sequences D K
  serial : ∀ x ∈ A, ∀ z ∈ Cantor D, ∃ y ∈ A, pair (pair x z) y ∈ R

def Sketch (D A R K S O n H : Z) :=
  Assign D A K H ∧ Pending D A R H (instrument D A K S O) n

namespace Arena
variable (ar : Arena D A R K S O)
include ar

theorem next (p : n ∈ omegaZ) (u : Sketch D A R K S O n H) :
    Sketch D A R K S O (insert n n) (advance D A R K (instrument D A K S O) n H) := by
  let f := instrument D A K S O
  have m := ar.model
  have d := ar.labels.1
  have o := ar.labels.2.1
  have k : ∀ y ∈ A, f (pair H (pair n y)) ∈ K :=
    fun _ h => signal_small m ar.dc ar.ad ar.states ar.labels ar.samples u.1 ar.visible h
  have g : Fn D f := slot_fn m d ar.states ar.samples.1 ar.obs
  let G := advance D A R K f n H
  have t : Assign D A K G := advance_typed m ar.states ar.edges d g p o k u.1 u.2
  have v : Progresses D A n H G := advance_agree p
  refine ⟨t,?_⟩
  intro x a z b
  obtain ⟨_,y,w,h,e⟩ := mem_sep.mp (first_reply o k (u.2 _ a _ b))
  refine ⟨y,w,h.2.1,?_⟩
  intro i j
  refine Eq.trans ?_ (signal_agree (O := O) m ar.dc d o ar.samples u.1 t p v j)
  rcases mem_insert_iff.mp j with l|l
  · subst i
    rw [advance,ev_graph (pair_mem_prod.mpr ⟨a,b⟩),ev_graph p,ite_eq_left rfl]
    exact e.symm
  exact (v _ a _ b _ l).symm.trans (h.2.2 _ l)

theorem start :
    Sketch D A R K S O (natZ 0) (graphOn (prod A (Cantor D)) fun _ =>
      graphOn omegaZ fun _ => ∅) := by
  have m := ar.model
  have z := m.empty
  have w := m.omega_mem
  have y := graph_mem m w (q := fun _ => ∅) (by model)
  refine ⟨⟨graph_mem m (m.product ar.states (cantor_mem m)) (Tm.const y),?_⟩,?_⟩
  · intro x i t j
    rw [ev_graph (pair_mem_prod.mpr ⟨i,j⟩)]
    exact stream.mpr ⟨y,graph_fn fun _ _ => ar.labels.2.2.1⟩
  intro x i t j
  obtain ⟨u,h,q⟩ := ar.serial _ i _ j
  exact ⟨_,h,q,fun _ b => by simp [natZ] at b⟩

end Arena

end
end VerificationMaster.Goldberg
