import Goldberg.CountTables

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}

theorem hc_graph (m : ModelsZF D) (dc : DC D) (a : G ∈ D)
    (u : IsFunc I (hereditary D) G) (v : I ⊆ omegaZ) : G ∈ hereditary D := by
  have w := omega_object m
  have r : Fn D (fun i => pair i (ev G i)) := by model
  apply hc_closed m dc
  apply count_of_lists m a
  · intro _ e
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp (u.1 e)
    exact hc_pair m dc (objects_trans m m.omega_mem _ w (v i)) j
  refine ⟨_,graph_mem m m.omega_mem (q := fun i => pair i (ev G i)) r,?_,?_⟩
  · intro _ _ _ k l
    exact (pair_graphOn.mp k).2.trans (pair_graphOn.mp l).2.symm
  intro x e
  obtain ⟨_,i,_,_,rfl⟩ := mem_prod.mp (u.1 e)
  exact ⟨_,v i,pair_graphOn.mpr ⟨v i,by rw [ev_eq (isFunc_iff.mp u).2.1 e]⟩⟩

theorem hc_tuple (m : ModelsZF D) (dc : DC D) {v : Fin n → Z}
    (t : InModel (hereditary D) v) : Language.tuple v ∈ hereditary D := by
  have a : hereditary D ∈ D := objects_old m m.omega_mem
  exact hc_graph m dc (m.trans _ (Companion.positions_in m a) (Language.tuple_in m a t))
    (Language.tuple_fn t) ((natural_bound m).ord.subset_of_mem (natZ_in_omega n))

def addOne (a : Z) (q : Z → Z) (x : Z) := if left x = ∅ then a else q (right x)

def Supplies (D : Z) (q : Z → Z) (R : Z → Prop) :=
  Fn D q ∧ ∀ y, R y → ∃ x ∈ hereditary D, q x = y

theorem Supplies.extend {q : Z → Z} (s : Supplies D q R₀) (m : ModelsZF D)
    (dc : DC D) (i : a ∈ D) : Supplies D (addOne a q) (fun x => x = a ∨ R₀ x) := by
  constructor
  · have h := s.1
    have e := m.empty
    unfold Fn addOne left right
    model
  intro y t
  have e := real_object m (empty_real m)
  rcases t with rfl|t
  · exact ⟨_,hc_pair m dc e e,by simp only [addOne,left_pair,ite_true]⟩
  obtain ⟨x,h,rfl⟩ := s.2 _ t
  have l : natZ 1 ≠ ∅ := by
    intro c
    exact notMem_empty (natZ 0) (c ▸ (natZ_lt.mpr (show 0 < 1 by decide)))
  exact ⟨_,hc_pair m dc (ht_index m 1) h,by simp [addOne,left_pair,right_pair,l]⟩

theorem Origin.supply (o : Origin φ M X z T I H) (m : ModelsZF D) (dc : DC D)
    (a : M ∈ D) (s : X ⊆ hereditary D) :
    ∃ q, Supplies D q (anchors X z T I H) := by
  have r : Supplies D id (fun x => x ∈ X) := ⟨Tm.var (),fun _ i => ⟨_,s i,rfl⟩⟩
  have u := m.trans _ a o.seed
  have y := m.trans _ a o.time
  have b := r.extend m dc u
  have c := b.extend m dc (m.trans _ u o.input)
  have d := c.extend m dc (m.trans _ y o.top)
  have e := d.extend m dc y
  have f := e.extend m dc (m.trans _ a o.book)
  refine ⟨_,f.1,fun x h => f.2 _ ?_⟩
  unfold anchors at h
  tauto

end
end VerificationMaster.Goldberg
