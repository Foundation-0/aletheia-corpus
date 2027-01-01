import Goldberg.Candidates

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}

theorem roster_count (m : ModelsZF D) (a : N ∈ D) (u : roster N ⊆ X) :
    roster N ∈ CountableIn D X := by
  have h : Fn D (ev N) := by model
  apply count_of_lists m ((roster_fn m).val a) u
  refine ⟨_,graph_mem m m.omega_mem h,?_,?_⟩
  · intro x y z i j
    exact (pair_graphOn.mp i).2.trans (pair_graphOn.mp j).2.symm
  intro x i
  obtain ⟨_,j,rfl⟩ := im_iff.mp i
  exact ⟨_,j,pair_graphOn.mpr ⟨j,rfl⟩⟩

theorem label_list (m : ModelsZF D) (a : N ∈ D) (r : H ∈ D)
    (h : roster N ⊆ J) (t : Decreases J R L H) :
    ∃ s ∈ sequences D L, conforms N H s := by
  let b := fun i => ev H (ev N i)
  have e : Fn D b := by unfold b; model
  refine ⟨graphOn omegaZ b,stream.mpr ⟨graph_mem m m.omega_mem e,graph_fn ?_⟩,
    fun _ j => ev_graph j⟩
  exact fun _ j => t.1 _ (h (im_iff.mpr ⟨_,j,rfl⟩))

def qualified (D : Z) (E : Z → Z → Z → Prop) (u A : Z) (f g : Z → Z) :=
  ∀ x ∈ A, arg D x = u → roster (f x) ⊆ Cantor D ∧
    g x ⊆ prod (roster (f x)) (roster (f x)) ∧ E u (f x) (g x)

def cofinalLists (D u A R : Z) (f g : Z → Z) :=
  ∀ I ∈ CountableIn D (Cantor D), ∃ x ∈ Cantor D, x ∈ A ∧
    arg D x = u ∧ agreesOn (f x) (g x) R ∧ I ⊆ roster (f x)

theorem cofinalLists.candidate (m : ModelsZF D) (v : Fn D f)
    (l : H ∈ D) (t : Decreases (Cantor D) R L H) (e : qualified D E u A f g)
    (c : cofinalLists D u A R f g) (i : I ∈ CountableIn D (Cantor D)) :
    ∃ b ∈ candidates D L A R H u f g, I ⊆ roster (f (left b)) := by
  obtain ⟨x,a,k,j,r,h⟩ := c _ i
  obtain ⟨s,p,w⟩ := label_list m (v.val (mem_powers.mp a).1) l (e _ k j).1 t
  refine ⟨pair x s,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a,p⟩,?_⟩,?_⟩
  · rw [left_pair,right_pair]
    exact ⟨k,j,r,w⟩
  rw [left_pair]; exact h

end
end VerificationMaster.Goldberg
