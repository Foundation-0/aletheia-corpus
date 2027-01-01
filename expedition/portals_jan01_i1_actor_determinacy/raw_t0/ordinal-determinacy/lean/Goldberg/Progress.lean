import Goldberg.Lifting

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

theorem lip_comp (f : Lip D F) (g : Lip D G) :
    Lip D (graphOn (Cantor D) fun x => ev F (ev G x)) := by
  refine ⟨graph_fn fun _ j => value f.1 (value g.1 j),?_⟩
  intro x a y b i t p
  rw [ev_graph a,ev_graph b]
  exact f.2 _ (value g.1 a) _ (value g.1 b) _ t (g.2 _ a _ b _ t p)

theorem progress (m : ModelsZF D) (ad : AD D) (d : c ∈ D)
    (p : Cuts.CodesCuts D I P) (n' : n ∈ omegaZ) (b : B ∈ powers D I)
    (f : F ∈ D) (u : Lip D F) (w : Safe D P c B F n) (a : A ∈ powers D I) :
    ∃ T ∈ powers D I, ∃ G ∈ D, Lip D G ∧ Safe D P c T G (insert n n) ∧
    (∃ H ∈ D, Transition D P c F n T G H) ∧
      ((∀ i ∈ I, i ∈ T ↔ i ∈ B ∧ i ∈ A) ∨ (∀ i ∈ I, i ∈ T ↔ i ∈ B ∧ i ∉ A)) := by
  obtain ⟨x,v,e⟩ := im_iff.mp (p.2.2 a)
  obtain ⟨r,H,h,j,k,q⟩ := cut_answer m ad d f n' v
  let G := graphOn (Cantor D) fun y => ev F (ev H y)
  have g : G ∈ D := graph_mem m (cantor_mem m) (by model)
  let T := B.sep fun i => r ↔ i ∈ A
  have a' := (mem_powers.mp a).1
  have tb : T ⊆ B := sep_subset
  have t : T ∈ powers D I := by
    refine mem_powers.mpr ⟨Rel.sep m (mem_powers.mp b).1 ?_,fun _ l => (mem_powers.mp b).2 (tb l)⟩
    by_cases s : r
    · simp only [s,true_iff]; uniform
    simp only [s,false_iff]; uniform
  have tr : Transition D P c F n T G H := by
    refine ⟨j,k,?_⟩
    intro y l
    obtain ⟨o,z,b'⟩ := q _ l
    rw [ev_graph l,b',o]
    exact ⟨rfl,z,fun _ t => by rw [e]; exact (mem_sep.mp t).2⟩
  refine ⟨T,t,G,g,lip_comp u j,next_safe m n' w tb tr,⟨_,h,tr⟩,?_⟩
  by_cases z : r
  · left; intro i _; simp [T,z]
  right; intro i _; simp [T,z]

end
end VerificationMaster.Goldberg
