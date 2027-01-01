import SuslinSelect.Steps

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD
variable {f : Z → Z}

theorem Paths.output (m : ModelsZF D) (hp : P ∈ D) (h : Paths D P f)
    (a : x ∈ Cantor D) (b : y ∈ Cantor D) :
    y ∈ Sparse.output D P x ↔ ∃ i ∈ omegaZ, pair x y ∈ f i := by
  constructor
  · intro t
    let H := (Cantor D).sep fun z => ∃ i ∈ omegaZ, pair z y ∈ f i
    have u : H ∈ powers D (Cantor D) := by
      refine mem_powers.mpr ⟨Rel.sep m (cantor_mem m) ?_,sep_subset⟩
      have o := m.omega_mem
      have q := h.old
      have l := (mem_powers.mp b).1
      model
    have v : covers D (graphOn (Cantor D) (Sparse.stop D))
        (graphOn (Cantor D) (edges D P)) y H := by
      intro z k e
      unfold CodesAD.step at e
      rw [ev_graph k,ev_graph k] at e
      apply mem_sep.mpr
      refine ⟨k,?_⟩
      rcases e with s | ⟨w,g,r⟩
      · exact ⟨_,natZ_in_omega 0,by rw [h.init,leaves_iff k b]; exact s⟩
      obtain ⟨i,j,n⟩ := (mem_sep.mp r).2
      obtain ⟨l,rfl⟩ := omegaZ_cases j
      exact ⟨_,natZ_in_omega (l+1),by rw [h.next,advance_iff k b]; exact ⟨_,g,n⟩⟩
    unfold Sparse.output CodesAD.decode sources at t
    exact (mem_sep.mp ((mem_sep.mp (mem_sep.mp t).2).2 _ u v)).2
  rintro ⟨i,w,t⟩
  obtain ⟨j,rfl⟩ := omegaZ_cases w
  clear w
  induction j generalizing x with
  | zero =>
    rw [h.init,leaves_iff a b] at t
    exact (Sparse.output_iff m hp b a).mpr (.inl t)
  | succ n ih =>
    rw [h.next,advance_iff a b] at t
    obtain ⟨z,q,k⟩ := t
    exact (Sparse.output_iff m hp b a).mpr (.inr ⟨_,q,ih (edge_real q) k⟩)

theorem Paths.sectionRep (h : Paths D P f) (d : Bound D K)
    (r : Represented D K fun x y => ev P x ∈ ev P y)
    (e : z ∈ Cantor D) (w : i ∈ omegaZ) :
    Represented D K fun x y => pair z (link D (natZ 0) x y) ∈ f i := by
  obtain ⟨T,c,l⟩ := h.finite d r w
  let m := d.zf
  let p := fun x y t => At T z (link D (natZ 0) x y) t
  have ex : Explicit D p := by
    have a := c.old
    have b := (mem_powers.mp e).1
    let k := fun z => CodesAD.triple D (natZ 0) (left z) (right z)
    have q : Fn D k := triple_fn m (natZ_mem m 0)
    have eq : link D (natZ 0) = fun x y => k (pair x y) := rfl
    unfold Explicit Pred p At left right
    rw [eq]
    model
  have st : Stable D K p := by
    intro x y t f' v u a b j X Y Z' A
    exact c.stable e (links m 0 a b).1 j (.fixed _)
      (RealLim.linked m 0 a b X Y (A.map fun _ e => ⟨e.1,e.2.1⟩)) Z'
      (A.map fun _ t => ⟨e,(links m 0 t.1 t.2.1).1,t.2.2⟩)
  exact represented d ex st fun _ a _ b => l _ e _ (links m 0 a b).1

end
end VerificationMaster.SuslinSelect
