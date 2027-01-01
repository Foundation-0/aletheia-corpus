import Goldberg.Fibers

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def full (D K T : Z) := (Cantor D).sep fun x =>
  ∀ y ∈ Cantor D, Projection D K T x y

theorem full_old (m : ModelsZF D) (c : Closed D K T) : full D K T ∈ D := by
  have w := cantor_mem m
  have k := sequences_in m c.labels
  have t := c.old
  apply Rel.sep m w
  unfold SuslinSelect.Projection SuslinSelect.At
  model

theorem full_assign (m : ModelsZF D) (c : Closed D K T) :
    ∃ H, Assign D (full D K T) K H ∧
      ∀ x ∈ full D K T, ∀ y ∈ Cantor D, SuslinSelect.At T x y (ev H (pair x y)) := by
  let H := graphOn (prod (Cantor D) (Cantor D)) (chosen D K T)
  have e (x) (a : x ∈ full D K T) (y) (b : y ∈ Cantor D) :
      SuslinSelect.At T x y (ev H (pair x y)) := by
    unfold H
    rw [ev_graph (pair_mem_prod.mpr ⟨(mem_sep.mp a).1,b⟩)]
    exact chosen_at m c b ((mem_sep.mp a).2 _ b)
  have g := cantor_mem m
  exact ⟨H,⟨graph_mem m (m.product g g) (chosen_fn m c),
    fun _ h _ v => (c.types (e _ h _ v)).2.2⟩,e⟩

/-- Every real section has a branch. The new tree uses only ordinal
labels and has exactly those reals as its projection. -/
theorem full_projection (m : ModelsZF D) (dc : DC D) (ad : AD D) (c : Closed D K T) :
    ∃ L, Represented D L (fun x _ => x ∈ full D K T) := by
  obtain ⟨H,h,p⟩ := full_assign m c
  obtain ⟨S,s⟩ := dense m dc
  have a := full_old m c
  obtain ⟨L,d,l,f⟩ := note_bound m dc ad c.labels c.ord a s h
  have v : logBook D (full D K T) K S H ∈ D :=
    graph_mem m a (notes_fn m c.labels a s.1 h.1)
  refine ⟨_,represent m a d l v ?_ ?_⟩
  · intro x b
    rw [logBook,ev_graph b]
    exact f _ b
  intro x b t t' r
  apply mem_sep.mpr
  refine ⟨b,?_⟩
  intro z q
  obtain ⟨X,Y,w⟩ := witness m dc ad c.labels c.ord a h s b t' r q
  exact realizes m c h p b q sep_subset w

theorem universal (m : ModelsZF D) (dc : DC D) (ad : AD D)
    {P : Z → Z → Prop} (h : Represented D K P) :
    ∃ L, Represented D L (fun x _ => ∀ y ∈ Cantor D, P x y) := by
  obtain ⟨T,c,q⟩ := h
  obtain ⟨L,U,g,b⟩ := full_projection m dc ad c
  refine ⟨L,U,g,?_⟩
  intro x a y e
  rw [← b _ a _ e]
  simp only [full,mem_sep,and_iff_right a]
  exact ⟨fun r _ t => (q _ a _ t).mp (r _ t),fun r _ t => (q _ a _ t).mpr (r _ t)⟩

theorem universal_relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    {P : Z → Z → Prop} (h : Represented D K P) :
    ∃ L, Represented D L (fun x _ => ∀ y ∈ Cantor D, P x y) :=
  universal lr.1.1 (Sample.dependent w lr) ad h

end
end VerificationMaster.Goldberg
