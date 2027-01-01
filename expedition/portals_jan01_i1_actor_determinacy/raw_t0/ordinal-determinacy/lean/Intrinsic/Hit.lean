import Intrinsic.Basic
import Boundary.Uniform
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}


theorem Witness.parts (h : Witness D I U Y F) (a : i ∈ I) :
    ev F i ∈ D ∧ ev F i ⊆ Y := mem_powers.mp (value h.fn a)

theorem Witness.use (h : Witness D I U Y F) (m : ModelsZF D) (u : IsMeasure D I U)
    {f : Z → Z} (hf : Fn D f) (sub : ∀ i ∈ I, f i ⊆ ev F i)
    (big : AE U fun i => (f i).Nonempty) : ∃ y ∈ Y, AE U fun i => y ∈ f i := by
  have fn : IsFunc I (powers D Y) (graphOn I f) := graph_fn fun i a =>
    mem_powers.mpr ⟨hf.val (m.trans _ (dom u) a),fun _ b => (h.parts a).2 (sub i a b)⟩
  obtain ⟨y,b,c⟩ := h.hit _ (graph_mem m (dom u) hf) fn
    (fun i a => by rw [ev_graph a]; exact sub i a)
    (big.mono u fun _ a => by rw [ev_graph a]; exact id)
  exact ⟨_,b,c.mono u fun _ a => by rw [ev_graph a]; exact id⟩

theorem makeWitness (m : ModelsZF D) (u : IsMeasure D I U)
    {f : Z → Z} (hf : Fn D f) (sub : ∀ i ∈ I, f i ⊆ Y)
    (cover : ∀ y ∈ Y, AE U fun i => y ∈ f i)
    (hit : ∀ A ∈ D, IsFunc I (powers D Y) A → (∀ i ∈ I, ev A i ⊆ f i) →
      (AE U fun i => (ev A i).Nonempty) → ∃ y ∈ Y, AE U fun i => y ∈ ev A i) :
    Witness D I U Y (graphOn I f) := by
  refine ⟨graph_mem m (dom u) hf,graph_fn (fun _ a => mem_powers.mpr
    ⟨hf.val (m.trans _ (dom u) a),sub _ a⟩),?_,?_⟩
  · exact fun y b => (cover y b).mono u fun _ a => by rw [ev_graph a]; exact id
  · intro A a fn s
    exact hit _ a fn fun i k => by simpa only [ev_graph k] using s i k

theorem Witness.le (h : Witness D I U Y F) (g : Witness D I U Y G)
    (m : ModelsZF D) (u : IsMeasure D I U) : AE U fun i => ev F i ⊆ ev G i := by
  have a := h.internal
  have b := g.internal
  by_contra bad
  have e : AE U fun i => ¬ ∀ y ∈ ev F i, y ∈ ev G i :=
    AE.other bad m u (by model)
  have k : AE U fun i => (ev F i \ ev G i).Nonempty := by
    apply e.mono u
    intro i _ no
    by_contra neg
    exact no fun y t => Classical.byContradiction fun l => neg ⟨_,mem_sdiff.mpr ⟨t,l⟩⟩
  obtain ⟨y,l,v⟩ := h.use m u (f := fun i => ev F i \ ev G i) (by model)
    (fun _ _ _ c => (mem_sdiff.mp c).1) k
  obtain ⟨_,_,t,r⟩ := (v.and u (g.cover _ l)).get u
  exact (mem_sdiff.mp t).2 r

theorem Witness.unique (h : Witness D I U Y F) (g : Witness D I U Y G)
    (m : ModelsZF D) (u : IsMeasure D I U) : AE U fun i => ev F i = ev G i := by
  apply ((h.le g m u).and u (g.le h m u)).mono u
  intro _ _ k
  exact ZFSet.ext fun _ => ⟨fun a => k.1 a, fun a => k.2 a⟩

theorem Witness.subset (h : Witness D I U Y F) (m : ModelsZF D) (u : IsMeasure D I U)
    (hx : X ∈ D) (sub : X ⊆ Y) : Witness D I U X (graphOn I fun i => ev F i ∩ X) := by
  have e := h.internal
  apply makeWitness m u (by model) (fun _ _ _ a => (mem_inter.mp a).2)
    (fun _ a => (h.cover _ (sub a)).mono u fun _ _ b => mem_inter.mpr ⟨b,a⟩)
  intro A a _ s k
  obtain ⟨y,_,t⟩ := h.use m u (f := ev A) (by model)
    (fun _ b _ l => (mem_inter.mp (s _ b l)).1) k
  obtain ⟨_,b,l⟩ := t.get u
  exact ⟨_,(mem_inter.mp (s _ b l)).2,t⟩

theorem R.subset (h : R D I U Y) (m : ModelsZF D) (u : IsMeasure D I U)
    (hx : X ∈ D) (sub : X ⊆ Y) : R D I U X := by
  obtain ⟨_,w⟩ := h
  exact ⟨_,w.subset m u hx sub⟩

theorem identity (m : ModelsZF D) (hx : X ∈ D) (u : FineMeasure D X U) :
    Witness D (CountableIn D X) U X (graphOn (CountableIn D X) id) := by
  apply makeWitness m u.measure (by exact Tm.var ()) (fun _ h => (countable_parts h).2)
    (fun _ a => AE.of_sep (u.fine _ a))
  intro A a _ s k
  by_contra no
  have e := Boundary.diag m hx u (p := fun x i => x ∉ ev A i)
    (by unfold Pred₂; model) fun x b =>
      AE.other (fun t => no ⟨x,b,t⟩) m u.measure (by have := m.trans _ hx b; model)
  obtain ⟨i,b,⟨x,t⟩,c⟩ := (k.and u.measure e).get u.measure
  exact c x (s i b t) t

theorem R.self (m : ModelsZF D) (hx : X ∈ D) (u : FineMeasure D X U) :
    R D (CountableIn D X) U X := ⟨_,identity m hx u⟩

end
end UniversalDet.Intrinsic
