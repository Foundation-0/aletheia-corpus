import Intrinsic.Two
import Intrinsic.Reverse
import Intrinsic.Selectors

/-! Literal graph and section formulations of the tests. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

local notation "C" => CountableIn

theorem event_iff (m : ModelsZF D) (u : IsMeasure D I U) {p : Z → Prop} (d : Pred D p) :
    AE U p ↔ I.sep p ∈ U := ⟨fun a => a.closed m u d,AE.of_sep⟩

theorem literal_hit (m : ModelsZF D) (u : IsMeasure D I U) (hy : Y ∈ D) :
    R D I U Y ↔ ∃ F ∈ D, IsFunc I (powers D Y) F ∧
      (∀ y ∈ Y, I.sep (fun i => y ∈ ev F i) ∈ U) ∧
      ∀ A ∈ D, IsFunc I (powers D Y) A → (∀ i ∈ I, ev A i ⊆ ev F i) →
        I.sep (fun i => (ev A i).Nonempty) ∈ U → ∃ y ∈ Y, I.sep (fun i => y ∈ ev A i) ∈ U := by
  constructor
  · rintro ⟨F,w⟩
    have hf := w.internal
    refine ⟨_,hf,w.fn,fun y a => (w.cover y a).closed m u (by have := m.trans _ hy a; model),?_⟩
    intro A ha f s k
    obtain ⟨y,a,l⟩ := w.hit _ ha f s (AE.of_sep k)
    exact ⟨_,a,l.closed m u (by have := m.trans _ hy a; model)⟩
  rintro ⟨F,hf,f,c,h⟩
  refine ⟨_,hf,f,fun _ a => AE.of_sep (c _ a),?_⟩
  intro A ha g s k
  have q : Pred D (fun i => (ev A i).Nonempty) := by
    have e : (fun i => (ev A i).Nonempty) = (fun i => ∃ y ∈ ev A i, y = y) := by
      funext i
      exact propext ⟨fun ⟨y,a⟩ => ⟨_,a,rfl⟩,fun ⟨y,a,_⟩ => ⟨_,a⟩⟩
    rw [e]
    model
  obtain ⟨y,b,l⟩ := h _ ha g s (k.closed m u q)
  exact ⟨_,b,AE.of_sep l⟩

theorem empty_witness (m : ModelsZF D) (u : IsMeasure D I U) :
    Witness D I U ∅ (graphOn I fun _ => ∅) := by
  have e := m.empty
  exact ⟨graph_mem m (dom u) (by model),
    graph_fn fun _ _ => mem_powers.mpr ⟨e,fun _ a => a⟩,
    fun _ a => (notMem_empty _ a).elim,fixedHit_empty u⟩

theorem intersection_witness (m : ModelsZF D) (hx : X ∈ D) (hy : Y ∈ D)
    (s : X ⊆ Y) (v : FineMeasure D Y V) :
    Witness D (C D Y) V X (graphOn (C D Y) fun t => t ∩ X) := by
  have eq : (graphOn (C D Y) fun t => ev (graphOn (C D Y) id) t ∩ X) =
      graphOn (C D Y) fun t => t ∩ X := by
    ext z
    rw [mem_graphOn,mem_graphOn]
    exact exists_congr fun t => and_congr_right fun a => by rw [ev_graph a]; rfl
  exact eq ▸ (identity m hy v).subset m v.measure hx s

theorem inclusion_rows (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D I U) (hy : Y ∈ D) (w : Witness D I U Y F) :
    ∃ H Q, IsMeasure D (prod I (C D Y)) H ∧
      (∀ i ∈ I, ev Q i = push D (C D Y) (quasi D (ev F i)) id) ∧
      Rows D I (C D Y) U H Q ∧ Second D I (C D Y) H (quasi D Y) ∧
      JointDiag D I (C D Y) H Y := by
  obtain ⟨H,Q,h,q,r,s,j⟩ := row_build m dc ta u hy w
  refine ⟨_,_,h,?_,r,s,j⟩
  intro i a
  have v := (quasi_ultra m dc ta (w.parts a).1).measure
  have b := q.1.atIndex a
  have l : AE (quasi D (ev F i)) fun t => t ∈ C D Y :=
    AE.of_all v fun _ k => small_mono k (w.parts a).2
  apply agree m b (push_measure m v (countable_in m hy) (f := id) (Tm.var ()) l)
  intro A k
  have e := b.onAlgebra k
  have d := (mem_powers.mp e).1
  exact (push_iff e).mpr ((q.2 i a (fun t => t ∈ A) (by model)).mp (AE.of_mem k))

theorem reverse_sections (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (wo : Wellorderable D I) (hy : Y ∈ D)
    (h : IsMeasure D (prod I (C D Y)) H)
    (snd : Second D I (C D Y) H (quasi D Y)) (diag : JointDiag D I (C D Y) H Y) :
    ∃ P ∈ D, IsFunc (C D Y) (measures D I) P ∧
      ∀ E ∈ powers D (prod I (C D Y)), E ∈ H ↔
        (C D Y).sep (fun t => I.sep (fun i => pair i t ∈ E) ∈ ev P t) ∈ quasi D Y := by
  obtain ⟨P,p,a⟩ := reversecolumns m dc ta hi wo hy h snd diag
  have d := p.1
  have v := (quasi_ultra m dc ta hy).measure
  refine ⟨P,d,p.2,?_⟩
  intro E k
  have he := (mem_powers.mp k).1
  refine (a E k).trans ((AE.congr v ?_).trans (event_iff m v (by model)))
  intro t b
  have ht := m.trans _ (dom v) b
  exact event_iff m (p.atIndex b) (by model)


end
end UniversalDet.Intrinsic
