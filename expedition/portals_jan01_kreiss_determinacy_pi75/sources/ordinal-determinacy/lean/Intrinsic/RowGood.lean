import Intrinsic.RowFamily

/-! The fixed-hit hypothesis gives joint normality of the sum.
All unsuccessful sections form one graph, with no selection in a fiber. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

theorem row_good (m : ModelsZF D) (u : IsMeasure D I U)
    (w : Witness D I U Y F) (rows : Rows D I J U H Q)
    (h : IsMeasure D (prod I J) H) (e : E ∈ D) (fn : IsFunc Y H E) :
    AE U fun i => ∀ y ∈ ev F i, AE (ev Q i) fun t => pair i t ∈ ev E y := by
  have hi := dom u
  have hf := w.internal
  have hq := rows.1.1
  let bad := fun i => (ev F i).sep (fun y => ¬ AE (ev Q i) fun t => pair i t ∈ ev E y)
  have code : Fn D bad := by unfold bad; model
  have sub (i) : bad i ⊆ ev F i := sep_subset
  have b : IsFunc I (powers D Y) (graphOn I bad) :=
    graph_fn fun i a => mem_powers.mpr ⟨code.val (m.trans _ hi a),
      fun _ k => (mem_powers.mp (value w.fn a)).2 (sub i k)⟩
  have no : ¬ AE U fun i => ∃ y ∈ bad i, y = y := by
    intro a
    have ne : AE U fun i => (ev (graphOn I bad) i).Nonempty := by
      apply a.mono u
      intro i k l
      rw [ev_graph k]
      obtain ⟨y,s,_⟩ := l
      exact ⟨_,s⟩
    obtain ⟨y,d,j⟩ := w.hit _ (graph_mem m hi code) b (fun _ k => by
      rw [ev_graph k]; exact sub _) ne
    have r := (rows.2 _ (h.onAlgebra (value fn d))).mp (value fn d)
    obtain ⟨i,k,t,l⟩ := (j.and u r).get u
    rw [ev_graph k] at t
    exact (mem_sep.mp t).2 l
  apply (AE.other no m u (by model)).mono u
  intro i _ k y a
  by_contra t
  exact k ⟨y,mem_sep.mpr ⟨a,t⟩,rfl⟩

theorem rows_joint (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D I U) (hy : Y ∈ D) (w : Witness D I U Y F) (q : CanonRows D I Y F Q)
    (rows : Rows D I (CountableIn D Y) U H Q)
    (h : IsMeasure D (prod I (CountableIn D Y)) H) : JointDiag D I (CountableIn D Y) H Y := by
  intro E e fn
  apply (rows.2 _ (row_filter m (dom u) (countable_in m hy) (by unfold Pred₂; model))).mpr
  apply (row_good m u w rows h e fn).mono u
  intro i k good
  have hi := m.trans _ (dom u) k
  have l := (mem_powers.mp (value w.fn k)).1
  have v := quasi_ultra m dc ta l
  have t : AE (quasi D (ev F i)) fun s => ∀ y ∈ s, pair i s ∈ ev E y :=
    diag m l v (p := fun y s => pair i s ∈ ev E y) (by unfold Pred₂; model)
      (fun y a => (q.2 _ k _ (by have := m.trans _ l a; model)).mp (good _ a))
  exact ((q.2 _ k _ (by model)).mpr t).mono (q.1.atIndex k)
    fun _ b d => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,b⟩,d⟩

end
end UniversalDet.Intrinsic

