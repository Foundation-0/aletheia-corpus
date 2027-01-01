import Intrinsic.RowGood

/-! Tests of the full diagonal on cylinders determine the marginal.
We record the marginal identity with the actual unextended canonical rows. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

theorem second_normal (m : ModelsZF D) (hi : I ∈ D) (hy : Y ∈ D)
    (h : IsMeasure D (prod I (CountableIn D Y)) H)
    (v : IsMeasure D (CountableIn D Y) V) (r : Second D I (CountableIn D Y) H V)
    (d : JointDiag D I (CountableIn D Y) H Y) : Normal D Y V := by
  intro E e fn
  let f := fun y => prod I (ev E y)
  have code : Fn D f := by unfold f; model
  have k : IsFunc Y H (graphOn Y f) := graph_fn fun _ a =>
    (r _ (v.onAlgebra (value fn a))).mpr (value fn a)
  have c := d _ (graph_mem m hy code) k
  have a : diagonal D Y V E ∈ powers D (CountableIn D Y) :=
    mem_powers.mpr ⟨diagonal_mem m hy v.internal e,sep_subset⟩
  apply (r _ a).mp
  apply h.upward _ c _ (row_prod_right m hi a)
  intro z l
  obtain ⟨i,b,t,g,rfl⟩ := mem_prod.mp (mem_sep.mp l).1
  have p := (pair_filterPairs.mp l).2
  refine pair_mem_prod.mpr ⟨b,mem_sep.mpr ⟨g,?_⟩⟩
  intro y hy'
  have ymem := (countable_parts g).2 hy'
  have test := p _ hy'
  rw [ev_graph ymem] at test
  exact ⟨_,value fn ymem,entry fn ymem,(pair_mem_prod.mp test).2⟩

theorem second_fine (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D I U) (hy : Y ∈ D) (w : Witness D I U Y F) (q : CanonRows D I Y F Q)
    (rows : Rows D I (CountableIn D Y) U H Q) (r : Second D I (CountableIn D Y) H V) :
    Fine D Y V := by
  intro y a
  have k := (quasi_ultra m dc ta hy)
  have b := k.measure.onAlgebra (k.fine _ a)
  have c := (mem_powers.mp b).1
  apply (rows.marginal m u r b).mp
  apply (w.cover y a).mono u
  intro i l t
  have v := quasi_ultra m dc ta (mem_powers.mp (value w.fn l)).1
  apply (q.2 i l _ (by model)).mpr
  exact (AE.of_mem (v.fine y t)).mono v.measure fun _ hs g =>
    mem_sep.mpr ⟨small_mono hs (mem_powers.mp (value w.fn l)).2,(mem_sep.mp g).2⟩

theorem row_build (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D I U) (hy : Y ∈ D) (w : Witness D I U Y F) :
    ∃ H Q, IsMeasure D (prod I (CountableIn D Y)) H ∧ CanonRows D I Y F Q ∧
      Rows D I (CountableIn D Y) U H Q ∧ Second D I (CountableIn D Y) H (quasi D Y) ∧
      JointDiag D I (CountableIn D Y) H Y := by
  obtain ⟨Q,q⟩ := supply_rows m dc ta (dom u) hy w
  obtain ⟨H,h,rows⟩ := row_sum m u (countable_in m hy) q.1
  obtain ⟨V,v,r⟩ := second_measure m (dom u) (countable_in m hy) h
  have d := rows_joint m dc ta u hy w q rows h
  have a : FineMeasure D Y V :=
    ⟨v,second_fine m dc ta u hy w q rows r,second_normal m (dom u) hy h v r d⟩
  exact ⟨_,_,h,q,rows,fine_eq_quasi m dc ta hy a ▸ r,d⟩

theorem rows_of_hit (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D I U) (hy : Y ∈ D) (h : R D I U Y) :
    ∃ H Q, IsMeasure D (prod I (CountableIn D Y)) H ∧ Rows D I (CountableIn D Y) U H Q ∧
    Second D I (CountableIn D Y) H (quasi D Y) ∧ JointDiag D I (CountableIn D Y) H Y := by
  obtain ⟨_,w⟩ := h
  obtain ⟨_,_,k,_,p,t⟩ := row_build m dc ta u hy w
  exact ⟨_,_,k,p,t⟩

theorem canonical_rows (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D I U) (hy : Y ∈ D) (h : Witness D I U Y F) :
    ∀ A ∈ powers D (CountableIn D Y),
      (AE U fun i => AE (quasi D (ev F i)) fun t => t ∈ A) ↔ A ∈ quasi D Y := by
  obtain ⟨_,_,_,q,rows,r,_⟩ := row_build m dc ta u hy h
  intro A a
  have k := (mem_powers.mp a).1
  exact (AE.congr u fun _ b => (q.2 _ b _ (by model)).symm).trans (rows.marginal m u r a)

theorem row_marginal (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D I U) (hy : Y ∈ D) (h : R D I U Y) :
    ∃ Q, Family D I (CountableIn D Y) Q ∧ ∀ A ∈ powers D (CountableIn D Y),
      (AE U fun i => A ∈ ev Q i) ↔ A ∈ quasi D Y := by
  obtain ⟨_,_,_,rows,r,_⟩ := rows_of_hit m dc ta u hy h
  exact ⟨_,rows.1,fun _ a => (AE.congr u fun _ k =>
    ⟨AE.of_mem,fun b => b.to_mem (rows.1.atIndex k) a⟩).trans (rows.marginal m u r a)⟩

end
end UniversalDet.Intrinsic

