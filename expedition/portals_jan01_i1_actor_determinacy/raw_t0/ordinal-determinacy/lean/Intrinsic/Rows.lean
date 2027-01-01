import Intrinsic.RowMarginal

/-! Recover a witness using only the second marginal, the full diagonal,
and the given rows. In particular both directions of the row lemma
use graphs internal to D. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

theorem witness_of_rows (m : ModelsZF D) (u : IsMeasure D I U)
    (hy : Y ∈ D) (v : FineMeasure D Y V)
    (h : IsMeasure D (prod I (CountableIn D Y)) H)
    (rows : Rows D I (CountableIn D Y) U H Q)
    (r : Second D I (CountableIn D Y) H V) (d : JointDiag D I (CountableIn D Y) H Y) :
    Witness D I U Y (graphOn I (seen Y Q)) := by
  have hi := dom u
  have hj := dom v.measure
  have q := rows.1.1
  have code : Fn D (seen Y Q) := by unfold seen; model
  refine ⟨graph_mem m hi code,graph_fn (fun i a =>
    mem_powers.mpr ⟨code.val (m.trans _ hi a),sep_subset⟩),?_,?_⟩
  · intro y a
    have b := v.fine y a
    have test := (rows.marginal m u r (v.measure.onAlgebra b)).mpr b
    apply test.mono u
    intro i k l
    rw [ev_graph k]
    exact mem_sep.mpr ⟨a,l.mono (rows.1.atIndex k) fun _ _ t => (mem_sep.mp t).2⟩
  intro A ha _ sub big
  by_contra no
  let miss := fun y => I.sep fun i => ¬ y ∈ ev A i
  let f := fun y => prod (miss y) (CountableIn D Y)
  have old : Fn D f := by unfold f miss; model
  have fn : IsFunc Y H (graphOn Y f) := by
    apply graph_fn
    intro y a
    have k := m.trans _ hy a
    have b : ¬ AE U (fun i => y ∈ ev A i) := fun e => no ⟨_,a,e⟩
    have p : miss y ∈ U := (AE.other b m u (by model)).closed m u (by model)
    exact (rows.first m u hj _ (u.onAlgebra p)).mpr p
  have z := d _ (graph_mem m hy old) fn
  have good := (rows.2 _ (h.onAlgebra z)).mp z
  obtain ⟨i,k,⟨y,a⟩,c⟩ := (big.and u good).get u
  have e := sub i k a
  rw [ev_graph k] at e
  obtain ⟨b,l⟩ := mem_sep.mp e
  have w := rows.1.atIndex k
  obtain ⟨_,_,t,p⟩ := (l.and w c).get w
  have j := (pair_filterPairs.mp p).2 y t
  rw [ev_graph b] at j
  exact (mem_sep.mp (pair_mem_prod.mp j).1).2 a

theorem rowlaw_forward (m : ModelsZF D) (u : IsMeasure D I U)
    (hy : Y ∈ D) (v : FineMeasure D Y V)
    (h : IsMeasure D (prod I (CountableIn D Y)) H)
    (rows : Rows D I (CountableIn D Y) U H Q)
    (cols : Columns D I (CountableIn D Y) V H P) :
    JointDiag D I (CountableIn D Y) H Y ∧ R D I U Y := by
  have d := cols.jointDiag m (dom u) hy v h
  exact ⟨d,_,witness_of_rows m u hy v h rows (cols.second m v.measure (dom u)) d⟩

theorem hit_of_test (m : ModelsZF D) (u : IsMeasure D I U)
    (hy : Y ∈ D) (v : FineMeasure D Y V) (c : ProductTest D I (CountableIn D Y) U V) :
    R D I U Y := by
  obtain ⟨Q,P,k⟩ := c
  obtain ⟨h,t⟩ := common_measure m u v.measure k
  exact (rowlaw_forward m u hy v h ⟨k.row,fun E a => (t E a).1⟩
    ⟨k.col,fun E a => (t E a).2⟩).2

end
end UniversalDet.Intrinsic

