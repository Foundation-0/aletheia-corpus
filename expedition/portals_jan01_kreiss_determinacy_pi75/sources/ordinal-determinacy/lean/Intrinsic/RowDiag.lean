import Intrinsic.Basic

/-! Cylinder laws and the two diagonal tests on the whole joint measure. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

theorem row_filter (m : ModelsZF D) (hi : I ∈ D) (hj : J ∈ D)
    {p : Z → Z → Prop} (hp : Pred₂ D p) :
    filterPairs (prod I J) p ∈ powers D (prod I J) := by
  refine mem_powers.mpr ⟨?_,sep_subset⟩
  have t : filterPairs (prod I J) p =
      (prod I J).sep (fun z => ∃ x ∈ D, ∃ y ∈ D, z = pair x y ∧ p x y) := by
    ext z
    rw [filterPairs,mem_sep,mem_sep]
    apply and_congr_right
    intro a
    exact ⟨by rintro ⟨x,y,rfl,b⟩; exact ⟨_,m.trans _ hi (pair_mem_prod.mp a).1,
      _,m.trans _ hj (pair_mem_prod.mp a).2,rfl,b⟩,fun ⟨_,_,_,_,e,k⟩ => ⟨_,_,e,k⟩⟩
  rw [t]
  apply Rel.sep m (m.product hi hj)
  apply Rel.ex
  apply Rel.ex
  exact Rel.conj (by model) hp.use

theorem row_prod_left (m : ModelsZF D) (hj : J ∈ D) (a : A ∈ powers D I) :
    prod A J ∈ powers D (prod I J) := by
  obtain ⟨ha,sub⟩ := mem_powers.mp a
  refine mem_powers.mpr ⟨m.product ha hj,?_⟩
  intro z b
  obtain ⟨_,k,_,l,rfl⟩ := mem_prod.mp b
  exact pair_mem_prod.mpr ⟨sub k,l⟩

theorem row_prod_right (m : ModelsZF D) (hi : I ∈ D) (a : A ∈ powers D J) :
    prod I A ∈ powers D (prod I J) := by
  obtain ⟨ha,sub⟩ := mem_powers.mp a
  refine mem_powers.mpr ⟨m.product hi ha,?_⟩
  intro z b
  obtain ⟨_,k,_,l,rfl⟩ := mem_prod.mp b
  exact pair_mem_prod.mpr ⟨k,sub l⟩

theorem Rows.first (rows : Rows D I J U H Q) (m : ModelsZF D) (u : IsMeasure D I U)
    (hj : J ∈ D) : First D I J H U := by
  intro A a
  apply (rows.2 _ (row_prod_left m hj a)).trans
  refine Iff.trans (b := AE U fun i => i ∈ A) ?_ ⟨fun h => h.to_mem u a,AE.of_mem⟩
  apply AE.congr u
  intro i hi
  have v := rows.1.atIndex hi
  exact (AE.congr v fun _ b => pair_mem_prod.trans (and_iff_left b)).trans (AE.const v)

theorem Columns.second (cols : Columns D I J V H P) (m : ModelsZF D)
    (v : IsMeasure D J V) (hi : I ∈ D) : Second D I J H V := by
  intro A a
  apply (cols.2 _ (row_prod_right m hi a)).trans
  refine Iff.trans (b := AE V fun t => t ∈ A) ?_ ⟨fun h => h.to_mem v a,AE.of_mem⟩
  apply AE.congr v
  intro t ht
  have u := cols.1.atIndex ht
  exact (AE.congr u fun _ b => pair_mem_prod.trans (and_iff_right b)).trans (AE.const u)

theorem Rows.firstDiag (rows : Rows D (CountableIn D X) J U H Q) (m : ModelsZF D)
    (hx : X ∈ D) (hj : J ∈ D) (u : FineMeasure D X U)
    (h : IsMeasure D (prod (CountableIn D X) J) H) : FirstDiag D (CountableIn D X) J H X := by
  intro E e fn
  have q := rows.1.1
  have d : AE U fun s => ∀ x ∈ s, AE (ev Q s) fun t => pair s t ∈ ev E x :=
    diag m hx u (p := fun x s => AE (ev Q s) fun t => pair s t ∈ ev E x)
      (by unfold Pred₂; model) (fun _ a =>
        (rows.2 _ (h.onAlgebra (value fn a))).mp (value fn a))
  apply (rows.2 _ (row_filter m (dom u.measure) hj (by unfold Pred₂; model))).mpr
  apply d.mono u.measure
  intro s hs good
  have l := (countable_parts hs).1
  have w := rows.1.atIndex hs
  exact (AE.count m w hs (P := fun x t => pair s t ∈ ev E x) (by model) good).mono w
    fun _ b r => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hs,b⟩,r⟩

theorem Columns.jointDiag (cols : Columns D I (CountableIn D Y) V H P) (m : ModelsZF D)
    (hi : I ∈ D) (hy : Y ∈ D) (v : FineMeasure D Y V)
    (h : IsMeasure D (prod I (CountableIn D Y)) H) : JointDiag D I (CountableIn D Y) H Y := by
  intro E e fn
  have p := cols.1.1
  have d : AE V fun t => ∀ y ∈ t, AE (ev P t) fun i => pair i t ∈ ev E y :=
    diag m hy v (p := fun y t => AE (ev P t) fun i => pair i t ∈ ev E y)
      (by unfold Pred₂; model) (fun _ a =>
        (cols.2 _ (h.onAlgebra (value fn a))).mp (value fn a))
  apply (cols.2 _ (row_filter m hi (dom v.measure) (by unfold Pred₂; model))).mpr
  apply d.mono v.measure
  intro t ht good
  have l := (countable_parts ht).1
  have w := cols.1.atIndex ht
  exact (AE.count m w ht (P := fun y i => pair i t ∈ ev E y) (by model) good).mono w
    fun _ b r => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,ht⟩,r⟩

end
end UniversalDet.Intrinsic

