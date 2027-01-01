import Boundary.Sum
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


variable {Q P : Z}

theorem Step.project (S : Step D I U) (m : ModelsZF D) :
    ∃ p : Unary D, Projects D I S.support U S.sum p.val ∧
      ∀ a : Unary D, S.Represents a.lift (pre a p.code) := by
  obtain ⟨p,r⟩ := S.pack m (Pt.fst D)
  have t (z : Z) (h : z ∈ S.support) : p z ∈ I := by
    obtain ⟨i,b,x,k,rfl⟩ := (mem_sep.mp h).2
    exact (show i = p (pair i x) from r _ b _ k) ▸ b
  have u := S.base
  have v := S.sum_measure m
  refine ⟨p,⟨p.graph m (dom v),t,?_⟩,fun a i hi x hx => congrArg a.val (r i hi x hx)⟩
  symm
  apply agree m u (push_measure m v (dom u) p.code (.of_all v t))
  intro A h
  have a := (u.parts h).1
  apply (push_iff (u.onAlgebra h)).mpr
  apply (S.sum_event m (p := fun z => p z ∈ A) (p.code.mem (Tm.const a))).mpr
  apply (AE.of_mem h).mono u
  intro i hi b
  exact .of_all (S.fiber _ hi) fun x hx => by
    change p (pair i x) ∈ A
    rw [← show i = p (pair i x) from r _ hi _ hx]
    exact b

theorem rect_support (m : ModelsZF D) (u : IsMeasure D I U) (hj : J ∈ D)
    (q : Family D I J Q) : (rect m u hj q).support = prod I J := by
  ext z
  constructor
  · intro h
    obtain ⟨i,a,x,b,rfl⟩ := (mem_sep.mp h).2
    change x ∈ ev (graphOn I (fun _ => J)) i at b
    rw [ev_graph a] at b
    exact pair_mem_prod.mpr ⟨a,b⟩
  · intro h
    obtain ⟨i,a,x,b,rfl⟩ := mem_prod.mp h
    apply (rect m u hj q).in_support a
    change x ∈ ev (graphOn I (fun _ => J)) i
    rwa [ev_graph a]

theorem common_measure (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (c : Coupling D I J U V Q P) :
    let M := (rect m u (dom v) c.row).sum
    IsMeasure D (prod I J) M ∧ ∀ A ∈ powers D (prod I J),
      (A ∈ M ↔ AE U fun i => AE (ev Q i) fun j => pair i j ∈ A) ∧
      (A ∈ M ↔ AE V fun j => AE (ev P j) fun i => pair i j ∈ A) := by
  let S := rect m u (dom v) c.row
  have e : S.support = prod I J := rect_support m u (dom v) c.row
  refine ⟨e ▸ S.sum_measure m,fun A h => ?_⟩
  have k := S.sum_iff (A := A) (by rwa [e])
  exact ⟨k,k.trans (c.tests A h)⟩

theorem only_graph (m : ModelsZF D) (hx : X ∈ D) (hy : Y ∈ D) (le : X ⊆ Y)
    (u : FineMeasure D X U) (v : FineMeasure D Y V)
    (c : Coupling D (CountableIn D X) (CountableIn D Y) U V Q P) :
    (rect m u.measure (dom v.measure) c.row).sum =
      push D (prod (CountableIn D X) (CountableIn D Y)) V (fun t => pair (t ∩ X) t) := by
  obtain ⟨r,k⟩ := common_measure m u.measure v.measure c
  have h := split_of_coupling m hx hy le u v c
  apply agree m r (push_measure m v.measure (dom r) (by model)
    (.of_all v.measure fun _ a => pair_mem_prod.mpr ⟨trace_small m hx a,a⟩))
  intro A a
  have b := (r.parts a).1
  have p : Fn D (fun t => t ∩ X) := by model
  exact (push_iff (r.onAlgebra a)).mpr ((graph_law m u.measure v.measure p h
    (E := fun s t => pair s t ∈ A) (by model)).mp ((k _ (r.onAlgebra a)).1.mp a))


end
end UniversalDet.Boundary

