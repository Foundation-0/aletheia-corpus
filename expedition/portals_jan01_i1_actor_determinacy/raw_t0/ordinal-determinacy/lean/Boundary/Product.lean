import Boundary.Push
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {Q P : Z}

/-- The measure at i is read from one graph in D. The support is fixed
in the product criterion. -/
def Family (D I J Q : Z) := Q ∈ D ∧ IsFunc I (measures D J) Q

theorem Family.atIndex (q : Family D I J Q) (hi : i ∈ I) :
    IsMeasure D J (ev Q i) := measures_iff.mp (value q.2 hi)

theorem family_graph (m : ModelsZF D) (hi : I ∈ D) {f : Z → Z} (hf : Fn D f)
    (h : ∀ i ∈ I, IsMeasure D J (f i)) : Family D I J (graphOn I f) :=
  ⟨graph_mem m hi hf,graph_fn fun i a => measures_iff.mpr (h i a)⟩

def Law (U Q V P : Z) (E : Z → Z → Prop) :=
  (AE U fun i => AE (ev Q i) fun j => E i j) ↔
    AE V fun j => AE (ev P j) fun i => E i j

structure Coupling (D I J U V Q P : Z) : Prop where
  row : Family D I J Q
  col : Family D J I P
  tests : ∀ E ∈ powers D (prod I J), Law U Q V P (fun i j => pair i j ∈ E)

def ProductTest (D I J U V : Z) := ∃ Q P, Coupling D I J U V Q P
def Commute (D I J U V : Z) :=
  ∀ E ∈ powers D (prod I J),
    (AE U fun i => AE V fun j => pair i j ∈ E) ↔
    (AE V fun j => AE U fun i => pair i j ∈ E)

def Pred₂ (D : Z) (p : Z → Z → Prop) :=
  Rel D (fun v : Option Unit → Z => p (v (some ())) (v none))

theorem Pred₂.use {α : Type} {p : Z → Z → Prop} {a b : α} (h : Pred₂ D p) :
    Rel D (fun v => p (v a) (v b)) := Rel.lift h (Option.elim · b (fun _ => a))

theorem Coupling.flip (c : Coupling D I J U V Q P) (m : ModelsZF D)
    (u : IsMeasure D I U) (v : IsMeasure D J V) {E : Z → Z → Prop}
    (h : Pred₂ D E) : Law U Q V P E := by
  let R := filterPairs (prod I J) E
  have old : R ∈ D := by
    have t : R = (prod I J).sep (fun z => ∃ x ∈ D, ∃ y ∈ D, z = pair x y ∧ E x y) := by
      ext z
      unfold R
      rw [filterPairs,mem_sep,mem_sep]
      apply and_congr_right
      intro a
      exact ⟨by rintro ⟨x,y,rfl,b⟩; exact ⟨_,m.trans _ (dom u) (pair_mem_prod.mp a).1,
        _,m.trans _ (dom v) (pair_mem_prod.mp a).2,rfl,b⟩,fun ⟨_,_,_,_,e,k⟩ => ⟨_,_,e,k⟩⟩
    rw [t]
    apply Rel.sep m (m.product (dom u) (dom v))
    apply Rel.ex
    apply Rel.ex
    exact Rel.conj (by model) h.use
  have test := c.tests R (mem_powers.mpr ⟨old,sep_subset⟩)
  have eq (i : Z) (a : i ∈ I) (j : Z) (b : j ∈ J) : pair i j ∈ R ↔ E i j :=
    pair_filterPairs.trans (and_iff_right (pair_mem_prod.mpr ⟨a,b⟩))
  exact (AE.congr u fun i a => AE.congr (c.row.atIndex a) fun j b => (eq i a j b).symm).trans
    (Iff.trans test (AE.congr v fun j b => AE.congr (c.col.atIndex b) fun i a => eq i a j b))

theorem Coupling.symm (c : Coupling D I J U V Q P) (m : ModelsZF D)
    (u : IsMeasure D I U) (v : IsMeasure D J V) : Coupling D J I V U P Q := by
  refine ⟨c.col,c.row,?_⟩
  intro E a
  have b := (mem_powers.mp a).1
  exact Iff.symm (c.flip m u v (E := fun i j => pair j i ∈ E) (by unfold Pred₂; model))

theorem Coupling.marginal (c : Coupling D I J U V Q P) (m : ModelsZF D)
    (u : IsMeasure D I U) (v : IsMeasure D J V) {p : Z → Prop} (h : Pred D p) :
    (AE U fun i => AE (ev Q i) p) ↔ AE V p :=
  Iff.trans (c.flip m u v (E := fun _ j => p j) (Rel.lift h fun _ => none))
    (AE.congr v fun _ b => AE.const (c.col.atIndex b))

theorem Coupling.limit (c : Coupling D I J U V Q P) (m : ModelsZF D)
    (u : IsMeasure D I U) (v : IsMeasure D J V) (a : A ∈ powers D J) :
    (AE U fun i => A ∈ ev Q i) ↔ A ∈ V := by
  have b := (mem_powers.mp a).1
  exact (AE.congr u fun _ k => ⟨AE.of_mem,fun h => h.to_mem (c.row.atIndex k) a⟩).trans
    ((c.marginal m u v (p := fun j => j ∈ A) (by model)).trans
      ⟨fun h => h.to_mem v a,AE.of_mem⟩)

theorem commute_test (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (h : Commute D I J U V) : ProductTest D I J U V := by
  have a := u.internal
  have b := v.internal
  refine ⟨_,_,family_graph m (dom u) (f := fun _ => V) (by model) (fun _ _ => v),
    family_graph m (dom v) (f := fun _ => U) (by model) (fun _ _ => u),?_⟩
  intro E t
  unfold Law
  refine Iff.trans (AE.congr u ?_) ((h E t).trans (AE.congr v ?_))
  · intro i k
    rw [ev_graph k]
  · intro j k
    rw [ev_graph k]

theorem principal_commutes (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (h : Principal D I U) : Commute D I J U V := by
  obtain ⟨i,a,rfl⟩ := h
  intro E _
  rw [point_event m (dom u) a]
  exact AE.congr v fun j _ => (point_event (p := fun i => pair i j ∈ E) m (dom u) a).symm


end
end UniversalDet.Boundary

