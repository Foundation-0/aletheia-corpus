import Boundary.Product
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {Q P : Z}
local notation "C" => CountableIn

theorem diag (m : ModelsZF D) (hx : X ∈ D) (u : FineMeasure D X U)
    {p : Z → Z → Prop} (hp : Pred₂ D p) (h : ∀ x ∈ X, AE U (p x)) :
    AE U fun s => ∀ x ∈ s, p x s := by
  have k : Fn D (fun x => (C D X).sep (p x)) :=
    Tm.sep (P := fun v x => p (v ()) x) m (Tm.const (dom u.measure)) hp
  have a := graph_mem (q := fun x => (C D X).sep (p x)) m hx k
  have t := u.normal _ a (graph_fn (fun x b =>
    (h x b).to_sep u.measure (k.val (m.trans _ hx b))))
  apply AE.of_sep (I := C D X) (p := fun s => ∀ x ∈ s, p x s)
  have e : diagonal D X U (graphOn X (fun x => (C D X).sep (p x))) =
      (C D X).sep (fun s => ∀ x ∈ s, p x s) := by
    ext s
    rw [diagonal,mem_sep,mem_sep]
    apply and_congr_right
    intro hs
    constructor
    · intro l x b
      obtain ⟨A,_,g,j⟩ := l x b
      rw [(pair_graphOn.mp g).2] at j
      exact (mem_sep.mp j).2
    · intro l x b
      have z := (countable_parts hs).2 b
      exact ⟨_,(h x z).to_sep u.measure (k.val (m.trans _ hx z)),
        pair_graphOn.mpr ⟨z,rfl⟩,mem_sep.mpr ⟨hs,l x b⟩⟩
  rwa [← e]

theorem incl (m : ModelsZF D) (hx : X ∈ D) (hy : Y ∈ D) (u : FineMeasure D X U)
    (v : FineMeasure D Y V) (c : Coupling D (C D X) (C D Y) U V Q P) :
    AE U fun s => AE (ev Q s) fun t => ∀ x ∈ s, x ∈ Y → x ∈ t := by
  have hq := c.row.1
  have d : AE U (fun s => ∀ x ∈ s, AE (ev Q s) fun t => x ∈ Y → x ∈ t) := by
    refine diag m hx u (p := fun x s => AE (ev Q s) fun t => x ∈ Y → x ∈ t)
      (by unfold Pred₂; model) ?_
    intro x a
    have e := m.trans _ hx a
    apply (c.marginal m u.measure v.measure (p := fun t => x ∈ Y → x ∈ t) (by model)).mpr
    by_cases b : x ∈ Y
    · exact (AE.of_sep (v.fine x b)).mono v.measure fun _ _ k _ => k
    · exact .of_all v.measure fun _ _ k => (b k).elim
  exact d.mono u.measure fun s a h => AE.count m (c.row.atIndex a) a
    (P := fun x t => x ∈ Y → x ∈ t) (by model) h

theorem on_graph (m : ModelsZF D) (hx : X ∈ D) (hy : Y ∈ D) (le : X ⊆ Y)
    (u : FineMeasure D X U) (v : FineMeasure D Y V)
    (c : Coupling D (C D X) (C D Y) U V Q P) :
    AE U fun s => AE (ev Q s) fun t => s = t ∩ X := by
  have a := incl m hx hy u v c
  have b := Iff.mpr (c.flip m u.measure v.measure
    (E := fun s t => ∀ x ∈ t, x ∈ X → x ∈ s) (by unfold Pred₂; model))
    (incl m hy hx v u (c.symm m u.measure v.measure))
  refine (a.and u.measure b).mono u.measure fun s hs k => ?_
  have q := c.row.atIndex hs
  apply (k.1.and q k.2).mono q
  intro t _ w
  ext x
  rw [mem_inter]
  exact ⟨fun e => ⟨w.1 _ e (le ((countable_parts hs).2 e)),(countable_parts hs).2 e⟩,
    fun e => w.2 _ e.1 e.2⟩

def Split (D I J U V Q : Z) (p : Z → Z) :=
  Family D I J Q ∧ (AE U fun s => J.sep (fun t => s = p t) ∈ ev Q s) ∧
    ∀ B ∈ powers D J, (I.sep (fun s => B ∈ ev Q s) ∈ U ↔ B ∈ V)

def Disintegrates (D I J U V : Z) (p : Z → Z) := ∃ Q, Split D I J U V Q p

theorem split_of_coupling (m : ModelsZF D) (hx : X ∈ D) (hy : Y ∈ D) (le : X ⊆ Y)
    (u : FineMeasure D X U) (v : FineMeasure D Y V)
    (c : Coupling D (C D X) (C D Y) U V Q P) :
    Split D (C D X) (C D Y) U V Q (fun t => t ∩ X) := by
  refine ⟨c.row,?_,?_⟩
  · apply (on_graph m hx hy le u v c).mono u.measure
    intro s hs h
    have a := (countable_parts hs).1
    exact h.closed m (c.row.atIndex hs) (by model)
  · intro B b
    have hb := (mem_powers.mp b).1
    have hq := c.row.1
    exact Iff.trans ⟨AE.of_sep,fun h => h.closed m u.measure (by model)⟩
      (c.limit m u.measure v.measure b)

variable {p : Z → Z}

theorem graph_law (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (_hp : Fn D p) (k : Split D I J U V Q p) {E : Z → Z → Prop}
    (h : Pred D (fun t => E (p t) t)) :
    (AE U fun s => AE (ev Q s) fun t => E s t) ↔ AE V fun t => E (p t) t := by
  have a := Rel.sep (p := fun t => E (p t) t) m (dom v) h
  let B := J.sep (fun t => E (p t) t)
  have b : B ∈ powers D J := mem_powers.mpr ⟨a,sep_subset⟩
  have eq : AE U fun s => (AE (ev Q s) fun t => E s t) ↔ B ∈ ev Q s := by
    apply k.2.1.mono u
    intro s hs e
    have q := k.1.atIndex hs
    refine (AE.by_agreement (p := fun t => E s t) (q := fun t => t ∈ B) q ?_).trans
      ⟨fun z => z.to_mem q b,AE.of_mem⟩
    apply (AE.of_sep e).mono q
    intro t ht l
    rw [l]
    unfold B
    rw [mem_sep,and_iff_right ht]
  have hq := k.1.1
  have hb := (mem_powers.mp b).1
  have j := (k.2.2 B b).trans (show B ∈ V ↔ AE V (fun t => E (p t) t) from
    ⟨AE.of_sep,fun r => r.to_sep v a⟩)
  exact (AE.by_agreement u eq).trans (Iff.trans
    ⟨fun r => r.closed m u (by model),AE.of_sep⟩ j)

theorem test_of_split (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (hp : Fn D p) (maps : ∀ t ∈ J, p t ∈ I) (k : Split D I J U V Q p) :
    ProductTest D I J U V := by
  have hi := dom u
  have pow : powers D I ∈ D := m.power _ hi
  have h : Fn D (fun t => point D I (p t)) := by unfold point; model
  refine ⟨Q,_,k.1,family_graph m (dom v) h (fun t a => point_measure m hi (maps _ a)),?_⟩
  intro E e
  have a := (mem_powers.mp e).1
  refine Iff.trans (graph_law m u v hp k (E := fun s t => pair s t ∈ E) (by model))
    (AE.congr v ?_)
  intro t ht
  rw [ev_graph ht]
  exact (point_event (p := fun s => pair s t ∈ E) m hi (maps _ ht)).symm


end
end UniversalDet.Boundary

