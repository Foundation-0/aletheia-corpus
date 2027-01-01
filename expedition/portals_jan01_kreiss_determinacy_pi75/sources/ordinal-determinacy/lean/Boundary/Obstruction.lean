import Boundary.Positions

namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {K L Q P : Z}

def ConstantOn (U : Z) (g : Z → Z) := ∃ y, AE U fun i => g i = y

def seen (Y Q i : Z) := Y.sep fun y => AE (ev Q i) fun s => y ∈ s

theorem seen_mem (m : ModelsZF D) (hi : I ∈ D) (hy : Y ∈ D) (hq : Q ∈ D) :
    graphOn I (seen Y Q) ∈ D := by
  apply graph_mem m
  · assumption
  unfold seen
  model

theorem seen_fine (m : ModelsZF D) (hy : Y ∈ D)
    (u : IsMeasure D I U) (v : FineMeasure D Y V)
    (c : Coupling D I (CountableIn D Y) U V Q P)
    (a : y ∈ Y) : AE U fun i => y ∈ seen Y Q i := by
  have e := m.trans _ hy a
  have h := (c.marginal m u v.measure (p := fun s => y ∈ s) (by model)).mpr
    (AE.of_sep (v.fine y a))
  exact h.mono u fun _ _ k => mem_sep.mpr ⟨a,k⟩

/-- The represented point has exactly the constant members. Functions
need not take values in Y outside a large set. -/
theorem seen_iff (m : ModelsZF D) (hy : Y ∈ D)
    (u : IsMeasure D I U) (v : FineMeasure D Y V)
    (c : Coupling D I (CountableIn D Y) U V Q P)
    {g : Z → Z} (hg : Fn D g) :
    (AE U fun i => g i ∈ seen Y Q i) ↔ ∃ y ∈ Y, AE U fun i => g i = y := by
  constructor
  · intro h
    by_contra! no
    have hp := c.col.1
    have d : AE V (fun s => ∀ y ∈ s, AE (ev P s) fun i => ¬ g i = y) := by
      refine diag m hy v (p := fun y s => AE (ev P s) fun i => ¬ g i = y)
        (by unfold Pred₂; model) ?_
      intro y a
      have e := m.trans _ hy a
      exact ((c.symm m u v.measure).marginal m v.measure u
        (p := fun i => ¬ g i = y) (by model)).mpr (AE.other (no _ a) m u (by model))
    have t : AE V fun s => AE (ev P s) fun i => ¬ g i ∈ s := by
      apply d.mono v.measure
      intro s hs k
      have r := c.col.atIndex hs
      exact (AE.count m r hs (P := fun y i => ¬ g i = y) (by model) k).mono r
        fun _ _ z l => z _ l rfl
    have l := Iff.mpr (c.flip m u v.measure (E := fun i s => ¬ g i ∈ s)
      (by unfold Pred₂; model)) t
    obtain ⟨_,a,b,k⟩ := (h.and u l).get u
    exact (AE.not_both (mem_sep.mp b).2 (c.row.atIndex a) k)
  · rintro ⟨y,a,k⟩
    exact (k.and u (seen_fine m hy u v c a)).mono u fun _ _ t => t.1.symm ▸ t.2

theorem seen_graph (m : ModelsZF D) (hy : Y ∈ D)
    (u : IsMeasure D I U) (v : FineMeasure D Y V)
    (c : Coupling D I (CountableIn D Y) U V Q P)
    {g : Z → Z} (hg : graphOn I g ∈ D) :
    (AE U fun i => g i ∈ seen Y Q i) ↔ ∃ y ∈ Y, AE U fun i => g i = y := by
  have e := seen_iff m hy u v c (g := ev (graphOn I g)) (by model)
  have z (y : Z) : (AE U fun i => ev (graphOn I g) i = y) ↔ AE U fun i => g i = y :=
    AE.congr u fun _ a => by rw [ev_graph a]
  simp_rw [z] at e
  exact Iff.trans (AE.congr u fun _ a => by rw [ev_graph a]) e

def bound (D I K : Z) := hart D (prod (powers D I) K)

theorem obstruction (m : ModelsZF D) (u : IsMeasure D I U)
    (hk : K ∈ D) (ok : K.IsOrdinal) {π : Z → Z} (hπ : graphOn I π ∈ D)
    (maps : ∀ i ∈ I, π i ∈ K) (nc : ¬ ConstantOn U π)
    (hl : L ∈ D) (ol : L.IsOrdinal) (high : bound D I K ⊆ L)
    (v : FineMeasure D L V) :
    ¬ ProductTest D I (CountableIn D L) U V := by
  rintro ⟨Q,P,c⟩
  have hi := dom u
  have hq := c.row.1
  let b := fun y : Z => I.sep (fun i => y ∈ seen L Q i)
  have hb : Fn D b := by unfold b seen; model
  have pos (y : Z) (a : y ∈ L) : b y ∈ U :=
    (seen_fine m hl u v c a).to_sep u (hb.val (m.trans _ hl a))
  obtain ⟨A,_,F,hf,k,r⟩ := repetition m hl ol hk ok (m.power _ hi) high hb
    (fun y a => u.onAlgebra (pos y a))
  have eq (i : Z) (a : i ∈ I) := mem_sep.mp (k _ (maps i a))
  obtain ⟨i,ii⟩ := u.domain
  have ha : A ∈ U := (eq i ii).2 ▸ pos _ (eq i ii).1
  let g := fun i => ev F (ev (graphOn I π) i)
  have t (i : Z) (a : i ∈ I) : g i = ev F (π i) := by unfold g; rw [ev_graph a]
  have h : AE U (fun i => g i ∈ seen L Q i) := by
    apply (AE.of_mem ha).mono u
    intro x a d
    rw [t _ a]
    have l : x ∈ b (ev F (π x)) := (eq x a).2.symm ▸ d
    exact (mem_sep.mp l).2
  obtain ⟨y,_,j⟩ := (seen_iff m hl u v c (g := g) (by unfold g; model)).mp h
  obtain ⟨i',a,e⟩ := j.get u
  refine nc ⟨π i',j.mono u fun w d z => r _ (maps _ d) _ (maps _ a) ?_⟩
  rw [← t _ d,← t _ a,z,e]

theorem ordinal_obstruction (m : ModelsZF D) (u : IsMeasure D I U) (o : I.IsOrdinal)
    (nc : ¬ Principal D I U) (hl : L ∈ D) (ol : L.IsOrdinal) (high : bound D I I ⊆ L)
    (v : FineMeasure D L V) : ¬ Internal D I (CountableIn D L) U V := by
  intro h
  have hi := dom u
  refine obstruction m u hi o (π := id) (graph_mem m hi (Tm.var ())) (fun _ a => a)
    ?_ hl ol high v (diagram_test m h)
  rintro ⟨i,a⟩
  obtain ⟨x,b,rfl⟩ := a.get u
  have k := m.trans _ hi b
  apply nc
  apply principal_of_singleton (i := x) m u
  refine AE.to_mem ?_ u ?_
  · exact a.mono u fun _ _ e => mem_singleton.mpr e
  · exact mem_powers.mpr ⟨by simpa using m.pair x k x k,fun _ e => (mem_singleton.mp e).symm ▸ b⟩


end
end UniversalDet.Boundary

