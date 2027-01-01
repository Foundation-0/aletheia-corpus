import Integration.Sources

/-! Exact agreement between the two encodings of a comparison.
No use of determinacy, DC, or linearity. -/
namespace UniversalDet.Integration
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
variable {D I J U V X Y K W F G R i j : Z}

open TA.Square in
theorem section_test (m : ModelsZF D) (u : IsMeasure D I U)
    (h : TA.Square.Family D I F) (hr : R ∈ D) (a : Axis) :
    TA.Square.level a D I F R ∈ U ↔
      AE U (fun x => AE (ev F x) (fun y =>
        (match a with | .fst => pair x y | .snd => pair y x) ∈ R)) := by
  have outer := level_mem m (dom u) h hr a
  obtain ⟨_,s⟩ := section_rep m (dom u) hr a
  refine Iff.trans (show TA.Square.level a D I F R ∈ U ↔
    AE U (fun x => x ∈ TA.Square.level a D I F R) from
      ⟨AE.of_mem,fun k => k.to_mem u outer⟩) (AE.congr u ?_)
  intro x hx
  have inn := (mem_powers.mp (pair_mem_prod.mp (s.1.fn.1 (s.2 x hx))).2).1
  have w : IsMeasure D I (ev F x) := measures_iff.mp (value h.2 hx)
  have e := entry h.2 hx
  cases a with
  | fst => exact (row_iff h e).trans ⟨AE.of_sep,fun k => k.to_sep w inn⟩
  | snd => exact (column_iff h e).trans ⟨AE.of_sep,fun k => k.to_sep w inn⟩

theorem tests_iff (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (h : TA.Square.Family D I F) (k : TA.Square.Family D I G) :
    (∀ R ∈ powers D (prod I I), TA.Square.major D I F R ∈ U ↔ TA.Square.minor D I G R ∈ V)
      ↔ Coupling D I I U V F G := by
  have eq (R) (r : R ∈ powers D (prod I I)) :=
    iff_congr (section_test m u h (mem_powers.mp r).1 .fst)
      (section_test m v k (mem_powers.mp r).1 .snd)
  exact ⟨fun a => ⟨h,k,fun R r => (eq R r).mp (a _ r)⟩,
    fun c R r => (eq R r).mpr (c.tests R r)⟩

theorem comparisons_iff (m : ModelsZF D) :
    TA.Square.Comparisons D I ↔
      ∀ U V, IsMeasure D I U → IsMeasure D I V → Boundary.Square D I I U V := by
  constructor
  · intro c U V u v
    obtain ⟨F,G,h,k,e⟩ := c U V u v
    exact square_of_test m u v ⟨_,_,(tests_iff m u v h k).mp e⟩
  · intro c U V u v
    obtain ⟨F,G,e⟩ := (square_iff m u v).mp (c _ _ u v)
    exact ⟨_,_,e.row,e.col,(tests_iff m u v e.row e.col).mpr e⟩

/-- Build the product and both internal projections from the common
law itself. Countable completeness is the internal sum calculation. -/
theorem ua_at_iff (m : ModelsZF D) (hi : I ∈ D) :
    TA.Square.UAAt D I ↔
      ∀ U V, IsMeasure D I U → IsMeasure D I V → Boundary.Square D I I U V := by
  constructor
  · exact fun c => (comparisons_iff m).mp (TA.Square.to_comparisons m hi c)
  intro c U V u v
  obtain ⟨F,G,e⟩ := (square_iff m u v).mp (c _ _ u v)
  obtain ⟨p,h⟩ := common_measure m u v e
  have l := TA.Square.internal m hi u e.row p .fst (fun R hr =>
    (h R hr).1.trans (section_test m u e.row (mem_powers.mp hr).1 .fst).symm)
  have r := TA.Square.internal m hi v e.col p .snd (fun R hr =>
    (h R hr).2.trans (section_test m v e.col (mem_powers.mp hr).1 .snd).symm)
  exact ⟨_,_,_,p,l,r,TA.Square.commute m hi u v p l.embedding r.embedding⟩

theorem ordinal_iff (m : ModelsZF D) : TA.UA D ↔ Boundary.OrdinalUA D :=
  ⟨fun h I a o => (ua_at_iff m a).mp (h I a o),
   fun h I a o => (ua_at_iff m a).mpr (h I a o)⟩

theorem different_ordinals (m : ModelsZF D) (ua : OrdinalUA D)
    (oi : I.IsOrdinal) (oj : J.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D J V) :
    Boundary.Square D I J U V := by
  have extend {X : Z} (x : X ∈ D) (o : X.IsOrdinal) (s : I ⊆ X) (t : J ⊆ X) :
      ProductTest D I J U V :=
    retract_test m u v x s t ((square_iff m (enlarge_measure m u x s)
      (enlarge_measure m v x t)).mp (ua _ x o _ _ (enlarge_measure m u x s)
        (enlarge_measure m v x t)))
  apply square_of_test m u v
  rcases oi.mem_trichotomous oj with a|a|a
  · exact extend (dom v) oj (oj.subset_of_mem a) (fun _ h => h)
  · subst J
    exact extend (dom u) oi (fun _ h => h) (fun _ h => h)
  · exact extend (dom u) oi (fun _ h => h) (oi.subset_of_mem a)

end
end UniversalDet.Integration
