import Boundary.Square
import Comparison.Mitchell

/-! For a pair on an ordinal, a single internal comparison decides a
Ketonen direction. The normal-measure conclusion does not need a global
comparison principle or a determinacy hypothesis. -/
namespace UniversalDet.Expanded.Strict
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary
variable {D I U V Q P : Z}

/-- If the second coordinate is smaller almost everywhere, the row
graph itself supplies the internal Ketonen sequence. -/
theorem below (m : ModelsZF D) (ord : I.IsOrdinal)
    (u : IsMeasure D I U) (v : IsMeasure D I V)
    (c : Coupling D I I U V Q P)
    (h : AE U fun i => AE (ev Q i) fun j => j ∈ i) : Ketonen D I V U := by
  refine ⟨Q,c.row.1,c.row.2,?_⟩
  intro A ha
  have ht : test I (measures D I) Q A ∈ powers D I :=
    mem_powers.mpr ⟨test_internal m (dom u) (measures_internal m (dom u))
      c.row.1 (mem_powers.mp ha).1,sep_subset⟩
  refine (c.limit m u v ha).symm.trans (Iff.trans (AE.by_agreement u ?_)
    ⟨fun t => t.to_mem u ht,AE.of_mem⟩)
  apply h.mono u
  intro i hi t
  rw [test_iff c.row.2 (entry c.row.2 hi)]
  have q := c.row.atIndex hi
  have small : i ∈ ev Q i := t.to_mem q (mem_powers.mpr
    ⟨m.trans _ (dom u) hi,ord.subset_of_mem hi⟩)
  exact ⟨fun a => q.inter _ a _ small,
    fun b => q.upward _ b _ ha fun _ k => (mem_inter.mp k).1⟩

/-- With neither strict direction, the coupling is concentrated on
the diagonal, so its two marginal measures agree. -/
theorem diagonal (m : ModelsZF D) (ord : I.IsOrdinal)
    (u : IsMeasure D I U) (v : IsMeasure D I V)
    (c : Coupling D I I U V Q P)
    (a : ¬ AE U fun i => AE (ev Q i) fun j => j ∈ i)
    (b : ¬ AE U fun i => AE (ev Q i) fun j => i ∈ j) : U = V := by
  have hq := c.row.1
  have t := AE.other a m u (by model)
  have r := AE.other b m u (by model)
  apply agree m u v
  intro A ha
  apply (c.limit m u v (u.onAlgebra ha)).mp
  apply ((t.and u r).and u (AE.of_mem ha)).mono u
  rintro i hi ⟨⟨k,l⟩,e⟩
  have inside := m.trans _ (dom u) hi
  have q := c.row.atIndex hi
  have x := AE.other k m q (by model)
  have y := AE.other l m q (by model)
  apply AE.to_mem _ q (u.onAlgebra ha)
  apply (x.and q y).mono q
  rintro j hj ⟨k',l'⟩
  exact ((ord.mem hi).mem_trichotomous (ord.mem hj)).elim (fun z => (l' z).elim)
    (fun z => (z.resolve_right k') ▸ e)

/-- The product test on an ordinal suffices to compare any two
distinct measures in the strict Ketonen order. -/
theorem ketonen (m : ModelsZF D) (ord : I.IsOrdinal)
    (u : IsMeasure D I U) (v : IsMeasure D I V) (ne : U ≠ V)
    (p : ProductTest D I I U V) : Ketonen D I U V ∨ Ketonen D I V U := by
  obtain ⟨Q,P,c⟩ := p
  by_cases a : AE U fun i => AE (ev Q i) fun j => j ∈ i
  · exact .inr (below m ord u v c a)
  by_cases b : AE U fun i => AE (ev Q i) fun j => i ∈ j
  · have t := (c.flip m u v (E := fun i j => i ∈ j) (by unfold Pred₂; model)).mp b
    exact .inl (below m ord v u (c.symm m u v) t)
  exact (ne (diagonal m ord u v c a b)).elim

/-- A literal comparison of distinct normal measures forces a
strict Mitchell direction, already in ZF. -/
theorem direction (m : ModelsZF D) (ord : I.IsOrdinal)
    (u : OrdNormal D I U) (v : OrdNormal D I V) (ne : U ≠ V)
    (s : Boundary.Square D I I U V) : Mitchell D I U V ∨ Mitchell D I V U := by
  have a := u.toIsMeasure
  have b := v.toIsMeasure
  have p := (square_iff m a b).mp s
  exact (ketonen m ord a b ne p).imp
    (fun t => t.mitchell m (dom a) ord a v)
    (fun t => t.mitchell m (dom b) ord b u)

/-- The two strict directions cannot hold simultaneously. -/
theorem exclusive (m : ModelsZF D) (ord : I.IsOrdinal)
    (u : OrdNormal D I U) (v : OrdNormal D I V) (ne : U ≠ V)
    (s : Boundary.Square D I I U V) :
    (Mitchell D I U V ∧ ¬ Mitchell D I V U) ∨ (Mitchell D I V U ∧ ¬ Mitchell D I U V) := by
  have hi := dom u.toIsMeasure
  have bad (x : Mitchell D I U V) (y : Mitchell D I V U) : False :=
    no_reduction m ord u.toIsMeasure ((x.reduces m hi u.toIsMeasure v).trans m hi ord
      (y.reduces m hi v.toIsMeasure u))
  exact (direction m ord u v ne s).imp (fun x => ⟨x,bad x⟩) (fun y => ⟨y,fun x => bad x y⟩)

end
end UniversalDet.Expanded.Strict
