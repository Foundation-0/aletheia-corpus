import Ising.PaperI.ComplexAnalysis.Coverings.SpaceTop

/-!
# Stage C2b: the Riemann-surface structure of `lem:cover`

The charts of `CombRSSpaceTop.lean` are holomorphically compatible, so `combRS_Pt D` is a
one-dimensional complex manifold (`manuscript/ising_obstructions_combined.tex` l.2422, "produces a
Riemann surface `S`").

* `combRS_differentiableOn_transition` (locked, proved here from the locked chart identities of
  `CombRSSpaceTop.lean`): every transition map `e.symm.trans e'` between charts of the atlas is
  complex differentiable on its (open) source. Route: differentiability is local, and at a point
  `z` whose image `y = e⁻¹(z)` lies in `S°` the transition factors near `z` through the chart at
  `y` (`combRS_spaceMfd_differentiableAt_trans`). Into a chart of `S°`: from a chart of `S°` the
  transition is the identity (both charts are `π`, `combRS_chartAt_ptGood_eqOn`), from the chart
  at a branch point `(c, i)` it is `t ↦ c + tᵉ` (`combRS_proj_branchMap`). Out of a chart of
  `S°` into the chart at a branch point it is the inverse of the latter, differentiable because
  the derivative `e tᵉ⁻¹` is nonzero at `t ≠ 0` (`OpenPartialHomeomorph.hasDerivAt_symm`).
  If `y` is a branch point then both charts are the chart at `y` (the source of a chart of `S°`
  lies in `S°`, and a branch disc contains only its own branch point), and the transition is the
  identity on its source.
* `combRS_isManifold`: from the transition lemma by `isManifold_of_contDiffOn` and
  `DifferentiableOn.contDiffOn` (holomorphic implies analytic).
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

/-! ## Transition maps of open partial homeomorphisms into `ℂ` -/

section General

variable {X : Type} [TopologicalSpace X]

/-- A partial homeomorphism of `ℂ` that agrees on its source with a function `f` is complex
differentiable at every point of its source where `f` is. -/
theorem combRS_spaceMfd_differentiableAt_of_eqOn (T : OpenPartialHomeomorph ℂ ℂ) (f : ℂ → ℂ)
    (hT : ∀ w ∈ T.source, T w = f w) {z : ℂ} (hz : z ∈ T.source)
    (hf : DifferentiableAt ℂ f z) : DifferentiableAt ℂ T z :=
  hf.congr_of_eventuallyEq (Filter.mem_of_superset (T.open_source.mem_nhds hz) hT)

/-- Differentiability of a transition map is local and can be tested through an intermediate
chart `g` whose source contains the point: near `z`, `e' ∘ e⁻¹ = (e' ∘ g⁻¹) ∘ (g ∘ e⁻¹)`. -/
theorem combRS_spaceMfd_differentiableAt_trans (e e' g : OpenPartialHomeomorph X ℂ) {z : ℂ}
    (hz : z ∈ (e.symm.trans e').source) (hg : e.symm z ∈ g.source)
    (h1 : DifferentiableAt ℂ (e.symm.trans g) z)
    (h2 : DifferentiableAt ℂ (g.symm.trans e') (g (e.symm z))) :
    DifferentiableAt ℂ (e.symm.trans e') z := by
  have hc : DifferentiableAt ℂ ((g.symm.trans e') ∘ (e.symm.trans g)) z := h2.comp z h1
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
  have hzs : z ∈ (e.symm.trans g).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨hz.1, hg⟩
  refine hc.congr_of_eventuallyEq
    (Filter.mem_of_superset ((e.symm.trans g).open_source.mem_nhds hzs) fun w hw ↦ ?_)
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
  have hw2 : e.symm w ∈ g.source := hw.2
  show e' (e.symm w) = e' (g.symm (g (e.symm w)))
  rw [g.left_inv hw2]

end General

variable {n : ℕ} {a : Fin n → ℂ → ℂ} (D : combRS_PuiseuxData a)

/-! ## Points and charts -/

/-- Every point of `S` is a point of `S°` or a branch point. -/
theorem combRS_spaceMfd_cases (q : combRS_Pt D) :
    (∃ x, q = combRS_ptGood D x) ∨ ∃ b, q = combRS_ptBranch D b := by
  rcases (q : combRS_Good a ⊕ combRS_BranchIdx D) with x | b
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-- A point of `S°` is not a branch point. -/
theorem combRS_spaceMfd_ptGood_ne_ptBranch (x : combRS_Good a) (b : combRS_BranchIdx D) :
    combRS_ptGood D x ≠ combRS_ptBranch D b :=
  Sum.inl_ne_inr

/-- The branch parametrisation sends `t = 0` to the branch point. -/
theorem combRS_spaceMfd_branchMap_zero (b : combRS_BranchIdx D) (t : combRS_BranchDom D b)
    (ht : t.1 = 0) : combRS_branchMap D b t = combRS_ptBranch D b := by
  simp only [combRS_branchMap, ht, ↓reduceDIte]

/-- The branch parametrisation sends `t ≠ 0` into `S°`. -/
theorem combRS_spaceMfd_branchMap_ne_zero (b : combRS_BranchIdx D) (t : combRS_BranchDom D b)
    (ht : t.1 ≠ 0) : combRS_branchMap D b t ∈ Set.range (combRS_ptGood D) :=
  ⟨⟨((b.1 : ℂ) + t.1 ^ D.e b.1 b.2, D.φ b.1 b.2 t.1), D.mem_good b.1 b.1.2 b.2 t.1 ht t.2⟩,
    by simp only [combRS_branchMap, ht, ↓reduceDIte]⟩

/-- The source of the chart at a point of `S°` lies in `S°`. -/
theorem combRS_spaceMfd_source_ptGood (x : combRS_Good a) :
    (chartAt ℂ (combRS_ptGood D x)).source ⊆ Set.range (combRS_ptGood D) := by
  intro q hq
  have : Nonempty (combRS_Good a) := ⟨x⟩
  have h : q ∈ ((combRS_isOpenEmbedding_ptGood D).toOpenPartialHomeomorph _).symm.source := hq.1
  simpa using h

/-- At a branch point the inverse chart is the branch parametrisation. -/
theorem combRS_spaceMfd_symm_ptBranch (b : combRS_BranchIdx D) {t : ℂ}
    (ht : t ∈ (chartAt ℂ (combRS_ptBranch D b)).target) :
    ∃ h : ‖t‖ ^ D.e b.1 b.2 < D.rad b.1,
      (chartAt ℂ (combRS_ptBranch D b)).symm t = combRS_branchMap D b ⟨t, h⟩ := by
  have hs := (chartAt ℂ (combRS_ptBranch D b)).map_target ht
  rw [combRS_chartAt_ptBranch_source] at hs
  obtain ⟨s, hs⟩ := hs
  have h1 := (chartAt ℂ (combRS_ptBranch D b)).right_inv ht
  rw [← hs, combRS_chartAt_ptBranch_branchMap] at h1
  subst h1
  exact ⟨s.2, hs.symm⟩

/-- A chart whose source contains the branch point `b` is the chart at `b`. -/
theorem combRS_spaceMfd_eq_of_mem_source (q : combRS_Pt D) (b : combRS_BranchIdx D)
    (h : combRS_ptBranch D b ∈ (chartAt ℂ q).source) : q = combRS_ptBranch D b := by
  obtain ⟨x, rfl⟩ | ⟨b', rfl⟩ := combRS_spaceMfd_cases D q
  · obtain ⟨x1, hx1⟩ := combRS_spaceMfd_source_ptGood D x h
    exact absurd hx1 (combRS_spaceMfd_ptGood_ne_ptBranch D x1 b)
  · rw [combRS_chartAt_ptBranch_source] at h
    obtain ⟨t, ht⟩ := h
    by_cases h0 : t.1 = 0
    · rw [combRS_spaceMfd_branchMap_zero D b' t h0] at ht
      exact ht
    · obtain ⟨x1, hx1⟩ := combRS_spaceMfd_branchMap_ne_zero D b' t h0
      rw [← hx1] at ht
      exact absurd ht (combRS_spaceMfd_ptGood_ne_ptBranch D x1 b)

/-! ## The transition maps -/

/-- Between two charts at points of `S°` the transition is the identity on its source (both
charts are `π`). -/
theorem combRS_spaceMfd_good_good_apply (x x' : combRS_Good a) {w : ℂ}
    (hw : w ∈ ((chartAt ℂ (combRS_ptGood D x)).symm.trans
      (chartAt ℂ (combRS_ptGood D x'))).source) :
    ((chartAt ℂ (combRS_ptGood D x)).symm.trans (chartAt ℂ (combRS_ptGood D x'))) w = w := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    combRS_chartAt_ptGood_eqOn D x' _ hw.2,
    ← combRS_chartAt_ptGood_eqOn D x _ ((chartAt ℂ _).map_target hw.1),
    (chartAt ℂ _).right_inv hw.1]

/-- From the chart at a branch point `b = (c, i)` to a chart at a point of `S°` the transition is
`t ↦ c + tᵉ` on its source. -/
theorem combRS_spaceMfd_branch_good_apply (b : combRS_BranchIdx D) (x : combRS_Good a) {w : ℂ}
    (hw : w ∈ ((chartAt ℂ (combRS_ptBranch D b)).symm.trans
      (chartAt ℂ (combRS_ptGood D x))).source) :
    ((chartAt ℂ (combRS_ptBranch D b)).symm.trans (chartAt ℂ (combRS_ptGood D x))) w =
      (b.1 : ℂ) + w ^ D.e b.1 b.2 := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
  obtain ⟨h, hsymm⟩ := combRS_spaceMfd_symm_ptBranch D b hw.1
  have h2 : (chartAt ℂ (combRS_ptBranch D b)).symm w ∈ (chartAt ℂ (combRS_ptGood D x)).source :=
    hw.2
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    combRS_chartAt_ptGood_eqOn D x _ h2, hsymm, combRS_proj_branchMap]

/-- Every transition into a chart at a point of `S°` is differentiable on its source. -/
theorem combRS_spaceMfd_toGood (q : combRS_Pt D) (x : combRS_Good a) {z : ℂ}
    (hz : z ∈ ((chartAt ℂ q).symm.trans (chartAt ℂ (combRS_ptGood D x))).source) :
    DifferentiableAt ℂ ((chartAt ℂ q).symm.trans (chartAt ℂ (combRS_ptGood D x))) z := by
  obtain ⟨x0, rfl⟩ | ⟨b, rfl⟩ := combRS_spaceMfd_cases D q
  · exact combRS_spaceMfd_differentiableAt_of_eqOn _ id
      (fun w hw ↦ combRS_spaceMfd_good_good_apply D x0 x hw) hz differentiableAt_id
  · exact combRS_spaceMfd_differentiableAt_of_eqOn _ _
      (fun w hw ↦ combRS_spaceMfd_branch_good_apply D b x hw) hz
      ((differentiableAt_pow _).const_add _)

/-- Every transition out of a chart at a point of `S°` is differentiable on its source; into a
chart at a branch point it is a local inverse of `t ↦ c + tᵉ` at `t ≠ 0`. -/
theorem combRS_spaceMfd_fromGood (x : combRS_Good a) (q : combRS_Pt D) {z : ℂ}
    (hz : z ∈ ((chartAt ℂ (combRS_ptGood D x)).symm.trans (chartAt ℂ q)).source) :
    DifferentiableAt ℂ ((chartAt ℂ (combRS_ptGood D x)).symm.trans (chartAt ℂ q)) z := by
  obtain ⟨x', rfl⟩ | ⟨b, rfl⟩ := combRS_spaceMfd_cases D q
  · exact combRS_spaceMfd_differentiableAt_of_eqOn _ id
      (fun w hw ↦ combRS_spaceMfd_good_good_apply D x x' hw) hz differentiableAt_id
  have hfs : ((chartAt ℂ (combRS_ptBranch D b)).symm.trans (chartAt ℂ (combRS_ptGood D x))).symm
      = (chartAt ℂ (combRS_ptGood D x)).symm.trans (chartAt ℂ (combRS_ptBranch D b)) := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hzt : z ∈ ((chartAt ℂ (combRS_ptBranch D b)).symm.trans
      (chartAt ℂ (combRS_ptGood D x))).target := by
    rw [← OpenPartialHomeomorph.symm_source, hfs]
    exact hz
  have hsrc := OpenPartialHomeomorph.map_target _ hzt
  rw [hfs] at hsrc
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
  have hs0 : ((chartAt ℂ (combRS_ptGood D x)).symm.trans (chartAt ℂ (combRS_ptBranch D b))) z ≠
      0 := by
    obtain ⟨x1, hx1⟩ := combRS_spaceMfd_source_ptGood D x ((chartAt ℂ _).map_target hz.1)
    have h2 : (chartAt ℂ (combRS_ptGood D x)).symm z ∈ (chartAt ℂ (combRS_ptBranch D b)).source :=
      hz.2
    rw [combRS_chartAt_ptBranch_source] at h2
    obtain ⟨t, ht⟩ := h2
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← ht,
      combRS_chartAt_ptBranch_branchMap]
    intro h0
    have h3 := combRS_spaceMfd_branchMap_zero D b t h0
    rw [ht, ← hx1] at h3
    exact combRS_spaceMfd_ptGood_ne_ptBranch D x1 b h3
  have hd := ((hasDerivAt_pow (D.e b.1 b.2)
    (((chartAt ℂ (combRS_ptGood D x)).symm.trans (chartAt ℂ (combRS_ptBranch D b))) z)).const_add
      (b.1 : ℂ)).congr_of_eventuallyEq
    (Filter.mem_of_superset (OpenPartialHomeomorph.open_source _ |>.mem_nhds hsrc)
      fun w hw ↦ combRS_spaceMfd_branch_good_apply D b x hw)
  have hne : ((D.e b.1 b.2 : ℂ) *
      (((chartAt ℂ (combRS_ptGood D x)).symm.trans (chartAt ℂ (combRS_ptBranch D b))) z) ^
        (D.e b.1 b.2 - 1)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by have := D.e_pos b.1 b.2; omega)) (pow_ne_zero _ hs0)
  rw [← hfs] at hd hne
  have := (OpenPartialHomeomorph.hasDerivAt_symm _ hzt hne hd).differentiableAt
  rwa [hfs] at this

/-- **Holomorphic compatibility of the charts.** Every transition map between charts of the
atlas of `combRS_Pt D` is complex differentiable on its source. -/
theorem combRS_differentiableOn_transition (e e' : OpenPartialHomeomorph (combRS_Pt D) ℂ)
    (he : e ∈ atlas ℂ (combRS_Pt D)) (he' : e' ∈ atlas ℂ (combRS_Pt D)) :
    DifferentiableOn ℂ (e.symm.trans e') (e.symm.trans e').source := by
  obtain ⟨q, rfl⟩ := he
  obtain ⟨q', rfl⟩ := he'
  change DifferentiableOn ℂ ((chartAt ℂ q).symm.trans (chartAt ℂ q'))
    ((chartAt ℂ q).symm.trans (chartAt ℂ q')).source
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hz' := hz
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz'
  have hy : (chartAt ℂ q).symm z ∈ (chartAt ℂ q).source := (chartAt ℂ q).map_target hz'.1
  have hy' : (chartAt ℂ q).symm z ∈ (chartAt ℂ q').source := hz'.2
  obtain ⟨x0, hx0⟩ | ⟨b0, hb0⟩ := combRS_spaceMfd_cases D ((chartAt ℂ q).symm z)
  · have hg : (chartAt ℂ q).symm z ∈ (chartAt ℂ (combRS_ptGood D x0)).source := by
      rw [hx0]
      exact mem_chart_source ℂ _
    refine combRS_spaceMfd_differentiableAt_trans _ _ _ hz hg ?_ ?_
    · refine combRS_spaceMfd_toGood D q x0 ?_
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      exact ⟨hz'.1, hg⟩
    · refine combRS_spaceMfd_fromGood D x0 q' ?_
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨(chartAt ℂ _).map_source hg, ?_⟩
      show (chartAt ℂ _).symm ((chartAt ℂ _) ((chartAt ℂ q).symm z)) ∈ (chartAt ℂ q').source
      rw [(chartAt ℂ _).left_inv hg]
      exact hy'
  · rw [hb0] at hy hy'
    have h1 := combRS_spaceMfd_eq_of_mem_source D q b0 hy
    have h2 := combRS_spaceMfd_eq_of_mem_source D q' b0 hy'
    subst h1 h2
    refine combRS_spaceMfd_differentiableAt_of_eqOn _ id (fun w hw ↦ ?_) hz differentiableAt_id
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, (chartAt ℂ _).right_inv hw.1, id]

/-- **`S` is a Riemann surface** (l.2422): the atlas of `combRS_Pt D` is analytic. -/
instance combRS_isManifold : IsManifold 𝓘(ℂ) ω (combRS_Pt D) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (combRS_differentiableOn_transition D e e' he he').contDiffOn
    (n := ω) (e.symm.trans e').open_source
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] using h

end

end Ising3D
