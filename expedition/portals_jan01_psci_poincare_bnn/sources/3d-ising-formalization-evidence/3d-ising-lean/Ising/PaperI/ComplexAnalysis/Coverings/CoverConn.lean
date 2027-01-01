import Ising.PaperI.ComplexAnalysis.Coverings.SpaceTop

/-!
# Stage C3: connectedness of the Riemann surface of `lem:cover`

`manuscript/ising_obstructions_combined.tex` l.2414 ("we pass to the connected component
corresponding to `f`") and l.2402 ("a connected Riemann surface"). For a monic minimal relation
the unramified part `S°` is already connected: by `artAlg_reach_all` (`ArtAlgChains.lean`) every
root over every good point is reached from the germ by a chain of root discs, and the graph of a
root disc is a connected subset of `S°`; consecutive discs of a move overlap.

* `combRS_good_connectedSpace` (locked). Route: as above; `S°` is nonempty (`n ≥ 1`, and the bad
  set is discrete).
* `combRS_ptBranch_mem_closure` (locked): `branchMap b t → b` as `t → 0` with `t ≠ 0`, and
  `branchMap b t ∈ S°` for `t ≠ 0`.
* `combRS_connectedSpace`: `S = closure S°`, the closure of a connected set; proved below.

All statements are proved. Helpers: `combRS_coverConn_graph_isPreconnected` (the graph of a root
disc is preconnected in `S°`) and `combRS_coverConn_graph_subset_component` (along a chain of
moves the graphs stay in one connected component).
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

variable {n : ℕ} {a : Fin n → ℂ → ℂ} (D : combRS_PuiseuxData a)

/-- The graph `{(z, y z) : z ∈ ball c r}` of a root disc `(c, r, y)` is a preconnected subset of
`S°`: it is the image of the convex disc `ball c r` under the continuous map `z ↦ (z, y z)`. -/
theorem combRS_coverConn_graph_isPreconnected {c : ℂ} {r : ℝ} {y : ℂ → ℂ}
    (hs : artAlgSheet a c r y) :
    IsPreconnected {x : combRS_Good a | x.1.1 ∈ ball c r ∧ x.1.2 = y x.1.1} := by
  have hmem : ∀ z : ball c r, (z : ℂ) ∉ artAlgBad a ∧ (artAlgPoly a z).IsRoot (y z) :=
    fun z ↦ ⟨hs.2.1 z (ball_subset_closedBall z.2), hs.2.2.2 z (ball_subset_closedBall z.2)⟩
  let f : ball c r → combRS_Good a := fun z ↦ ⟨((z : ℂ), y z), hmem z⟩
  have hf : Continuous f :=
    (continuous_subtypeVal.prodMk
      (hs.2.2.1.continuousOn.mono ball_subset_closedBall).domRestrict).subtype_mk _
  have : PreconnectedSpace (ball c r) :=
    Subtype.preconnectedSpace (convex_ball c r).isPreconnected
  convert isPreconnected_range hf using 1
  ext x
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨x.1.1, hx⟩, Subtype.ext (Prod.ext rfl hxy.symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.2, rfl⟩

/-- Along a chain of moves starting at `s₀` the graphs of the root discs stay in the connected
component of `S°` containing the graph of `s₀`: the discs of a move `s → s'` share the point of
`S°` over the centre of `s'`. -/
theorem combRS_coverConn_graph_subset_component {s₀ : ℂ × ℝ × (ℂ → ℂ)} (x₀ : combRS_Good a)
    (h₀ : {x : combRS_Good a | x.1.1 ∈ ball s₀.1 s₀.2.1 ∧ x.1.2 = s₀.2.2 x.1.1} ⊆
      connectedComponent x₀)
    {s : ℂ × ℝ × (ℂ → ℂ)} (hs : Relation.ReflTransGen (artAlgMove a) s₀ s) :
    {x : combRS_Good a | x.1.1 ∈ ball s.1 s.2.1 ∧ x.1.2 = s.2.2 x.1.1} ⊆
      connectedComponent x₀ := by
  induction hs with
  | refl => exact h₀
  | @tail u v _ hmove ih =>
    obtain ⟨hu, hv, hd, heq⟩ := hmove
    have hvu : v.1 ∈ ball u.1 u.2.1 := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]
      have := hu.1
      have := min_le_left u.2.1 v.2.1
      linarith
    have hvv : v.1 ∈ ball v.1 v.2.1 := mem_ball_self hv.1
    have hv₁ : v.1 ∈ closedBall v.1 v.2.1 := mem_closedBall_self hv.1.le
    have hp : (⟨(v.1, v.2.2 v.1), hv.2.1 v.1 hv₁, hv.2.2.2 v.1 hv₁⟩ : combRS_Good a) ∈
        connectedComponent x₀ :=
      ih ⟨hvu, (heq ⟨hvu, hvv⟩).symm⟩
    rw [connectedComponent_eq hp]
    exact (combRS_coverConn_graph_isPreconnected hv).subset_connectedComponent ⟨hvv, rfl⟩

/-- **`S°` is connected** for a monic minimal relation of a germ analytic at `0` (l.2414). -/
theorem combRS_good_connectedSpace {F : ℂ → ℂ} (hrel : artAlgMinRel F n a)
    (hF : AnalyticAt ℂ F 0) : ConnectedSpace (combRS_Good a) := by
  have hbad := artAlg_bad_discrete hF hrel
  obtain ⟨r₀, hr₀, hFan⟩ := hF.exists_ball_analyticOnNhd
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∉ artAlgBad a ∧ (artAlgPoly a w).IsRoot (F w) :=
    (hbad 0).and hrel.2.1
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεw⟩ := hev
  obtain ⟨ρ, hρpos, hρε, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧ ρ ≤ r₀ :=
    ⟨min ε r₀, lt_min hε hr₀, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℂ, ‖z₁‖ = ρ / 2 := ⟨((ρ / 2 : ℝ) : ℂ), by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]⟩
  have hdisc : ∀ w ∈ closedBall z₁ (ρ / 4), ‖w‖ < ρ ∧ w ≠ 0 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h₁ := norm_le_norm_add_norm_sub' w z₁
    have h₂ := norm_sub_norm_le z₁ w
    rw [norm_sub_rev] at h₂
    have h₃ : ρ / 4 ≤ ‖w‖ := by linarith
    refine ⟨by linarith, fun hw0 ↦ ?_⟩
    rw [hw0, norm_zero] at h₃
    linarith
  have hgood : ∀ w ∈ closedBall z₁ (ρ / 4),
      w ∉ artAlgBad a ∧ (artAlgPoly a w).IsRoot (F w) := by
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := hdisc w hw
    refine hεw ?_ hw₂
    rw [dist_zero_right]
    exact lt_of_lt_of_le hw₁ hρε
  have hball : closedBall z₁ (ρ / 4) ⊆ ball (0 : ℂ) r₀ := fun w hw ↦
    mem_ball_zero_iff.2 (lt_of_lt_of_le (hdisc w hw).1 hρr)
  have hs₀ : artAlgSheet a z₁ (ρ / 4) F :=
    ⟨by positivity, fun w hw ↦ (hgood w hw).1, hFan.mono hball, fun w hw ↦ (hgood w hw).2⟩
  have hz₁mem : z₁ ∈ ball (0 : ℂ) r₀ := hball (mem_closedBall_self hs₀.1.le)
  have hreach := artAlg_reach_all a hrel hbad hFan hz₁mem hs₀
  have hz₁c : z₁ ∈ closedBall z₁ (ρ / 4) := mem_closedBall_self hs₀.1.le
  let x₀ : combRS_Good a := ⟨(z₁, F z₁), hs₀.2.1 z₁ hz₁c, hs₀.2.2.2 z₁ hz₁c⟩
  have h₀ := (combRS_coverConn_graph_isPreconnected hs₀).subset_connectedComponent
    (x := x₀) ⟨mem_ball_self hs₀.1, rfl⟩
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨x₀, Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨r, y, hsy, hyz, hrt⟩ := hreach x.1.1 x.2.1 x.1.2 x.2.2
  exact combRS_coverConn_graph_subset_component (s₀ := (z₁, ρ / 4, F)) x₀ h₀ hrt
    ⟨mem_ball_self hsy.1, hyz.symm⟩

/-- **Branch points are limits of unramified points** (l.2422). -/
theorem combRS_ptBranch_mem_closure (b : combRS_BranchIdx D) :
    combRS_ptBranch D b ∈ closure (Set.range (combRS_ptGood D)) := by
  have h0 := combRS_zero_mem_branchDom D b
  have hb : combRS_branchMap D b ⟨0, h0⟩ = combRS_ptBranch D b := by
    simp only [combRS_branchMap, ↓reduceDIte]
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [← hb] at hU
  have hU' : combRS_branchMap D b ⁻¹' U ∈
      𝓝 (⟨0, h0⟩ : {x // x ∈ {t : ℂ | ‖t‖ ^ D.e b.1 b.2 < D.rad b.1}}) :=
    (combRS_continuous_branchMap D b).continuousAt.preimage_mem_nhds hU
  rw [mem_nhds_subtype] at hU'
  obtain ⟨u, hu, hsub⟩ := hU'
  have hdom : {t : ℂ | ‖t‖ ^ D.e b.1 b.2 < D.rad b.1} ∈ 𝓝 (0 : ℂ) :=
    (combRS_isOpen_branchDom D b).mem_nhds h0
  obtain ⟨t, ht0, htu, htd⟩ := ((eventually_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ)).and
    (nhdsWithin_le_nhds (inter_mem hu hdom))).exists
  have ht0 : t ≠ 0 := ht0
  refine ⟨combRS_branchMap D b ⟨t, htd⟩, hsub htu,
    ⟨((b.1 : ℂ) + t ^ D.e b.1 b.2, D.φ b.1 b.2 t), D.mem_good b.1 b.1.2 b.2 t ht0 htd⟩, ?_⟩
  simp only [combRS_branchMap, ht0, ↓reduceDIte]

/-- **`S` is connected** (l.2402): the closure of the connected set `S°` is everything. -/
theorem combRS_connectedSpace {F : ℂ → ℂ} (hrel : artAlgMinRel F n a)
    (hF : AnalyticAt ℂ F 0) : ConnectedSpace (combRS_Pt D) := by
  have := combRS_good_connectedSpace hrel hF
  have hc : IsConnected (Set.range (combRS_ptGood D)) :=
    isConnected_range (combRS_continuous_ptGood D)
  have huniv : closure (Set.range (combRS_ptGood D)) = Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ ?_
    rcases (q : combRS_Good a ⊕ combRS_BranchIdx D) with x | b
    · exact subset_closure ⟨x, rfl⟩
    · exact combRS_ptBranch_mem_closure D b
  have := hc.closure
  rw [huniv] at this
  exact connectedSpace_iff_univ.mpr this

end

end Ising3D
