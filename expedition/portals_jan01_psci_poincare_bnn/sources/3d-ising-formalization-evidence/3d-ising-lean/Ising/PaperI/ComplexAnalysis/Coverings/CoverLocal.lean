import Ising.PaperI.ComplexAnalysis.Coverings.SpaceMfd
import Ising.PaperI.ComplexAnalysis.Coverings.Puiseux

/-!
# Stage C5: `π` holomorphic, `υ` meromorphic, the unramified point `p` (locked statements)

`manuscript/ising_obstructions_combined.tex` l.2402, l.2422, l.2429.

* `combRS_analyticAt_sum` (locked): a convergent power series sums to a function analytic at `0`.
  Route: as `artAlg_analyticAt_sum` (`ArtAlgMain.lean`), with complex coefficients
  (`FormalMultilinearSeries.ofScalars`, radius `≥ ρ`).
* `combRS_proj_mdifferentiable` (locked). Route: `MDifferentiableAt` is read in the chart at the
  point; on `S°` the chart is `π` itself (`combRS_chartAt_ptGood_eqOn`), so `π ∘ chart.symm = id`
  near the chart point; at a branch point `π ∘ chart.symm = (t ↦ c + tᵉ)` on the parameter disc
  (`combRS_proj_branchMap`, `combRS_chartAt_ptBranch_*`).
* `combRS_val_mmeromorphicAt` (locked). Route: on `S°`, `υ ∘ chart.symm` is a continuous root
  function, analytic by `artAlg_local_roots` / `artAlg_root_eventuallyEq`; at a branch point it is
  `φ` off `t = 0` (`combRS_val_branchMap`), meromorphic at `0` (field `mero`).
* `combRS_coverLocal_basePt_exists`. Route: if `0` is good, `p = (0, F 0)` (`F 0` is a root by
  continuity of `z ↦ P_z(F z)` at the good point `0`) and the chart at `p` is `π`; if `0` is bad,
  `p` is the branch point of the cycle of length `1` given by `combRS_puiseux_base`, whose chart is
  `t = π`. In both cases `π` is the chart near `p`, so `dπ_p = id ≠ 0`, `π` is a local
  homeomorphism at `p`, and `υ = F ∘ π` near `p` (`artAlg_root_eventuallyEq`, resp.
  `combRS_puiseux_base`).

Status. The first three locked statements are proved along these routes (`combRS_analyticAt_sum`
via `artMer_hasFPowerSeriesAt`). The fourth statement of the original plan, with `υ = F ∘ π` on a
full neighbourhood of `p` for the function `υ = combRS_val`, is false: if `0` is bad, every
point over `0` is a branch point, where `υ` has the junk value `0`, so `υ = F ∘ π` cannot hold at
`p` itself unless `F 0 = 0`
(`combRS_coverLocal_basePt_exists_false`; a concrete instance with `P_z = (Y - 1)(Y - 1 - z)`,
`F = 1` is `combRS_coverLocal_basePt_exists_counterexample`). Proved replacements:
* `combRS_coverLocal_basePt_exists`: the same with `υ = F ∘ π` on a punctured neighbourhood;
* `combRS_coverLocal_basePt_exists_val`: the same with `υ` replaced by `υ' = υ` off `p`,
  `υ'(p) = F 0`, which is still meromorphic (`combRS_coverLocal_update_mmeromorphicAt`) and
  satisfies `υ' = F ∘ π` on a full neighbourhood of `p`; this is what `lem:cover` uses.
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

/-- A power series with `Σ ‖f_k‖ ρᵏ < ∞` for some `ρ > 0` sums to a function analytic at `0`
(l.2402, "a convergent germ `f ∈ ℂ[[z]]`"). -/
theorem combRS_analyticAt_sum (f : PowerSeries ℂ)
    (hconv : ∃ ρ : ℝ, 0 < ρ ∧ Summable fun k ↦ ‖PowerSeries.coeff k f‖ * ρ ^ k) :
    AnalyticAt ℂ (artMerSum f) 0 := by
  obtain ⟨ρ, hρ, hsum⟩ := hconv
  refine (artMer_hasFPowerSeriesAt f ⟨∑' k, ‖PowerSeries.coeff k f‖ * ρ ^ k, ρ⁻¹,
    inv_pos.mpr hρ, fun k ↦ ?_⟩).analyticAt
  have h₁ : ‖PowerSeries.coeff k f‖ * ρ ^ k ≤ ∑' k, ‖PowerSeries.coeff k f‖ * ρ ^ k :=
    hsum.le_tsum k fun j _ ↦ by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h₁

variable {n : ℕ} {a : Fin n → ℂ → ℂ} (D : combRS_PuiseuxData a)

/-- On the target of the chart at a point of `S°`, `π ∘ chart⁻¹` is the identity (the chart is
`π`). -/
theorem combRS_coverLocal_proj_symm_good (x : combRS_Good a) {z : ℂ}
    (hz : z ∈ (chartAt ℂ (combRS_ptGood D x)).target) :
    combRS_proj D ((chartAt ℂ (combRS_ptGood D x)).symm z) = z := by
  rw [← combRS_chartAt_ptGood_eqOn D x _ ((chartAt ℂ _).map_target hz),
    (chartAt ℂ _).right_inv hz]

/-- On the target of the chart at a branch point `(c, i)`, `π ∘ chart⁻¹` is `t ↦ c + tᵉ`. -/
theorem combRS_coverLocal_proj_symm_branch (b : combRS_BranchIdx D) {t : ℂ}
    (ht : t ∈ (chartAt ℂ (combRS_ptBranch D b)).target) :
    combRS_proj D ((chartAt ℂ (combRS_ptBranch D b)).symm t) =
      (b.1 : ℂ) + t ^ D.e b.1 b.2 := by
  obtain ⟨h, hs⟩ := combRS_spaceMfd_symm_ptBranch D b ht
  rw [hs, combRS_proj_branchMap]

/-- `π` read in the chart at `q` is complex differentiable at the image of `q`: it is the
identity near a point of `S°` and `t ↦ c + tᵉ` near a branch point. -/
theorem combRS_coverLocal_differentiableAt_proj (q : combRS_Pt D) :
    DifferentiableAt ℂ (combRS_proj D ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) := by
  have hmem : (chartAt ℂ q).target ∈ 𝓝 (chartAt ℂ q q) :=
    (chartAt ℂ q).open_target.mem_nhds ((chartAt ℂ q).map_source (mem_chart_source ℂ q))
  obtain ⟨x, rfl⟩ | ⟨b, rfl⟩ := combRS_spaceMfd_cases D q
  · exact differentiableAt_id.congr_of_eventuallyEq
      (Filter.mem_of_superset hmem fun z hz ↦ combRS_coverLocal_proj_symm_good D x hz)
  · exact ((differentiableAt_pow _).const_add _).congr_of_eventuallyEq
      (Filter.mem_of_superset hmem fun z hz ↦ combRS_coverLocal_proj_symm_branch D b hz)

/-- **`π` is holomorphic** (l.2402, l.2422). -/
theorem combRS_proj_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (combRS_proj D) := by
  intro q
  rw [mdifferentiableAt_iff]
  refine ⟨(combRS_continuous_proj D).continuousAt, ?_⟩
  simp only [mfld_simps]
  exact (combRS_coverLocal_differentiableAt_proj D q).differentiableWithinAt

/-- `υ` is continuous at every point of `S°` (`υ ∘ ptGood = (z, w) ↦ w` and `ptGood` is an open
embedding). -/
theorem combRS_coverLocal_continuousAt_val (x : combRS_Good a) :
    ContinuousAt (combRS_val D) (combRS_ptGood D x) := by
  rw [← (combRS_isOpenEmbedding_ptGood D).continuousAt_iff]
  exact (continuous_snd.comp continuous_subtypeVal).continuousAt

/-- On the target of the chart at a point of `S°`, `υ ∘ chart⁻¹` is a root of `P_z`. -/
theorem combRS_coverLocal_val_symm_isRoot (x : combRS_Good a) {z : ℂ}
    (hz : z ∈ (chartAt ℂ (combRS_ptGood D x)).target) :
    (artAlgPoly a z).IsRoot (combRS_val D ((chartAt ℂ (combRS_ptGood D x)).symm z)) := by
  obtain ⟨y, hy⟩ := combRS_spaceMfd_source_ptGood D x ((chartAt ℂ _).map_target hz)
  have hp := combRS_coverLocal_proj_symm_good D x hz
  rw [← hy] at hp ⊢
  change y.1.1 = z at hp
  change (artAlgPoly a z).IsRoot y.1.2
  rw [← hp]
  exact y.2.2

/-- Near the image `z₀` of a point `x = (z₀, w₀)` of `S°`, `υ` read in the chart at `x` agrees
with every root function `F` of `P` continuous at `z₀` with `F z₀ = w₀`
(`artAlg_root_eventuallyEq`). -/
theorem combRS_coverLocal_val_symm_eventuallyEq (x : combRS_Good a) {F : ℂ → ℂ}
    (hF : ContinuousAt F x.1.1) (hroot : ∀ᶠ z in 𝓝 x.1.1, (artAlgPoly a z).IsRoot (F z))
    (h0 : F x.1.1 = x.1.2) :
    combRS_val D ∘ (chartAt ℂ (combRS_ptGood D x)).symm =ᶠ[𝓝 x.1.1] F := by
  set e := chartAt ℂ (combRS_ptGood D x)
  have hz₀ : e (combRS_ptGood D x) = x.1.1 := combRS_chartAt_ptGood_self D x
  have hsrc : combRS_ptGood D x ∈ e.source := mem_chart_source ℂ _
  have htgt : e.target ∈ 𝓝 x.1.1 := by
    rw [← hz₀]
    exact e.open_target.mem_nhds (e.map_source hsrc)
  have hsymm : e.symm x.1.1 = combRS_ptGood D x := by rw [← hz₀, e.left_inv hsrc]
  refine artAlg_root_eventuallyEq a x.2.1 ?_ hF ?_ hroot ?_
  · refine ContinuousAt.comp_of_eq (combRS_coverLocal_continuousAt_val D x) ?_ hsymm
    rw [← hz₀]
    exact e.continuousAt_symm (e.map_source hsrc)
  · filter_upwards [htgt] with z hz
    exact combRS_coverLocal_val_symm_isRoot D x hz
  · rw [Function.comp_apply, hsymm, h0]
    rfl

/-- The chart at a branch point sends it to `0`. -/
theorem combRS_coverLocal_chart_ptBranch_self (b : combRS_BranchIdx D) :
    chartAt ℂ (combRS_ptBranch D b) (combRS_ptBranch D b) = 0 := by
  have h := combRS_chartAt_ptBranch_branchMap D b ⟨0, combRS_zero_mem_branchDom D b⟩
  rwa [combRS_spaceTop_branchMap_zero D b _ rfl] at h

/-- Near `t = 0`, `t ≠ 0`, `υ` read in the chart at the branch point `b = (c, i)` is the branch
`φ_{c,i}`. -/
theorem combRS_coverLocal_val_symm_branch (b : combRS_BranchIdx D) :
    combRS_val D ∘ (chartAt ℂ (combRS_ptBranch D b)).symm =ᶠ[𝓝[≠] 0] D.φ b.1 b.2 := by
  have htgt : (chartAt ℂ (combRS_ptBranch D b)).target ∈ 𝓝 (0 : ℂ) := by
    rw [combRS_chartAt_ptBranch_target]
    exact (combRS_isOpen_branchDom D b).mem_nhds (combRS_zero_mem_branchDom D b)
  filter_upwards [nhdsWithin_le_nhds htgt, self_mem_nhdsWithin] with t ht ht0
  obtain ⟨h, hs⟩ := combRS_spaceMfd_symm_ptBranch D b ht
  rw [Function.comp_apply, hs, combRS_val_branchMap D b ⟨t, h⟩ ht0]

/-- **`υ` is meromorphic on `S`** (l.2402, l.2422: `t^{ek} υ(t)` extends holomorphically). -/
theorem combRS_val_mmeromorphicAt (q : combRS_Pt D) :
    combRS_MMeromorphicAt (combRS_val D) q := by
  obtain ⟨x, rfl⟩ | ⟨b, rfl⟩ := combRS_spaceMfd_cases D q
  · unfold combRS_MMeromorphicAt
    rw [combRS_chartAt_ptGood_self]
    obtain ⟨δ, hδ, y, hy, hroots⟩ := artAlg_local_roots a x.2.1
    have hmem : x.1.2 ∈ (artAlgPoly a x.1.1).roots :=
      (Polynomial.mem_roots (artAlgPoly_monic a _).ne_zero).mpr x.2.2
    rw [(hroots x.1.1 (mem_ball_self hδ)).2] at hmem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
    have hyan : AnalyticAt ℂ (y i) x.1.1 := hy i x.1.1 (mem_ball_self hδ)
    have hyroot : ∀ᶠ z in 𝓝 x.1.1, (artAlgPoly a z).IsRoot (y i z) := by
      filter_upwards [ball_mem_nhds x.1.1 hδ] with z hz
      have h := Multiset.mem_map_of_mem (fun i ↦ y i z) (Finset.mem_univ_val i)
      rw [← (hroots z hz).2] at h
      exact (Polynomial.mem_roots (artAlgPoly_monic a _).ne_zero).mp h
    exact (hyan.congr (combRS_coverLocal_val_symm_eventuallyEq D x hyan.continuousAt hyroot
      hi).symm).meromorphicAt
  · unfold combRS_MMeromorphicAt
    rw [combRS_coverLocal_chart_ptBranch_self]
    exact (D.mero b.1 b.1.2 b.2).congr (combRS_coverLocal_val_symm_branch D b).symm

/-- If the chart at `p` is `π` on its source, then `π ∘ chart⁻¹` is the identity on the target. -/
theorem combRS_coverLocal_proj_symm_of_eqOn (p : combRS_Pt D)
    (hp : ∀ q ∈ (chartAt ℂ p).source, chartAt ℂ p q = combRS_proj D q) {z : ℂ}
    (hz : z ∈ (chartAt ℂ p).target) : combRS_proj D ((chartAt ℂ p).symm z) = z := by
  rw [← hp _ ((chartAt ℂ p).map_target hz), (chartAt ℂ p).right_inv hz]

/-- If the chart at `p` is `π` on its source, then `dπ_p ≠ 0`: in charts `π` is the identity. -/
theorem combRS_coverLocal_mfderiv_ne_zero (p : combRS_Pt D)
    (hp : ∀ q ∈ (chartAt ℂ p).source, chartAt ℂ p q = combRS_proj D q) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (combRS_proj D) p ≠ 0 := by
  rw [(combRS_proj_mdifferentiable D p).mfderiv_abuse]
  simp only [mfld_simps]
  have hmem : (chartAt ℂ p).target ∈ 𝓝 (chartAt ℂ p p) :=
    (chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (mem_chart_source ℂ p))
  have heq : combRS_proj D ∘ (chartAt ℂ p).symm =ᶠ[𝓝 (chartAt ℂ p p)] id :=
    Filter.mem_of_superset hmem fun z hz ↦ combRS_coverLocal_proj_symm_of_eqOn D p hp hz
  rw [fderivWithin_univ, heq.fderiv_eq, fderiv_id]
  intro h
  have h1 : (1 : ℂ) = 0 := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) h
  exact one_ne_zero h1

/-- If the chart at `p` is `π` on its source, then `π` is a local homeomorphism at `p`. -/
theorem combRS_coverLocal_isLocalHomeomorphOn (p : combRS_Pt D)
    (hp : ∀ q ∈ (chartAt ℂ p).source, chartAt ℂ p q = combRS_proj D q) :
    IsLocalHomeomorphOn (combRS_proj D) {p} := by
  refine IsLocalHomeomorphOn.mk _ _ fun x hx ↦ ?_
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨chartAt ℂ x, mem_chart_source ℂ x, fun q hq ↦ (hp q hq).symm⟩

/-- If the chart `e` at `p` is `π` on its source, `π p = 0`, and `υ ∘ e⁻¹ = F` on a punctured
neighbourhood of `0`, then `υ = F ∘ π` on a punctured neighbourhood of `p`. -/
theorem combRS_coverLocal_eventually_val (p : combRS_Pt D)
    (hp : ∀ q ∈ (chartAt ℂ p).source, chartAt ℂ p q = combRS_proj D q)
    (hp0 : combRS_proj D p = 0) {F : ℂ → ℂ}
    (hF : combRS_val D ∘ (chartAt ℂ p).symm =ᶠ[𝓝[≠] 0] F) :
    ∀ᶠ q in 𝓝[≠] p, combRS_val D q = F (combRS_proj D q) := by
  set e := chartAt ℂ p
  have hsrc : p ∈ e.source := mem_chart_source ℂ p
  have he0 : e p = 0 := (hp p hsrc).trans hp0
  have hs : e.source ∈ 𝓝[≠] p := nhdsWithin_le_nhds (e.open_source.mem_nhds hsrc)
  have hT : Tendsto e (𝓝[≠] p) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← he0]
      exact (e.continuousAt hsrc).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hs, self_mem_nhdsWithin] with q hq hqp
      exact fun h ↦ hqp (e.injOn hq hsrc (h.trans he0.symm))
  filter_upwards [hT.eventually hF, hs] with q hq hqs
  rw [Function.comp_apply, e.left_inv hqs, hp q hqs] at hq
  exact hq

/-- The point `p` over `0` and its chart: `π p = 0`, the chart at `p` is `π` on its source, and
`υ` read in this chart is `F` on a punctured neighbourhood of `0`. If `0` is good, `p = (0, F 0)`;
if `0` is bad, `p` is the branch point of the cycle of length `1` through `F`
(`combRS_puiseux_base`). -/
theorem combRS_coverLocal_basePt_core {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hroot : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly a z).IsRoot (F z)) :
    ∃ p : combRS_Pt D, combRS_proj D p = 0 ∧
      (∀ q ∈ (chartAt ℂ p).source, chartAt ℂ p q = combRS_proj D q) ∧
      combRS_val D ∘ (chartAt ℂ p).symm =ᶠ[𝓝[≠] 0] F := by
  by_cases h0 : (0 : ℂ) ∈ artAlgBad a
  · obtain ⟨i, he, hφ⟩ := combRS_puiseux_base D hF hroot h0
    set b : combRS_BranchIdx D := ⟨⟨0, h0⟩, i⟩ with hb
    refine ⟨combRS_ptBranch D b, rfl, fun q hq ↦ ?_,
      (combRS_coverLocal_val_symm_branch D b).trans hφ⟩
    rw [combRS_chartAt_ptBranch_source] at hq
    obtain ⟨⟨t, ht⟩, rfl⟩ := hq
    rw [combRS_chartAt_ptBranch_branchMap, combRS_proj_branchMap]
    change t = 0 + t ^ D.e 0 i
    rw [he, pow_one, zero_add]
  · have han : ∀ j, AnalyticAt ℂ (a j) 0 := by
      by_contra h
      exact h0 fun h' ↦ h (h'.1)
    have hcont : ContinuousAt (fun z ↦ (artAlgPoly a z).eval (F z)) 0 := by
      simp only [artAlgPoly_eval]
      exact (hF.continuousAt.pow n).add (tendsto_finsetSum _ fun j _ ↦
        (han j).continuousAt.mul (hF.continuousAt.pow _))
    have hF0 : (artAlgPoly a 0).IsRoot (F 0) := by
      have h1 : Tendsto (fun z ↦ (artAlgPoly a z).eval (F z)) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [hroot] with z hz; exact hz.eq_zero.symm)
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) h1
    have hroot' : ∀ᶠ z in 𝓝 (0 : ℂ), (artAlgPoly a z).IsRoot (F z) := by
      rw [eventually_nhdsWithin_iff] at hroot
      filter_upwards [hroot] with z hz
      by_cases hz0 : z = 0
      · rw [hz0]
        exact hF0
      · exact hz hz0
    refine ⟨combRS_ptGood D ⟨(0, F 0), h0, hF0⟩, rfl, combRS_chartAt_ptGood_eqOn D _, ?_⟩
    exact nhdsWithin_le_nhds
      (combRS_coverLocal_val_symm_eventuallyEq D ⟨(0, F 0), h0, hF0⟩ hF.continuousAt hroot' rfl)

/-- **The unramified point over `0` carrying the germ, punctured form** (l.2402, l.2429). For `F`
analytic at `0` with `P_z(F z) = 0` on a punctured neighbourhood of `0` there is `p ∈ π⁻¹(0)` with
`dπ_p ≠ 0`, `π` a local homeomorphism at `p`, and `υ = F ∘ π` on a punctured neighbourhood of
`p`: when `0` is a bad point, `p` is a branch point, where `combRS_val` has the junk value `0`
while `F 0` may be nonzero. -/
theorem combRS_coverLocal_basePt_exists {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hroot : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly a z).IsRoot (F z)) :
    ∃ p : combRS_Pt D, combRS_proj D p = 0 ∧
      mfderiv 𝓘(ℂ) 𝓘(ℂ) (combRS_proj D) p ≠ 0 ∧
      IsLocalHomeomorphOn (combRS_proj D) {p} ∧
      ∀ᶠ q in 𝓝[≠] p, combRS_val D q = F (combRS_proj D q) := by
  obtain ⟨p, hp0, hp, hval⟩ := combRS_coverLocal_basePt_core D hF hroot
  exact ⟨p, hp0, combRS_coverLocal_mfderiv_ne_zero D p hp,
    combRS_coverLocal_isLocalHomeomorphOn D p hp, combRS_coverLocal_eventually_val D p hp hp0 hval⟩

/-- Changing a function on a complex curve at one point does not affect its meromorphy (in a
chart, meromorphy only sees a punctured neighbourhood, on which the inverse chart avoids the
changed point). -/
theorem combRS_coverLocal_update_mmeromorphicAt {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [DecidableEq S] {υ : S → ℂ} {q : S} (hυ : combRS_MMeromorphicAt υ q)
    (p : S) (w : ℂ) : combRS_MMeromorphicAt (Function.update υ p w) q := by
  unfold combRS_MMeromorphicAt at hυ ⊢
  set e := chartAt ℂ q
  refine hυ.congr ?_
  have htgt : e.target ∈ 𝓝 (e q) :=
    e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ q))
  have hne : ∀ᶠ z in 𝓝[≠] (e q), z ≠ e p := by
    by_cases h : e p = e q
    · rw [h]
      exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm h))
  filter_upwards [nhdsWithin_le_nhds htgt, hne] with z hz hzp
  have hsp : e.symm z ≠ p := fun h ↦ hzp (by rw [← h, e.right_inv hz])
  rw [Function.comp_apply, Function.comp_apply, Function.update_of_ne hsp]

/-- **The unramified point over `0` carrying the germ, with `υ` corrected at `p`** (l.2402,
l.2429). There are `p ∈ π⁻¹(0)` with `dπ_p ≠ 0` and `π` a local homeomorphism at `p`, and a
function `υ'` equal to `υ` off `p` (`υ'(p) = F 0`), meromorphic on `S`, with `υ' = F ∘ π` on a
neighbourhood of `p`. This is the form that `lem:cover` needs. -/
theorem combRS_coverLocal_basePt_exists_val {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hroot : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly a z).IsRoot (F z)) :
    ∃ (p : combRS_Pt D) (υ : combRS_Pt D → ℂ), combRS_proj D p = 0 ∧
      mfderiv 𝓘(ℂ) 𝓘(ℂ) (combRS_proj D) p ≠ 0 ∧
      IsLocalHomeomorphOn (combRS_proj D) {p} ∧
      (∀ q, q ≠ p → υ q = combRS_val D q) ∧ (∀ q, combRS_MMeromorphicAt υ q) ∧
      ∀ᶠ q in 𝓝 p, υ q = F (combRS_proj D q) := by
  classical
  obtain ⟨p, hp0, hpd, hploc, hval⟩ := combRS_coverLocal_basePt_exists D hF hroot
  refine ⟨p, Function.update (combRS_val D) p (F 0), hp0, hpd, hploc,
    fun q hq ↦ Function.update_of_ne hq _ _, fun q ↦
      combRS_coverLocal_update_mmeromorphicAt (combRS_val_mmeromorphicAt D q) p _, ?_⟩
  rw [eventually_nhdsWithin_iff] at hval
  filter_upwards [hval] with q hq
  by_cases hqp : q = p
  · subst hqp
    rw [Function.update_self, hp0]
  · rw [Function.update_of_ne hqp]
    exact hq hqp

/-- The full-neighbourhood form of `combRS_coverLocal_basePt_exists` fails whenever `0` is a bad
point and `F 0 ≠ 0`:
every point over a bad point is a branch point, where `υ` takes the junk value `0`. -/
theorem combRS_coverLocal_basePt_exists_false {F : ℂ → ℂ} (h0 : (0 : ℂ) ∈ artAlgBad a)
    (hF0 : F 0 ≠ 0) :
    ¬ ∃ p : combRS_Pt D, combRS_proj D p = 0 ∧
      mfderiv 𝓘(ℂ) 𝓘(ℂ) (combRS_proj D) p ≠ 0 ∧
      IsLocalHomeomorphOn (combRS_proj D) {p} ∧
      ∀ᶠ q in 𝓝 p, combRS_val D q = F (combRS_proj D q) := by
  rintro ⟨p, hp0, -, -, hval⟩
  have hpp := hval.self_of_nhds
  obtain ⟨x, rfl⟩ | ⟨b, rfl⟩ := combRS_spaceMfd_cases D p
  · have hx : x.1.1 = 0 := hp0
    exact x.2.1 (hx ▸ h0)
  · rw [hp0] at hpp
    exact hF0 hpp.symm

/-- **A counterexample to the full-neighbourhood form.** For `P_z(Y) = (Y - 1)(Y - 1 - z)` (entire
coefficients, bad set `{0}`, where the roots `1` and `1 + z` collide) and the germ `F = 1`, for
every Puiseux data the full-neighbourhood form fails, and Puiseux data exist. -/
theorem combRS_coverLocal_basePt_exists_counterexample :
    ∃ (a : Fin 2 → ℂ → ℂ) (_ : ∀ j, MeromorphicOn (a j) Set.univ) (D : combRS_PuiseuxData a)
      (F : ℂ → ℂ), AnalyticAt ℂ F 0 ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly a z).IsRoot (F z)) ∧
      ¬ ∃ p : combRS_Pt D, combRS_proj D p = 0 ∧
        mfderiv 𝓘(ℂ) 𝓘(ℂ) (combRS_proj D) p ≠ 0 ∧
        IsLocalHomeomorphOn (combRS_proj D) {p} ∧
        ∀ᶠ q in 𝓝 p, combRS_val D q = F (combRS_proj D q) := by
  set a : Fin 2 → ℂ → ℂ := ![fun z ↦ 1 + z, fun z ↦ -(2 + z)] with ha
  have hP : ∀ z, artAlgPoly a z =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (1 + z)) := by
    intro z
    simp only [artAlgPoly, artAlgCoeffPoly, Fin.sum_univ_two, ha, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, map_add,
      map_neg, map_one]
    rw [show Polynomial.C (2 : ℂ) = 2 from map_ofNat _ 2]
    ring
  have hroots : ∀ z, (artAlgPoly a z).roots = 1 ::ₘ {1 + z} := by
    intro z
    rw [hP, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.singleton_add]
  have han : ∀ j z, AnalyticAt ℂ (a j) z := by
    intro j z
    fin_cases j
    · exact analyticAt_const.add analyticAt_id
    · exact (analyticAt_const.add analyticAt_id).neg
  have hbad : ∀ z, z ∈ artAlgBad a ↔ z = 0 := by
    intro z
    simp only [artAlgBad, Set.mem_ofPred_eq, han, implies_true, true_and, hroots,
      Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true, not_not]
    constructor
    · intro h
      linear_combination -h
    · intro h
      rw [h, add_zero]
  have hmer : ∀ j, MeromorphicOn (a j) Set.univ := fun j z _ ↦ (han j z).meromorphicAt
  have hdisc : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a := by
    intro z
    simp only [hbad]
    by_cases hz : z = 0
    · rw [hz]
      exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds hz)
  obtain ⟨D⟩ := combRS_puiseux_exists a hmer hdisc
  refine ⟨a, hmer, D, fun _ ↦ 1, analyticAt_const, Filter.Eventually.of_forall fun z ↦ ?_,
    combRS_coverLocal_basePt_exists_false D (F := fun _ ↦ 1) ((hbad 0).2 rfl) one_ne_zero⟩
  rw [hP, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul]

end

end Ising3D
