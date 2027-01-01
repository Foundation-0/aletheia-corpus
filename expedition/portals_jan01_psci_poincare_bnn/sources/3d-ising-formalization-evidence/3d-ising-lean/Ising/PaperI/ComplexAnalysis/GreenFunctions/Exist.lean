import Ising.PaperI.ComplexAnalysis.GreenFunctions.ExistFamily

/-!
# Green functions with poles at the points of the fibre over `0` (audit GNp2, existence)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2445-2449: "We
invoke the Dirichlet Green function … on Riemann surfaces [Farkas-Kra, Ch. IV]", used for the
functions `g_R(q, p_i)`, `p_i ∈ π⁻¹(0)`, of eq. `eq:greenfiber`. The library constructs the
Green function with pole `p` (`combRS_green_exists`, Perron's method with the barrier
`log (R/|π|)`). The cited existence theorem is stated here for the instance the manuscript
uses: the poles `p_i` of the fibre `π⁻¹(0)`, `R` large.

Proved here: `combQX_green_exists_at` (all statements proved; the helpers are in
`CombQXGreenExistFamily.lean`), with `R₀ = max R₂ 1`, `R₂` from
`combRS_surfMax_sublevel_preconnected`.

## Proof (as implemented; an adaptation of `CombRSGreenExist.lean`)

Fix `R ≥ R₀` and a fibre point `q₀`; `t = chartAt ℂ q₀ - chartAt ℂ q₀ q₀`.
1. *Local form* (`combQX_ge_local_form`): `π ∘ (chartAt ℂ q₀).symm = (z - c)ⁿ · h` with
   `h(c) ≠ 0`, `n ≥ 1` (`AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff`; `π` is not
   locally constant, `combRS_surfMax_not_eventually_const`), so `|log |π| - n log |t|| ≤ K`
   on a punctured neighbourhood of `q₀`. (`n` is the ramification index; it is not compared
   with `combQX_ramIdx`, which is not needed.)
2. *Perron family* `combQX_ge_family π q₀ R (1/n)`: as `combRS_greenFamily` with the pole
   condition `v + (1/n) log |π| ≤ C` near `q₀` (equivalent to `v + log |t| ≤ C'` by step 1).
   Zero, maxima and Poisson modifications stay in the family; the barrier bound
   `v ≤ (1/n) log (R/|π|)` (`combQX_ge_le_log`, comparison with
   `(1 + δ)(1/n) log (R/|π|)` on `{ε < |π| < R'}`, then `δ → 0`) gives pointwise boundedness,
   and `g = sup 𝓕` is harmonic on `S_R \ {q₀}` (`combRS_perron_mharmonic`).
3. *Cut-off member* (`combQX_ge_cut`): `max (log ρ - log |t|, 0)` on a chart disc about `q₀`,
   `0` elsewhere, so `g ≥ log ρ - log |t|` near `q₀`; the barrier and step 1 give
   `g ≤ (1/n) log R - log |t| + K/n` near `q₀`.
4. *Conclusion*: `u₀(z) = g (chart⁻¹ z) + log |z - c|` is harmonic and bounded on a punctured
   disc about `c = chartAt ℂ q₀ q₀`, so it extends harmonically to `w`
   (`combRS_harmonic_removable`) and `u = w ∘ chartAt ℂ q₀`
   (`combRS_greenSubh_mharmonicAt_comp_chart`); `0 ≤ g ≤ (1/n) log (R/|π|)` gives `g → 0`
   at the frontier; `g > 0` by the strong minimum principle on the preconnected
   `S_R \ {q₀}` (`combRS_surfMax_isPreconnected_diff_singleton`), since `g > 0` close to `q₀`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

/-- **Existence of the Green functions `g_R(·, p_i)`** (GNp2, l.2445-2449, the instance of the
cited existence theorem used in eq. `eq:greenfiber`): for every large `R` and every point `q₀`
of the fibre `π⁻¹(0)` there is a positive Dirichlet Green function of `S_R` with pole `q₀`. -/
theorem combQX_green_exists_at (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ q₀ : S, π q₀ = 0 →
      ∃ g : S → ℝ, combQX_IsGreenAt π R q₀ g := by
  have := combRS_noncompactSpace hπ
  have hπc : Continuous π := hπ.holo.continuous
  obtain ⟨R₂, hR₂⟩ := combRS_surfMax_sublevel_preconnected hπ
  refine ⟨max R₂ 1, fun R hR q₀ h0 ↦ ?_⟩
  have hR2 : R₂ ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := one_pos.trans_le ((le_max_right _ _).trans hR)
  obtain ⟨n, hn, K, hK⟩ := combQX_ge_local_form hπ h0
  obtain ⟨ρ, hρ, vc, hvc, hvcp⟩ := combQX_ge_cut hπ hR0 h0 hn hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := 1 / n with ha_def
  have ha : 0 < a := by positivity
  have han : a * n = 1 := by
    rw [ha_def]
    field_simp
  set e := chartAt ℂ q₀ with he
  have hq : q₀ ∈ e.source := mem_chart_source ℂ q₀
  set c := e q₀ with hc
  set U : Set S := combRS_sublevel π R \ {q₀} with hUdef
  have hSo : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπc
  have hUo : IsOpen U := hSo.sdiff isClosed_singleton
  have hq₀S : q₀ ∈ combRS_sublevel π R := by
    show π q₀ ∈ ball (0 : ℂ) R
    rw [h0]
    exact mem_ball_self hR0
  set g : S → ℝ := combRS_perronSup (combQX_ge_family π q₀ R a) with hgdef
  have h0F := combQX_ge_zero_mem hπ h0 R ha.le
  have hbdd := combQX_ge_bddAbove hπ hR0 h0 ha
  have hgv : ∀ v ∈ combQX_ge_family π q₀ R a, ∀ q ∈ U, v q ≤ g q := fun v hv q hq' ↦
    le_csSup (hbdd q hq') ⟨v, hv, rfl⟩
  have hg0 : ∀ q ∈ U, 0 ≤ g q := fun q hq' ↦ hgv _ h0F q hq'
  have hgB : ∀ q ∈ combRS_sublevel π R, π q ≠ 0 →
      g q ≤ a * (Real.log R - Real.log ‖π q‖) :=
    fun q hq' hq0 ↦ csSup_le ⟨_, ⟨_, h0F, rfl⟩⟩ (by
      rintro _ ⟨v, hv, rfl⟩
      exact combQX_ge_le_log hπ hR0 h0 ha hv q hq' hq0)
  have hharm : ∀ q ∈ U, combRS_MHarmonicAt g q := combQX_ge_perron_mharmonic hπ hR0 h0 ha
  -- the two-sided bound `g = -log |t| + O(1)` near `q₀`
  have hlowS : ∀ᶠ q in 𝓝[≠] q₀, Real.log ρ - Real.log ‖e q - c‖ ≤ g q := by
    filter_upwards [hvcp, self_mem_nhdsWithin, nhdsWithin_le_nhds (hSo.mem_nhds hq₀S)]
      with q hq' hqq hqS
    rw [← hq']
    exact hgv vc hvc q ⟨hqS, hqq⟩
  have hupS : ∀ᶠ q in 𝓝[≠] q₀, g q + Real.log ‖e q - c‖ ≤ a * Real.log R + a * K := by
    filter_upwards [hK, nhdsWithin_le_nhds (hSo.mem_nhds hq₀S)] with q hqK hqS
    have h1 := hgB q hqS hqK.1
    rw [mul_sub] at h1
    have h2 : n * Real.log ‖e q - c‖ ≤ Real.log ‖π q‖ + K := by
      linarith [neg_abs_le (Real.log ‖π q‖ - n * Real.log ‖e q - c‖)]
    have h3 : a * (n * Real.log ‖e q - c‖) ≤ a * Real.log ‖π q‖ + a * K := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h2 ha.le
    have h4 : a * (n * Real.log ‖e q - c‖) = Real.log ‖e q - c‖ := by
      rw [← mul_assoc, han, one_mul]
    linarith
  -- transport to the chart at `q₀`
  have hsymm : Tendsto e.symm (𝓝[≠] c) (𝓝[≠] q₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(combRS_surfMax_tendsto_chart_symm q₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (e.open_target.mem_nhds (mem_chart_target ℂ q₀))] with z hz0 hzt h
    apply hz0
    show z = c
    rw [← e.right_inv hzt, h]
  set u0 : ℂ → ℝ := fun z ↦ g (e.symm z) + Real.log ‖z - c‖ with hu0def
  have hP : ∀ᶠ z in 𝓝[≠] c, z ∈ e.target ∧ e.symm z ∈ U ∧ Real.log ρ ≤ u0 z ∧
      u0 z ≤ a * Real.log R + a * K := by
    filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (mem_chart_target ℂ q₀)),
      hsymm.eventually hlowS, hsymm.eventually hupS, hsymm.eventually self_mem_nhdsWithin,
      hsymm.eventually (nhdsWithin_le_nhds (hSo.mem_nhds hq₀S))] with z hzt hlo hup hne hS
    have hez : e (e.symm z) = z := e.right_inv hzt
    rw [hez] at hlo hup
    refine ⟨hzt, ⟨hS, hne⟩, ?_, ?_⟩
    · simp only [hu0def]
      linarith
    · exact hup
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.1 hP
  have hharm₁ : ∀ z ∈ ball c δ₁, z ≠ c → InnerProductSpace.HarmonicAt u0 z := by
    intro z hz hzc
    obtain ⟨hzt, hzU, -, -⟩ := hball ⟨hz, hzc⟩
    have hs : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w := by
      filter_upwards [e.open_target.mem_nhds hzt] with w hw
      exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q₀) hw
    have h1 : InnerProductSpace.HarmonicAt (g ∘ e.symm) z :=
      combRS_harmonicAt_comp_mharmonic g e.symm z hs (hharm _ hzU)
    have h2 : InnerProductSpace.HarmonicAt (fun y : ℂ ↦ Real.log ‖y - c‖) z :=
      (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.2 hzc)
    exact h1.add h2
  obtain ⟨w, hw, hwu⟩ := combRS_harmonic_removable hharm₁
    ⟨|Real.log ρ| + |a * Real.log R + a * K|, fun z hz hzc ↦ by
      obtain ⟨-, -, h1, h2⟩ := hball ⟨hz, hzc⟩
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log ρ), abs_nonneg (a * Real.log R + a * K)]
      · linarith [le_abs_self (a * Real.log R + a * K), abs_nonneg (Real.log ρ)]⟩
  refine ⟨g, fun q hq' hqq ↦ hharm q ⟨hq', hqq⟩, ?_, ?_, w ∘ e, ?_, ?_⟩
  · -- positivity by the strong minimum principle
    have hgc : ContinuousOn g U := fun q hq' ↦
      (combRS_continuousAt_of_mharmonicAt (hharm q hq')).continuousWithinAt
    obtain ⟨z₁, hz₁, hz₁0⟩ : ∃ z₁ : ℂ, z₁ ∈ ball c (min δ₁ ρ) ∧ z₁ ≠ c := by
      have h0' : ∀ᶠ z in 𝓝[≠] c, z ∈ ball c (min δ₁ ρ) :=
        nhdsWithin_le_nhds (ball_mem_nhds c (lt_min hδ₁ hρ))
      exact (h0'.and self_mem_nhdsWithin).exists
    obtain ⟨-, hq₁U, hz₁low, -⟩ := hball ⟨ball_subset_ball (min_le_left _ _) hz₁, hz₁0⟩
    have hgpos₁ : 0 < g (e.symm z₁) := by
      have hz₁ρ : ‖z₁ - c‖ < ρ := by
        have := (mem_ball.1 hz₁).trans_le (min_le_right _ _)
        rwa [dist_eq_norm] at this
      have h2 : Real.log ‖z₁ - c‖ < Real.log ρ :=
        Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hz₁0)) hz₁ρ
      simp only [hu0def] at hz₁low
      linarith
    have hpre : IsPreconnected U :=
      combRS_surfMax_isPreconnected_diff_singleton hSo (hR₂ R hR2).1 hq₀S
    have hsub : U ⊆ U ∩ g ⁻¹' Set.Ioi 0 := by
      refine hpre.subset_left_of_subset_union
        (hgc.isOpen_inter_preimage hUo isOpen_Ioi) isOpen_setOfPred_eventually_nhds
        (v := {x | ∀ᶠ y in 𝓝 x, g y = 0}) ?_ ?_ ⟨e.symm z₁, hq₁U, hq₁U, hgpos₁⟩
      · rw [Set.disjoint_left]
        rintro x ⟨-, hx⟩ hx'
        have hx0 : g x = 0 := hx'.self_of_nhds
        simp only [Set.mem_preimage, Set.mem_Ioi, hx0, lt_irrefl] at hx
      · intro x hx
        rcases (hg0 x hx).lt_or_eq with hlt | heq
        · exact Or.inl ⟨hx, hlt⟩
        · right
          have hloc : IsLocalMax (fun y ↦ -1 * g y) x := by
            filter_upwards [hUo.mem_nhds hx] with y hy
            have := hg0 y hy
            rw [← heq]
            linarith
          have h1 := combRS_greenSubh_eventually_eq_of_isLocalMax
            (combRS_mharmonicAt_const_mul (-1) (hharm x hx)) hloc
          show ∀ᶠ y in 𝓝 x, g y = 0
          filter_upwards [h1] with y hy
          rw [← heq] at hy
          linarith
    exact fun q hq' hqq ↦ (hsub ⟨hq', hqq⟩).2
  · -- boundary values
    intro q₁ hq₁
    have hq₁R : ‖π q₁‖ = R := by
      have hcl : q₁ ∈ π ⁻¹' closedBall (0 : ℂ) R :=
        closure_minimal (Set.preimage_mono ball_subset_closedBall)
          (isClosed_closedBall.preimage hπc) (frontier_subset_closure hq₁)
      rw [hSo.frontier_eq] at hq₁
      have hnot : ¬ ‖π q₁‖ < R := fun h ↦ hq₁.2 (mem_ball_zero_iff.2 h)
      exact le_antisymm (mem_closedBall_zero_iff.1 hcl) (not_lt.1 hnot)
    have hq₁0 : π q₁ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hq₁R
      linarith
    have hB : Tendsto (fun q ↦ a * (Real.log R - Real.log ‖π q‖))
        (𝓝[combRS_sublevel π R] q₁) (𝓝 0) := by
      have h1 := continuousAt_const (y := a) |>.mul ((continuousAt_const (y := Real.log R)).sub
        ((hπc.continuousAt (x := q₁)).norm.log (norm_ne_zero_iff.2 hq₁0)))
      have h2 : Tendsto (fun q ↦ a * (Real.log R - Real.log ‖π q‖)) (𝓝 q₁)
          (𝓝 (a * (Real.log R - Real.log ‖π q₁‖))) := h1.tendsto
      rw [hq₁R, sub_self, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ q in 𝓝[combRS_sublevel π R] q₁,
        q ∈ combRS_sublevel π R ∧ q ≠ q₀ ∧ π q ≠ 0 := by
      have h1 : ∀ᶠ q in 𝓝 q₁, π q ≠ 0 := hπc.continuousAt.eventually_ne hq₁0
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with q hq' hq0
      exact ⟨hq', fun h ↦ hq0 (by rw [h]; exact h0), hq0⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
    · filter_upwards [hev] with q hq' using hg0 q ⟨hq'.1, hq'.2.1⟩
    · filter_upwards [hev] with q hq' using hgB q hq'.1 hq'.2.2
  · exact combRS_greenSubh_mharmonicAt_comp_chart hq (hw c (mem_ball_self hδ₁))
  · have h1 : ∀ᶠ q in 𝓝 q₀, q ∈ e.source ∧ e q ∈ ball c δ₁ := by
      filter_upwards [e.open_source.mem_nhds hq,
        (e.continuousAt hq).preimage_mem_nhds (ball_mem_nhds c hδ₁)] with q h1 h2
      exact ⟨h1, h2⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1] with q hq' hqq
    have hzc : e q ≠ c := fun h ↦ hqq (e.injOn hq'.1 hq h)
    have h2 := hwu (e q) hq'.2 hzc
    show g q = -Real.log ‖e q - c‖ + w (e q)
    rw [h2]
    simp only [hu0def, e.left_inv hq'.1]
    ring

end

end Ising3D
