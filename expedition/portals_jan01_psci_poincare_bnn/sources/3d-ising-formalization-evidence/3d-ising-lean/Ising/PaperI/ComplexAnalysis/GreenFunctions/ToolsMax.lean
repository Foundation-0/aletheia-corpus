import Ising.PaperI.ComplexAnalysis.Coverings.Definitions

/-!
# Maximum principles for plane harmonic functions (helpers for `CombRSTools`)

* the strong local maximum principle, from `‖exp F‖ = exp (Re F)` and the maximum modulus
  principle (`Complex.norm_eventually_eq_of_isLocalMax`);
* the maximum principle on a bounded open set `V` with boundary condition `limsup ≤ 0` at every
  frontier point; the proof maximises `w` on the compact closure of a superlevel set and then
  the real part on the set of maximum points;
* the maximum principle with finitely many exceptional points, by subtracting
  `δ log (M / |p|)` with `p z = Π (z - e)`.
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

/-- **Strong local maximum principle.** A function harmonic near `z` with a local maximum at `z`
is constant near `z`. -/
theorem combRS_tools_eventually_eq_of_isLocalMax {u : ℂ → ℝ} {z : ℂ}
    (hu : InnerProductSpace.HarmonicAt u z) (hmax : IsLocalMax u z) :
    ∀ᶠ w in 𝓝 z, u w = u z := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (InnerProductSpace.isOpen_setOfPred_harmonicAt u) z hu
  obtain ⟨F, hFa, hFre⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := u) (z := z) (R := ε) (fun y hy ↦ hball hy)
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ (fun y ↦ Complex.exp (F y)) y := by
    filter_upwards [ball_mem_nhds z hε] with y hy
    exact (hFa y hy).differentiableAt.cexp
  have hnorm : ∀ y ∈ ball z ε, ‖Complex.exp (F y)‖ = Real.exp (u y) := by
    intro y hy
    rw [Complex.norm_exp]
    exact congrArg Real.exp (hFre hy)
  have hlm : IsLocalMax (norm ∘ fun y ↦ Complex.exp (F y)) z := by
    have h : ∀ᶠ y in 𝓝 z, ‖Complex.exp (F y)‖ ≤ ‖Complex.exp (F z)‖ := by
      filter_upwards [hmax, ball_mem_nhds z hε] with y hy1 hy2
      rw [hnorm y hy2, hnorm z (mem_ball_self hε)]
      exact Real.exp_le_exp.2 hy1
    exact h
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax hd hlm, ball_mem_nhds z hε]
    with y hy1 hy2
  rw [hnorm y hy2, hnorm z (mem_ball_self hε)] at hy1
  exact Real.exp_injective hy1

/-- **Maximum principle on a bounded open set.** If `w` is harmonic on the bounded open set `V`
and `limsup w ≤ 0` at every frontier point of `V` (approach from `V`), then `w ≤ 0` on `V`. -/
theorem combRS_tools_le_zero_of_frontier {V : Set ℂ} (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) {w : ℂ → ℝ}
    (hw : ∀ z ∈ V, InnerProductSpace.HarmonicAt w z)
    (hbd : ∀ ζ ∈ frontier V, ∀ ε > 0, ∀ᶠ z in 𝓝[V] ζ, w z < ε) :
    ∀ z ∈ V, w z ≤ 0 := by
  intro z1 hz1
  by_contra hpos
  push Not at hpos
  set a := w z1 with ha
  set A : Set ℂ := {z | z ∈ V ∧ a ≤ w z} with hA
  have hAV : A ⊆ V := fun z hz ↦ hz.1
  have hclA : closure A ⊆ V := by
    intro ζ hζ
    by_contra hζV
    have hfr : ζ ∈ frontier V := by
      rw [hV.frontier_eq]
      exact ⟨closure_mono hAV hζ, hζV⟩
    have hne : (𝓝[A] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ
    have hev2 : ∀ᶠ z in 𝓝[A] ζ, w z < a := nhdsWithin_mono ζ hAV (hbd ζ hfr a hpos)
    have hev3 : ∀ᶠ z in 𝓝[A] ζ, a ≤ w z := eventually_nhdsWithin_of_forall fun z hz ↦ hz.2
    obtain ⟨z, h1, h2⟩ := (hev2.and hev3).exists
    linarith
  have hK : IsCompact (closure A) := (hVb.subset hAV).isCompact_closure
  have hwc : ContinuousOn w (closure A) := fun z hz ↦
    (hw z (hclA hz)).1.continuousAt.continuousWithinAt
  have hz1A : z1 ∈ closure A := subset_closure ⟨hz1, le_refl _⟩
  obtain ⟨zs, hzs, hmax⟩ := hK.exists_isMaxOn ⟨z1, hz1A⟩ hwc
  have hSV : ∀ z ∈ V, w z ≤ w zs := by
    intro z hz
    by_cases h : a ≤ w z
    · exact hmax (subset_closure ⟨hz, h⟩)
    · push Not at h
      have : a ≤ w zs := hmax hz1A
      linarith
  have hMcl : IsClosed (closure A ∩ w ⁻¹' {w zs}) :=
    hwc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hMc : IsCompact (closure A ∩ w ⁻¹' {w zs}) :=
    hK.of_isClosed_subset hMcl Set.inter_subset_left
  obtain ⟨z0, hz0, hz0max⟩ :=
    hMc.exists_isMaxOn ⟨zs, hzs, rfl⟩ Complex.continuous_re.continuousOn
  have hz0V : z0 ∈ V := hclA hz0.1
  have hwz0 : w z0 = w zs := hz0.2
  have hloc : IsLocalMax w z0 := by
    have h : ∀ᶠ y in 𝓝 z0, w y ≤ w z0 := by
      filter_upwards [hV.mem_nhds hz0V] with y hy
      rw [hwz0]
      exact hSV y hy
    exact h
  have hev := (combRS_tools_eventually_eq_of_isLocalMax (hw z0 hz0V) hloc).and
    (hV.mem_nhds hz0V)
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 hev
  set y : ℂ := z0 + ((η / 2 : ℝ) : ℂ) with hy
  have hyd : dist y z0 < η := by
    rw [hy, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  obtain ⟨hy1, hy2⟩ := hηball hyd
  have hyA : y ∈ A := by
    refine ⟨hy2, ?_⟩
    rw [hy1, hwz0]
    exact hmax hz1A
  have hyM : y ∈ closure A ∩ w ⁻¹' {w zs} := ⟨subset_closure hyA, by
    show w y = w zs
    rw [hy1, hwz0]⟩
  have hre : y.re ≤ z0.re := hz0max hyM
  rw [hy, Complex.add_re, Complex.ofReal_re] at hre
  linarith

/-- **Maximum principle with finitely many exceptional points.** Let `U` be bounded and open,
`E` finite, `u` harmonic on `U \ E` and bounded above near every point of `E ∩ U`, with
`limsup u ≤ 0` at every frontier point of `U` (approach from `U \ E`). Then `u ≤ 0` on `U \ E`.
The proof applies `combRS_tools_le_zero_of_frontier` to `u + δ log (|p| / M)`, where
`p z = Π_{e ∈ E ∩ U} (z - e)` and `|p| ≤ M` on `U`, and lets `δ → 0`. -/
theorem combRS_tools_le_zero_of_finite {U : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {E : Set ℂ} (hE : E.Finite) {u : ℂ → ℝ}
    (hu : ∀ z ∈ U \ E, InnerProductSpace.HarmonicAt u z)
    (hbdd : ∀ e ∈ E ∩ U, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] e, u z ≤ C)
    (hbd : ∀ ζ ∈ frontier U, ∀ ε > 0, ∀ᶠ z in 𝓝[U \ E] ζ, u z < ε) :
    ∀ z ∈ U \ E, u z ≤ 0 := by
  have hEU : (E ∩ U).Finite := hE.subset Set.inter_subset_left
  set F : Finset ℂ := hEU.toFinset with hF
  set p : ℂ → ℂ := fun z ↦ ∏ e ∈ F, (z - e) with hp
  have hpc : Continuous p := by fun_prop
  have hpa : ∀ z, AnalyticAt ℂ p z := fun z ↦
    Finset.analyticAt_fun_prod F fun e _ ↦ analyticAt_id.sub analyticAt_const
  have hp0 : ∀ z ∉ E, p z ≠ 0 := by
    intro z hz
    rw [hp, Finset.prod_ne_zero_iff]
    intro e he
    rw [hF, Set.Finite.mem_toFinset] at he
    exact sub_ne_zero.2 fun h ↦ hz (h ▸ he.1)
  have hpe : ∀ e ∈ E ∩ U, p e = 0 := fun e he ↦
    Finset.prod_eq_zero ((Set.Finite.mem_toFinset hEU).2 he) (sub_self e)
  obtain ⟨M, hM⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hpc.norm.continuousOn
  set M' : ℝ := max M 1 with hM'
  have hM'pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlogp : ∀ z ∈ U \ E, Real.log ‖p z‖ ≤ Real.log M' := by
    intro z hz
    apply Real.log_le_log (norm_pos_iff.2 (hp0 z hz.2))
    have := hM z (subset_closure hz.1)
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)
  have hV : IsOpen (U \ E) := hU.sdiff hE.isClosed
  have hVb : Bornology.IsBounded (U \ E) := hUb.subset Set.sdiff_subset
  have key : ∀ δ > 0, ∀ z ∈ U \ E,
      u z + δ * Real.log ‖p z‖ - δ * Real.log M' ≤ 0 := by
    intro δ hδ
    apply combRS_tools_le_zero_of_frontier hV hVb
    · intro z hz
      have h2 : InnerProductSpace.HarmonicAt (fun y ↦ Real.log ‖p y‖) z :=
        (hpa z).harmonicAt_log_norm (hp0 z hz.2)
      have h3 := ((hu z hz).add (h2.const_smul (c := δ))).sub
        (InnerProductSpace.harmonicAt_const (x := z) (δ * Real.log M'))
      exact h3
    · intro ζ hζ ε hε
      rw [hV.frontier_eq] at hζ
      obtain ⟨hcl, hnot⟩ := hζ
      by_cases hζU : ζ ∈ U
      · have hζE : ζ ∈ E := by
          by_contra h
          exact hnot ⟨hζU, h⟩
        obtain ⟨C, hC⟩ := hbdd ζ ⟨hζE, hζU⟩
        have hle : 𝓝[U \ E] ζ ≤ 𝓝[≠] ζ := nhdsWithin_mono ζ fun z hz h ↦ hz.2 (h ▸ hζE)
        set L0 : ℝ := (ε - C + δ * Real.log M') / δ with hL0
        have hpt : Tendsto (fun z ↦ ‖p z‖) (𝓝 ζ) (𝓝 0) := by
          have := (hpc.norm.tendsto ζ)
          rwa [hpe ζ ⟨hζE, hζU⟩, norm_zero] at this
        have hsmall : ∀ᶠ z in 𝓝 ζ, ‖p z‖ < Real.exp L0 :=
          hpt.eventually (gt_mem_nhds (Real.exp_pos L0))
        filter_upwards [hle hC, nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin]
          with z hz1 hz2 hz3
        have hlt : Real.log ‖p z‖ < L0 :=
          (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (hp0 z hz3.2))).2 hz2
        have hδL : δ * Real.log ‖p z‖ < δ * L0 := mul_lt_mul_of_pos_left hlt hδ
        have hδL0 : δ * L0 = ε - C + δ * Real.log M' := by
          rw [hL0]
          field_simp
        linarith
      · have hfU : ζ ∈ frontier U := by
          rw [hU.frontier_eq]
          exact ⟨closure_mono Set.sdiff_subset hcl, hζU⟩
        filter_upwards [hbd ζ hfU ε hε, self_mem_nhdsWithin] with z hz1 hz2
        have := mul_le_mul_of_nonneg_left (hlogp z hz2) hδ.le
        linarith
  intro z hz
  by_contra hpos
  push Not at hpos
  set Λ : ℝ := |Real.log M' - Real.log ‖p z‖| + 1 with hΛ
  have hΛpos : 0 < Λ := by positivity
  have h1 := key (u z / (2 * Λ)) (by positivity) z hz
  have h2 : u z / (2 * Λ) * (Real.log M' - Real.log ‖p z‖) ≤ u z / (2 * Λ) * Λ := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := le_abs_self (Real.log M' - Real.log ‖p z‖)
    linarith
  have h3 : u z / (2 * Λ) * Λ = u z / 2 := by
    field_simp
  nlinarith

end

end Ising3D
