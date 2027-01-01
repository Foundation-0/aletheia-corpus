import Ising.PaperI.ComplexAnalysis.Coverings.SurfMax

/-!
# Stage G2: Harnack along chains and the upper bound of a fibre sum

`manuscript/ising_obstructions_combined.tex` l.2460-2473 (the Harnack step of Lemma `lem:green`).
All three statements are proved here from the upstream interfaces of `CombRSTools`,
`CombRSSurfChart` and `CombRSSurfMax`.

Proofs.
* `combRS_greenLower_harnack_local`: in the preferred chart `e` at `y` choose a closed disc of
  radius `ρ/2` inside `e.target ∩ e.symm⁻¹(Ω)`; `v ∘ e.symm` is harmonic there
  (`combRS_harmonicAt_comp_mharmonic`, `mdifferentiableAt_atlas_symm`) and nonnegative, so
  `combRS_harnack_disc` gives the constant `64` on the preimage of the disc of radius `ρ/8`.
* `combRS_harnack_compact`: the relation "`v a ≤ C v b` for all positive harmonic `v`, some
  `C > 0`" is transitive and holds near the diagonal, hence on all of the connected `Ω`
  (`IsPreconnected.induction₂'`); compactness of `K ×ˢ K` (`IsCompact.induction_on`) makes the
  constant uniform.
* `combRS_green_mean`: `combRS_local_coord` at `p` gives `δ` and `s`, and `R₁ = δ`; the function
  equal to `g(s z) + log |z|` for `z ≠ 0` and to `r` at `0` is harmonic on `ball 0 δ` (it agrees
  with `u ∘ s` near `0`); the mean value property
  (`InnerProductSpace.HarmonicOnNhd.circleAverage_eq`) gives `avg_ε (g ∘ s) = r - log ε`.
* `combRS_fiberSum_le_regular` (the Harnack step): `ε = δ/2`, a regular `z₀ ∈ (0, 1)` outside the
  finitely many non-regular values in the closed unit disc (`combRS_nonRegular_finite`);
  `K = π⁻¹(z₀) ∪ s(sphere 0 ε)` is a compact subset of `Ω = S_{R₀} \ {p}`, connected for `R₀`
  large (`combRS_sublevel_diff_connected`); for `R ≥ R₀` the Green function `g` of `S_R` is
  positive harmonic on `Ω`, so `g(q) ≤ C avg_ε (g ∘ s) = C (r - log ε)` for `q ∈ π⁻¹(z₀)`; with
  at most `d` fibre points, `N_g(z₀) ≤ (d + 1) C (r - log ε)`, i.e. `A = (d + 1) C`,
  `B = -log ε`.
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] [ConnectedSpace S] in
/-- **Local Harnack inequality on a surface**: every point `y` of an open set `Ω` has a
neighbourhood `U` such that `v a ≤ 64 v b` for all `a, b ∈ U` and every positive harmonic `v`
on `Ω` (a chart disc about `y` and `combRS_harnack_disc`). -/
theorem combRS_greenLower_harnack_local {Ω : Set S} (hΩ : IsOpen Ω) {y : S} (hy : y ∈ Ω) :
    ∃ U ∈ 𝓝 y, ∀ v : S → ℝ, (∀ q ∈ Ω, combRS_MHarmonicAt v q) → (∀ q ∈ Ω, 0 < v q) →
      ∀ a ∈ U, ∀ b ∈ U, v a ≤ 64 * v b := by
  set e := chartAt ℂ y with he
  have hys : y ∈ e.source := mem_chart_source ℂ y
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' Ω) := e.isOpen_inter_preimage_symm hΩ
  have hmem : e y ∈ e.target ∩ e.symm ⁻¹' Ω :=
    ⟨e.map_source hys, by simpa [e.left_inv hys] using hy⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO (e y) hmem
  have hcb : closedBall (e y) (ρ / 2) ⊆ e.target ∩ e.symm ⁻¹' Ω :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hball
  refine ⟨e.source ∩ e ⁻¹' ball (e y) (ρ / 2 / 4),
    inter_mem (e.open_source.mem_nhds hys)
      ((e.continuousAt hys).preimage_mem_nhds (ball_mem_nhds _ (by positivity))), ?_⟩
  intro v hv hpos a ha b hb
  have hw : InnerProductSpace.HarmonicOnNhd (v ∘ e.symm) (closedBall (e y) (ρ / 2)) := by
    intro z hz
    have hzt := hcb hz
    refine combRS_harmonicAt_comp_mharmonic v e.symm z ?_ (hv _ hzt.2)
    exact Filter.eventually_of_mem (e.open_target.mem_nhds hzt.1) fun z' hz' ↦
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hz'
  have hw0 : ∀ z ∈ closedBall (e y) (ρ / 2), 0 ≤ (v ∘ e.symm) z :=
    fun z hz ↦ (hpos _ (hcb hz).2).le
  have key := combRS_harnack_disc hw hw0 (ball_subset_closedBall ha.2)
    (ball_subset_closedBall hb.2)
  simpa [Function.comp, e.left_inv ha.1, e.left_inv hb.1] using key

omit [T2Space S] [ConnectedSpace S] in
/-- **Harnack inequality on a compact subset of a connected open set** (l.2460-2462): there is
`C > 0` such that `v q ≤ C v q'` for all `q, q' ∈ K` and every positive harmonic `v` on `Ω`. -/
theorem combRS_harnack_compact {Ω : Set S} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) {K : Set S}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : S → ℝ, (∀ q ∈ Ω, combRS_MHarmonicAt v q) → (∀ q ∈ Ω, 0 < v q) →
      ∀ q ∈ K, ∀ q' ∈ K, v q ≤ C * v q' := by
  set H : (S → ℝ) → Prop := fun v ↦ (∀ q ∈ Ω, combRS_MHarmonicAt v q) ∧ ∀ q ∈ Ω, 0 < v q
    with hH
  have hchain : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ C : ℝ, 0 < C ∧ ∀ v, H v → v a ≤ C * v b := by
    intro a ha b hb
    refine hΩc.isPreconnected.induction₂'
      (fun a b ↦ ∃ C : ℝ, 0 < C ∧ ∀ v, H v → v a ≤ C * v b) (fun y hy ↦ ?_) ?_ ha hb
    · obtain ⟨U, hU, hUv⟩ := combRS_greenLower_harnack_local hΩ hy
      filter_upwards [nhdsWithin_le_nhds hU] with x hx
      exact ⟨⟨64, by norm_num, fun v hv ↦ hUv v hv.1 hv.2 y (mem_of_mem_nhds hU) x hx⟩,
        ⟨64, by norm_num, fun v hv ↦ hUv v hv.1 hv.2 x hx y (mem_of_mem_nhds hU)⟩⟩
    · rintro x y z - - - ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
      refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun v hv ↦ ?_⟩
      calc v x ≤ C₁ * v y := h₁ v hv
        _ ≤ C₁ * (C₂ * v z) := by gcongr; exact h₂ v hv
        _ = C₁ * C₂ * v z := by ring
  obtain ⟨C, hC, hCv⟩ : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K ×ˢ K, x ∈ K ×ˢ K → ∀ v, H v →
      v x.1 ≤ C * v x.2 := by
    refine (hK.prod hK).induction_on
      (p := fun s ↦ ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, x ∈ K ×ˢ K → ∀ v, H v → v x.1 ≤ C * v x.2)
      ⟨1, one_pos, fun x hx ↦ absurd hx (Set.notMem_empty x)⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC, h⟩
      exact ⟨C, hC, fun x hx ↦ h x (hst hx)⟩
    · rintro s t ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
      refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun x hx hxK v hv ↦ ?_⟩
      have h0 : 0 ≤ v x.2 := (hv.2 x.2 (hKΩ hxK.2)).le
      rcases hx with hx | hx
      · calc v x.1 ≤ C₁ * v x.2 := h₁ x hx hxK v hv
          _ ≤ max C₁ C₂ * v x.2 := by gcongr; exact le_max_left _ _
      · calc v x.1 ≤ C₂ * v x.2 := h₂ x hx hxK v hv
          _ ≤ max C₁ C₂ * v x.2 := by gcongr; exact le_max_right _ _
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      obtain ⟨C, hC, hab⟩ := hchain a (hKΩ ha) b (hKΩ hb)
      obtain ⟨Ua, hUa, hUav⟩ := combRS_greenLower_harnack_local hΩ (hKΩ ha)
      obtain ⟨Ub, hUb, hUbv⟩ := combRS_greenLower_harnack_local hΩ (hKΩ hb)
      refine ⟨Ua ×ˢ Ub, nhdsWithin_le_nhds (prod_mem_nhds hUa hUb), 64 * C * 64,
        by positivity, fun x hx _ v hv ↦ ?_⟩
      calc v x.1 ≤ 64 * v a := hUav v hv.1 hv.2 x.1 hx.1 a (mem_of_mem_nhds hUa)
        _ ≤ 64 * (C * v b) := by gcongr; exact hab v hv
        _ ≤ 64 * (C * (64 * v x.2)) := by
          gcongr; exact hUbv v hv.1 hv.2 b (mem_of_mem_nhds hUb) x.2 hx.2
        _ = 64 * C * 64 * v x.2 := by ring
  exact ⟨C, hC, fun v hv₁ hv₂ q hq q' hq' ↦
    hCv (q, q') ⟨hq, hq'⟩ ⟨hq, hq'⟩ v ⟨hv₁, hv₂⟩⟩

omit [T2Space S] [ConnectedSpace S] in
/-- **Mean value of a Green function on a small circle about `p`** (l.2463-2467): in the
coordinate `z = π` (local inverse `s` of `π` at `p`), the average of `g` over `|z| = ε` equals
`r - log ε`, for every Green function of `S_R` with regular part `r`, `R` large, `ε < δ`. -/
theorem combRS_green_mean (hπ : combRS_CoverData π p) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : ℂ → S, s 0 = p ∧
      (∀ z ∈ ball (0 : ℂ) δ, π (s z) = z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s z) ∧
      ∃ R₁ : ℝ, ∀ R : ℝ, R₁ ≤ R → ∀ (g : S → ℝ) (r : ℝ), combRS_IsGreenFn π p R g r →
        ∀ ε : ℝ, 0 < ε → ε < δ → Real.circleAverage (g ∘ s) 0 ε = r - Real.log ε := by
  have hd : ∀ᶠ q in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π q :=
    Eventually.of_forall fun q ↦ hπ.holo q
  obtain ⟨δ, hδ, s, hs0, hs, -⟩ := combRS_local_coord π p hd hπ.unram
  rw [hπ.over0] at hs0 hs
  refine ⟨δ, hδ, s, hs0, hs, δ, fun R hR g r hg ε hε hεδ ↦ ?_⟩
  obtain ⟨hharm, -, -, u, hu, hur, hgu⟩ := hg
  have hsd : ∀ z ∈ ball (0 : ℂ) δ, ∀ᶠ z' in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s z' :=
    fun z hz ↦ Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun z' hz' ↦ (hs z' hz').2
  have hsp : ∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → s z ≠ p := fun z hz hz0 hzp ↦
    hz0 (by rw [← (hs z hz).1, hzp, hπ.over0])
  have hsR : ∀ z ∈ ball (0 : ℂ) δ, s z ∈ combRS_sublevel π R := fun z hz ↦ by
    simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff, (hs z hz).1]
    exact lt_of_lt_of_le (mem_ball_zero_iff.1 hz) hR
  set h : ℂ → ℝ := fun z ↦ if z = 0 then r else g (s z) + Real.log ‖z‖ with hh
  have hharm' : InnerProductSpace.HarmonicOnNhd h (ball 0 δ) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hus : InnerProductSpace.HarmonicAt (u ∘ s) 0 :=
        combRS_harmonicAt_comp_mharmonic u s 0 (hsd 0 hz) (by rwa [hs0])
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hus
      have hcont : ContinuousAt s 0 := (hs 0 hz).2.continuousAt
      have htend : Tendsto s (𝓝[≠] 0) (𝓝[≠] p) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s
          (hs0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin]
          with z hzb hz0
        exact hsp z hzb hz0
      have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (u ∘ s) z = h z := by
        filter_upwards [htend.eventually hgu, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz),
          self_mem_nhdsWithin] with z hgz hzb hz0
        simp only [Function.comp, hh, (show z ≠ 0 from hz0), ↓reduceIte, hgz, (hs z hzb).1]
        ring
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with z hz'
      by_cases hz0 : z = 0
      · subst hz0
        simp [hh, hs0, hur]
      · exact hz' hz0
    · have hg' : InnerProductSpace.HarmonicAt (fun z ↦ g (s z) + Real.log ‖z‖) z :=
        (combRS_harmonicAt_comp_mharmonic g s z (hsd z hz)
          (hharm (s z) (hsR z hz) (hsp z hz hz0))).add
          (analyticAt_id.harmonicAt_log_norm hz0)
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 hg'
      filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
      simp [hh, show w ≠ 0 from hw]
  have hcb : closedBall (0 : ℂ) |ε| ⊆ ball 0 δ := by
    rw [abs_of_pos hε]; exact closedBall_subset_ball hεδ
  have hmean := (hharm'.mono hcb).circleAverage_eq
  have hint : CircleIntegrable h 0 ε :=
    ((hharm'.mono hcb).continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have heq : Set.EqOn (g ∘ s) (fun z ↦ h z - Real.log ε) (sphere 0 |ε|) := by
    intro z hz
    have hz' : ‖z‖ = ε := by simpa [abs_of_pos hε] using hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz'; linarith
    simp [hh, hz0, hz']
  rw [Real.circleAverage_congr_sphere heq, Real.circleAverage_fun_sub hint
    (circleIntegrable_const _ _ _), hmean, Real.circleAverage_const]
  simp [hh]

/-- **Upper bound of a fibre sum by the regular part** (the Harnack step, l.2460-2471). There are
a regular value `z₀` with `0 < |z₀| < 1` and constants `A > 0`, `B`, `R₀` such that
`N_g(z₀) ≤ A (r + B)` for every Green function `g` of `S_R` with regular part `r`, `R ≥ R₀`. -/
theorem combRS_fiberSum_le_regular (hπ : combRS_CoverData π p) :
    ∃ z₀ : ℂ, z₀ ≠ 0 ∧ ‖z₀‖ < 1 ∧ combRS_RegularValue π z₀ ∧
      ∃ A : ℝ, 0 < A ∧ ∃ B R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
        ∀ (g : S → ℝ) (r : ℝ), combRS_IsGreenFn π p R g r →
          combRS_fiberSum π g z₀ ≤ A * (r + B) := by
  obtain ⟨δ, hδ, s, -, hs, R₁, hmean⟩ := combRS_green_mean hπ
  obtain ⟨Rc, hRc⟩ := combRS_sublevel_diff_connected hπ
  obtain ⟨d, hd⟩ := hπ.finDeg
  obtain ⟨z₀, hz₀0, hz₀1, hreg⟩ :
      ∃ z₀ : ℂ, z₀ ≠ 0 ∧ ‖z₀‖ < 1 ∧ combRS_RegularValue π z₀ := by
    have hF' : (Complex.ofReal ⁻¹'
        {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ ¬ combRS_RegularValue π z}).Finite :=
      (combRS_nonRegular_finite hπ 1).preimage Complex.ofReal_injective.injOn
    obtain ⟨t, ht, htF⟩ := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).exists_notMem_finite hF'
    refine ⟨t, by exact_mod_cast ht.1.ne', by simpa [abs_of_pos ht.1] using ht.2, ?_⟩
    by_contra hnr
    exact htF ⟨by simpa [abs_of_pos ht.1] using ht.2.le, hnr⟩
  set ε : ℝ := δ / 2 with hε
  have hε0 : 0 < ε := half_pos hδ
  have hεδ : ε < δ := half_lt_self hδ
  set R₀ : ℝ := max (max Rc R₁) (max 1 δ) with hR₀
  set Ω : Set S := combRS_sublevel π R₀ \ {p} with hΩ
  have hsph : sphere (0 : ℂ) ε ⊆ ball 0 δ := sphere_subset_closedBall.trans
    (closedBall_subset_ball hεδ)
  have hsc : ContinuousOn s (sphere 0 ε) := fun z hz ↦
    (hs z (hsph hz)).2.continuousAt.continuousWithinAt
  have hΩo : IsOpen Ω :=
    (isOpen_ball.preimage hπ.holo.continuous).sdiff isClosed_singleton
  have hΩc : IsConnected Ω := hRc R₀ ((le_max_left _ _).trans (le_max_left _ _))
  have hKc : IsCompact (π ⁻¹' {z₀} ∪ s '' sphere (0 : ℂ) ε) :=
    (hπ.proper.isCompact_preimage isCompact_singleton).union
      ((isCompact_sphere 0 ε).image_of_continuousOn hsc)
  have hKΩ : π ⁻¹' {z₀} ∪ s '' sphere (0 : ℂ) ε ⊆ Ω := by
    rintro q (hq | ⟨z, hz, rfl⟩)
    · refine ⟨?_, ?_⟩
      · simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff]
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hq
        rw [hq]
        exact hz₀1.trans_le ((le_max_left _ _).trans (le_max_right _ _))
      · rintro rfl
        rw [Set.mem_preimage, Set.mem_singleton_iff, hπ.over0] at hq
        exact hz₀0 hq.symm
    · have hz' : ‖z‖ = ε := by simpa using hz
      refine ⟨?_, ?_⟩
      · simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff, (hs z (hsph hz)).1]
        rw [hz']
        exact hεδ.trans_le ((le_max_right _ _).trans (le_max_right _ _))
      · intro hzp
        rw [Set.mem_singleton_iff] at hzp
        have := (hs z (hsph hz)).1
        rw [hzp, hπ.over0] at this
        rw [← this] at hz'
        simp at hz'
        linarith
  obtain ⟨C, hC, hH⟩ := combRS_harnack_compact hΩo hΩc hKc hKΩ
  refine ⟨z₀, hz₀0, hz₀1, hreg, (d + 1) * C, by positivity, -Real.log ε, R₀,
    fun R hR g r hg ↦ ?_⟩
  have hmean' := hmean R (((le_max_right _ _).trans (le_max_left _ _)).trans hR) g r hg ε
    hε0 hεδ
  obtain ⟨hharm, hpos, -, -⟩ := hg
  have hΩR : Ω ⊆ combRS_sublevel π R \ {p} := by
    rintro q ⟨hq, hqp⟩
    refine ⟨?_, hqp⟩
    simp only [combRS_sublevel, Set.mem_preimage, mem_ball_zero_iff] at hq ⊢
    exact hq.trans_le hR
  have hgH : ∀ q ∈ Ω, combRS_MHarmonicAt g q := fun q hq ↦ hharm q (hΩR hq).1 (hΩR hq).2
  have hgP : ∀ q ∈ Ω, 0 < g q := fun q hq ↦ hpos q (hΩR hq).1 (hΩR hq).2
  have hint : CircleIntegrable (g ∘ s) 0 ε := by
    refine ContinuousOn.circleIntegrable' ?_
    rw [abs_of_pos hε0]
    intro z hz
    have hsK : s z ∈ Ω := hKΩ (Or.inr ⟨z, hz, rfl⟩)
    exact ((combRS_continuousAt_of_mharmonicAt (hgH _ hsK)).comp
      (hs z (hsph hz)).2.continuousAt).continuousWithinAt
  have hle : ∀ q ∈ π ⁻¹' {z₀}, g q ≤ C * (r - Real.log ε) := by
    intro q hq
    have hqK : q ∈ π ⁻¹' {z₀} ∪ s '' sphere (0 : ℂ) ε := Or.inl hq
    have hav : g q / C ≤ Real.circleAverage (g ∘ s) 0 ε := by
      calc g q / C = Real.circleAverage (fun _ ↦ g q / C) 0 ε :=
            (Real.circleAverage_const _ _ _).symm
        _ ≤ Real.circleAverage (g ∘ s) 0 ε := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hint fun z hz ↦ ?_
          rw [abs_of_pos hε0] at hz
          rw [div_le_iff₀ hC, Function.comp_apply, mul_comm]
          exact hH g hgH hgP q hqK (s z) (Or.inr ⟨z, hz, rfl⟩)
    rw [hmean', div_le_iff₀ hC] at hav
    linarith
  have hnn : 0 ≤ r - Real.log ε := by
    rw [← hmean']
    refine Real.circleAverage_nonneg_of_nonneg fun z hz ↦ ?_
    rw [abs_of_pos hε0] at hz
    exact (hgP _ (hKΩ (Or.inr ⟨z, hz, rfl⟩))).le
  have hfin : (π ⁻¹' {z₀}).Finite := Set.finite_of_encard_le_coe (hd z₀)
  have hcard : (hfin.toFinset.card : ℝ) ≤ d := by
    have := hd z₀
    rw [hfin.encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  unfold combRS_fiberSum
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ∑ q ∈ hfin.toFinset, g q ≤ ∑ _q ∈ hfin.toFinset, C * (r - Real.log ε) :=
        Finset.sum_le_sum fun q hq ↦ hle q (hfin.mem_toFinset.1 hq)
    _ = hfin.toFinset.card * (C * (r - Real.log ε)) := by simp
    _ ≤ (d + 1) * (C * (r - Real.log ε)) := by gcongr; linarith
    _ = (d + 1) * C * (r + -Real.log ε) := by ring

end

end Ising3D
