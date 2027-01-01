import Ising.PaperI.ComplexAnalysis.Coverings.SurfMax

/-!
# Stage G3: the leading-coefficient bound and uniqueness of the Green function

`manuscript/ising_obstructions_combined.tex` l.2475-2486 (`|a| ≤ M e^{-k r_R}`) and the
uniqueness implicit in "the positive Dirichlet Green function" (l.2433). All three statements are
proved from the upstream interfaces (`CombRSSurfChart.lean`, `CombRSSurfMax.lean`).

Routes.
* `combRS_schwarz_pointwise`: let `Φ = ‖h‖ e^{k g}` off `p` and `Φ p = ‖φ 0‖ e^{k r}`. Near `p`,
  off `p`, `Φ = ‖φ(π)‖ e^{k u}` (`hlead`; `π ≠ 0` off `p` near `p` because `π` is a local
  coordinate there, `combRS_local_coord`), so `Φ` is continuous on `S_R`. On the open set
  `W = S_R ∩ {Φ ≠ 0}` the function `log Φ` is harmonic: it is `log ‖h‖ + k g` off `p` and
  `log ‖φ(π)‖ + k u` near `p`. At a frontier point of `W` inside `S_R` the function `Φ` tends
  to `0`; at a frontier point of `S_R` it is at most `M e^{k g}` with `g → 0`. The maximum
  principle `combRS_mharmonic_le_of_tendsto` (with `combRS_noncompactSpace`) gives
  `log Φ ≤ log M` on `W`; off `W` the bound is trivial.
* `combRS_schwarz_limit`: as `q → p`, `‖h q‖ e^{k g q} = ‖φ(π q)‖ e^{k u(q)} → ‖φ 0‖ e^{k r}`
  (continuity of `u` at `p`, `combRS_continuousAt_of_mharmonicAt`; `p` is not isolated since a
  local inverse of `π` maps a punctured disc into `S \ {p}`), so `‖φ 0‖ e^{k r} ≤ M`.
* `combRS_green_unique`: `w = g' - g` agrees near `p` with `u' - u`, so with the value `r' - r`
  at `p` it is harmonic on `S_R`; it tends to `0` at the frontier; `combRS_mharmonic_le_of_tendsto`
  applied to `±w` on `S_R` (compact closure by `combRS_isCompact_closure_sublevel`) gives `w = 0`.
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- For `R > 0` the sublevel set `S_R` is open and contains the point `p` over `0`. -/
theorem combRS_greenSchwarz_sublevel (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) :
    IsOpen (combRS_sublevel π R) ∧ p ∈ combRS_sublevel π R := by
  refine ⟨hπ.holo.continuous.isOpen_preimage _ isOpen_ball, ?_⟩
  simp [combRS_sublevel, hπ.over0, hR]

omit [T2Space S] [ConnectedSpace S] in
/-- Near the unramified point `p` the projection `π` vanishes only at `p` (`π` is a local
coordinate at `p`). -/
theorem combRS_greenSchwarz_proj_ne (hπ : combRS_CoverData π p) :
    ∀ᶠ y in 𝓝 p, y ≠ p → π y ≠ 0 := by
  obtain ⟨δ, hδ, s, hs0, hs, hso⟩ :=
    combRS_local_coord π p (Eventually.of_forall fun q ↦ hπ.holo q) hπ.unram
  have hp : p ∈ s '' ball (π p) δ := ⟨π p, mem_ball_self hδ, hs0⟩
  filter_upwards [hso.mem_nhds hp] with y hy hyp hπy
  obtain ⟨z, hz, rfl⟩ := hy
  have hz0 : z = π p := by rw [← (hs z hz).1, hπy, hπ.over0]
  exact hyp (by rw [hz0]; exact hs0)

omit [T2Space S] [ConnectedSpace S] in
/-- The unramified point `p` is not isolated in `S`. -/
theorem combRS_greenSchwarz_neBot (hπ : combRS_CoverData π p) : (𝓝[≠] p).NeBot := by
  obtain ⟨δ, hδ, s, hs0, hs, -⟩ :=
    combRS_local_coord π p (Eventually.of_forall fun q ↦ hπ.holo q) hπ.unram
  have hsc : ContinuousAt s (π p) := (hs (π p) (mem_ball_self hδ)).2.continuousAt
  have hmap : Tendsto s (𝓝[≠] (π p)) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [hs0] using hsc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hδ)]
        with z hz hzb hsz
      apply hz
      show z = π p
      rw [← (hs z hzb).1, hsz]
  exact hmap.neBot

omit [T2Space S] [ConnectedSpace S] in
/-- Near `p`, off `p`: if `h = πᵏ φ(π)` and `g = -log |π| + u`, then
`‖h‖ e^{k g} = ‖φ(π)‖ e^{k u}`. -/
theorem combRS_greenSchwarz_local_eq (hπ : combRS_CoverData π p) {g u : S → ℝ} {h : S → ℂ}
    {k : ℕ} {φ : ℂ → ℂ} (hgu : ∀ᶠ q in 𝓝[≠] p, g q = -Real.log ‖π q‖ + u q)
    (hlead : ∀ᶠ q in 𝓝 p, h q = π q ^ k * φ (π q)) :
    ∀ᶠ y in 𝓝 p, y ≠ p → ‖h y‖ * Real.exp (k * g y) = ‖φ (π y)‖ * Real.exp (k * u y) := by
  filter_upwards [combRS_greenSchwarz_proj_ne hπ, hlead, eventually_nhdsWithin_iff.mp hgu]
    with y h1 h2 h3 hyp
  have ha : 0 < ‖π y‖ := norm_pos_iff.mpr (h1 hyp)
  rw [h2, h3 hyp, norm_mul, norm_pow, mul_add, Real.exp_add, mul_neg, ← Real.log_pow,
    Real.exp_neg, Real.exp_log (pow_pos ha k)]
  field_simp

/-- **Maximum principle for `log |h| + k g`** (l.2476-2485). If `g` is a Green function of `S_R`
with pole `p`, `h` is holomorphic on a neighbourhood `U` of `closure S_R` with `‖h‖ ≤ M` there and
`h = πᵏ φ(π)` near `p`, then `‖h q‖ e^{k g(q)} ≤ M` on `S_R \ {p}`. -/
theorem combRS_schwarz_pointwise (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {g : S → ℝ} {r : ℝ} (hg : combRS_IsGreenFn π p R g r) (h : S → ℂ) (U : Set S)
    (hU : IsOpen U) (hUR : closure (combRS_sublevel π R) ⊆ U)
    (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h U) (M : ℝ) (hM : ∀ q ∈ U, ‖h q‖ ≤ M) (k : ℕ)
    (φ : ℂ → ℂ) (hφ : AnalyticAt ℂ φ 0) (hlead : ∀ᶠ q in 𝓝 p, h q = π q ^ k * φ (π q)) :
    ∀ q ∈ combRS_sublevel π R, q ≠ p → ‖h q‖ * Real.exp (k * g q) ≤ M := by
  classical
  intro q hq hqp
  obtain ⟨hSo, hpS⟩ := combRS_greenSchwarz_sublevel hπ hR
  have hSU : combRS_sublevel π R ⊆ U := subset_closure.trans hUR
  have hhd : ∀ y ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y :=
    fun y hy ↦ hh.mdifferentiableAt (hU.mem_nhds hy)
  by_cases hq0 : h q = 0
  · have : 0 ≤ M := (norm_nonneg _).trans (hM q (hSU hq))
    simpa [hq0] using this
  have hMpos : 0 < M := (norm_pos_iff.mpr hq0).trans_le (hM q (hSU hq))
  have := combRS_noncompactSpace hπ
  obtain ⟨hgh, -, hgb, u, hu, hur, hgu⟩ := hg
  set Sr := combRS_sublevel π R with hSr
  -- the continuous function `Φ = ‖h‖ e^{k g}`, with the value `‖φ 0‖ e^{k r}` at `p`
  let Φ : S → ℝ := fun y ↦
    if y = p then ‖φ 0‖ * Real.exp (k * r) else ‖h y‖ * Real.exp (k * g y)
  have hΦp : Φ =ᶠ[𝓝 p] fun y ↦ ‖φ (π y)‖ * Real.exp (k * u y) := by
    filter_upwards [combRS_greenSchwarz_local_eq hπ hgu hlead] with y hy
    by_cases hyp : y = p
    · subst hyp
      simp [Φ, hπ.over0, hur]
    · simp only [Φ, hyp, ↓reduceIte]
      exact hy hyp
  have hΦq : ∀ x, x ≠ p → Φ =ᶠ[𝓝 x] fun y ↦ ‖h y‖ * Real.exp (k * g y) := by
    intro x hx
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp only [Φ, hy, ↓reduceIte]
  have hφπ : ContinuousAt (fun y ↦ φ (π y)) p :=
    ContinuousAt.comp_of_eq hφ.continuousAt hπ.holo.continuous.continuousAt hπ.over0
  have hΦc : ∀ x ∈ Sr, ContinuousAt Φ x := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      refine ContinuousAt.congr ?_ hΦp.symm
      exact hφπ.norm.mul (continuousAt_const.mul (combRS_continuousAt_of_mharmonicAt hu)).rexp
    · refine ContinuousAt.congr ?_ (hΦq x hxp).symm
      exact (hhd x (hSU hx)).continuousAt.norm.mul
        (continuousAt_const.mul (combRS_continuousAt_of_mharmonicAt (hgh x hx hxp))).rexp
  have hΦnn : ∀ y, 0 ≤ Φ y := by
    intro y
    by_cases hy : y = p
    · simp only [Φ, hy, ↓reduceIte]
      positivity
    · simp only [Φ, hy, ↓reduceIte]
      positivity
  set W := Sr ∩ Φ ⁻¹' {0}ᶜ with hW
  have hWo : IsOpen W := ContinuousOn.isOpen_inter_preimage
    (fun x hx ↦ (hΦc x hx).continuousWithinAt) hSo isOpen_compl_singleton
  have hWpos : ∀ y ∈ W, 0 < Φ y := fun y hy ↦ lt_of_le_of_ne (hΦnn y) (Ne.symm hy.2)
  -- `log Φ` is harmonic on `W`
  have hWh : ∀ y ∈ W, combRS_MHarmonicAt (fun x ↦ Real.log (Φ x)) y := by
    intro y hy
    by_cases hyp : y = p
    · subst hyp
      have hne : φ 0 ≠ 0 := by
        intro h0
        apply hy.2
        simp [Φ, h0]
      have hne' : ∀ᶠ x in 𝓝 y, φ (π x) ≠ 0 :=
        hφπ.eventually_ne (by rw [hπ.over0]; exact hne)
      have heq : (fun x ↦ Real.log (Φ x)) =ᶠ[𝓝 y]
          fun x ↦ ((fun z ↦ Real.log ‖φ z‖) ∘ π) x + k * u x := by
        filter_upwards [hΦp, hne'] with x h1 h2
        rw [h1, Real.log_mul (norm_ne_zero_iff.mpr h2) (Real.exp_ne_zero _), Real.log_exp]
        rfl
      refine (combRS_mharmonicAt_congr heq).2
        (combRS_mharmonicAt_add ?_ (combRS_mharmonicAt_const_mul _ hu))
      refine combRS_mharmonicAt_comp _ π y (Eventually.of_forall fun x ↦ hπ.holo x) ?_
      rw [hπ.over0]
      exact hφ.harmonicAt_log_norm hne
    · have hne : h y ≠ 0 := by
        intro h0
        apply hy.2
        simp [Φ, hyp, h0]
      have hne' : ∀ᶠ x in 𝓝 y, h x ≠ 0 := (hhd y (hSU hy.1)).continuousAt.eventually_ne hne
      have heq : (fun x ↦ Real.log (Φ x)) =ᶠ[𝓝 y] fun x ↦ Real.log ‖h x‖ + k * g x := by
        filter_upwards [hΦq y hyp, hne'] with x h1 h2
        rw [h1, Real.log_mul (norm_ne_zero_iff.mpr h2) (Real.exp_ne_zero _), Real.log_exp]
      refine (combRS_mharmonicAt_congr heq).2
        (combRS_mharmonicAt_add ?_ (combRS_mharmonicAt_const_mul _ (hgh y hy.1 hyp)))
      exact combRS_mharmonicAt_log_norm h y
        (Filter.eventually_of_mem (hU.mem_nhds (hSU hy.1)) hhd) hne
  -- boundary behaviour: `limsup log Φ ≤ log M` at the frontier of `W`
  have hWb : ∀ z ∈ frontier W, ∀ ε > 0,
      ∀ᶠ y in 𝓝[W] z, Real.log (Φ y) < Real.log M + ε := by
    intro z hz ε hε
    have hMε : 0 < M * Real.exp ε := by positivity
    have key : ∀ᶠ y in 𝓝[W] z, Φ y < M * Real.exp ε := by
      by_cases hzS : z ∈ Sr
      · have hz0 : Φ z = 0 := by
          by_contra hne
          exact hz.2 (hWo.interior_eq.symm ▸ ⟨hzS, hne⟩)
        have hlim := (hΦc z hzS).tendsto
        rw [hz0] at hlim
        exact nhdsWithin_le_nhds (hlim.eventually_lt_const hMε)
      · have hzf : z ∈ frontier Sr :=
          ⟨closure_mono Set.inter_subset_left hz.1, by rwa [hSo.interior_eq]⟩
        have hzp : z ≠ p := fun h ↦ hzS (h ▸ hpS)
        have hgt : Tendsto (fun y ↦ (k : ℝ) * g y) (𝓝[W] z) (𝓝 0) := by
          simpa using
            ((hgb z hzf).mono_left (nhdsWithin_mono _ Set.inter_subset_left)).const_mul (k : ℝ)
        filter_upwards [hgt.eventually_lt_const hε, nhdsWithin_le_nhds (eventually_ne_nhds hzp),
          self_mem_nhdsWithin] with y h1 h2 h3
        simp only [Φ, h2, ↓reduceIte]
        calc ‖h y‖ * Real.exp (k * g y) ≤ M * Real.exp (k * g y) :=
              mul_le_mul_of_nonneg_right (hM y (hSU h3.1)) (Real.exp_pos _).le
          _ < M * Real.exp ε := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h1) hMpos
    filter_upwards [key, self_mem_nhdsWithin] with y h1 h2
    calc Real.log (Φ y) < Real.log (M * Real.exp ε) := Real.log_lt_log (hWpos y h2) h1
      _ = Real.log M + ε := by rw [Real.log_mul hMpos.ne' (Real.exp_ne_zero _), Real.log_exp]
  have hWc : IsCompact (closure W) :=
    (combRS_isCompact_closure_sublevel hπ R).of_isClosed_subset isClosed_closure
      (closure_mono Set.inter_subset_left)
  have hmax := combRS_mharmonic_le_of_tendsto hWo hWc hWh hWb
  -- conclusion at `q`
  have hΦqv : Φ q = ‖h q‖ * Real.exp (k * g q) := by simp only [Φ, hqp, ↓reduceIte]
  have hqW : q ∈ W := ⟨hq, by
    show Φ q ≠ 0
    rw [hΦqv]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hq0) (Real.exp_ne_zero _)⟩
  rw [← hΦqv]
  exact (Real.log_le_log_iff (hWpos q hqW) hMpos).1 (hmax q hqW)

omit [T2Space S] [ConnectedSpace S] in
/-- **Passing to the limit at `p`** (l.2481-2485): the pointwise bound gives
`‖φ 0‖ ≤ M e^{-k r}`, where `φ 0 = a` is the leading coefficient of `h` at `p`. -/
theorem combRS_schwarz_limit (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {g : S → ℝ} {r : ℝ} (hg : combRS_IsGreenFn π p R g r) (h : S → ℂ) (M : ℝ) (k : ℕ)
    (φ : ℂ → ℂ) (hφ : AnalyticAt ℂ φ 0) (hlead : ∀ᶠ q in 𝓝 p, h q = π q ^ k * φ (π q))
    (hpt : ∀ q ∈ combRS_sublevel π R, q ≠ p → ‖h q‖ * Real.exp (k * g q) ≤ M) :
    ‖φ 0‖ ≤ M * Real.exp (-(k : ℝ) * r) := by
  obtain ⟨-, -, -, u, hu, hur, hgu⟩ := hg
  obtain ⟨hSo, hpS⟩ := combRS_greenSchwarz_sublevel hπ hR
  have := combRS_greenSchwarz_neBot hπ
  have hφπ : ContinuousAt (fun y ↦ φ (π y)) p :=
    ContinuousAt.comp_of_eq hφ.continuousAt hπ.holo.continuous.continuousAt hπ.over0
  have hc : ContinuousAt (fun y ↦ ‖φ (π y)‖ * Real.exp (k * u y)) p :=
    hφπ.norm.mul (continuousAt_const.mul (combRS_continuousAt_of_mharmonicAt hu)).rexp
  have hlim : Tendsto (fun y ↦ ‖φ (π y)‖ * Real.exp (k * u y)) (𝓝[≠] p)
      (𝓝 (‖φ 0‖ * Real.exp (k * r))) := by
    simpa [hπ.over0, hur] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ‖φ 0‖ * Real.exp (k * r) ≤ M := by
    refine le_of_tendsto hlim ?_
    filter_upwards [nhdsWithin_le_nhds
      ((combRS_greenSchwarz_local_eq hπ hgu hlead).and (hSo.mem_nhds hpS)),
      self_mem_nhdsWithin] with y h1 h2
    rw [← h1.1 h2]
    exact hpt y h1.2 h2
  calc ‖φ 0‖ = ‖φ 0‖ * Real.exp (k * r) * Real.exp (-(k : ℝ) * r) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ M * Real.exp (-(k : ℝ) * r) := by gcongr

/-- **Uniqueness of the Green function** (l.2433, "the" Green function): two Green functions of
`S_R` with pole `p` have the same regular part and agree on `S_R \ {p}`. -/
theorem combRS_green_unique (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R)
    {g g' : S → ℝ} {r r' : ℝ} (hg : combRS_IsGreenFn π p R g r)
    (hg' : combRS_IsGreenFn π p R g' r') :
    r' = r ∧ Set.EqOn g' g (combRS_sublevel π R \ {p}) := by
  classical
  have := combRS_noncompactSpace hπ
  obtain ⟨hSo, hpS⟩ := combRS_greenSchwarz_sublevel hπ hR
  obtain ⟨hgh, -, hgb, u, hu, hur, hgu⟩ := hg
  obtain ⟨hgh', -, hgb', u', hu', hur', hgu'⟩ := hg'
  set W := combRS_sublevel π R with hW
  let w : S → ℝ := fun y ↦ if y = p then r' - r else g' y - g y
  have hwh : ∀ q ∈ W, combRS_MHarmonicAt w q := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      have heq : w =ᶠ[𝓝 q] fun y ↦ u' y - u y := by
        filter_upwards [eventually_nhdsWithin_iff.mp (hgu.and hgu')] with y hy
        by_cases hyq : y = q
        · subst hyq
          simp [w, hur, hur']
        · simp only [w, hyq, ↓reduceIte]
          rw [(hy hyq).1, (hy hyq).2]
          ring
      exact (combRS_mharmonicAt_congr heq).2 (combRS_mharmonicAt_sub hu' hu)
    · have heq : w =ᶠ[𝓝 q] fun y ↦ g' y - g y := by
        filter_upwards [eventually_ne_nhds hqp] with y hy
        simp only [w, hy, ↓reduceIte]
      exact (combRS_mharmonicAt_congr heq).2
        (combRS_mharmonicAt_sub (hgh' q hq hqp) (hgh q hq hqp))
  have hwb : ∀ z ∈ frontier W, Tendsto w (𝓝[W] z) (𝓝 0) := by
    intro z hz
    have hzp : z ≠ p := by
      rintro rfl
      exact hz.2 (hSo.interior_eq.symm ▸ hpS)
    have h1 : Tendsto (fun y ↦ g' y - g y) (𝓝[W] z) (𝓝 0) := by
      simpa using (hgb' z hz).sub (hgb z hz)
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hzp)] with y hy
    simp only [w, hy, ↓reduceIte]
  have hWc : IsCompact (closure W) := combRS_isCompact_closure_sublevel hπ R
  have hle := combRS_mharmonic_le_of_tendsto hSo hWc hwh (M := 0)
    (fun z hz ε hε ↦ (hwb z hz).eventually_lt_const (by linarith))
  have hge := combRS_mharmonic_le_of_tendsto hSo hWc
    (fun q hq ↦ combRS_mharmonicAt_const_mul (-1) (hwh q hq)) (M := 0)
    (fun z hz ε hε ↦ by
      have := ((hwb z hz).const_mul (-1)).eventually_lt_const (show (-1) * (0 : ℝ) < 0 + ε by
        linarith)
      exact this)
  have hw0 : ∀ q ∈ W, w q = 0 := fun q hq ↦ by
    have h1 := hle q hq
    have h2 := hge q hq
    linarith
  refine ⟨?_, fun q hq ↦ ?_⟩
  · have := hw0 p hpS
    simp only [w, ↓reduceIte] at this
    linarith
  · have := hw0 q hq.1
    simp only [w, show q ≠ p from hq.2, ↓reduceIte] at this
    linarith

end

end Ising3D
