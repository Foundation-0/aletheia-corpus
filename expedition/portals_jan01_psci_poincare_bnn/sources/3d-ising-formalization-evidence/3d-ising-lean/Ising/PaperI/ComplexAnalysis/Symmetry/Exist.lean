import Ising.PaperI.ComplexAnalysis.Symmetry.ExistFamily

/-!
# Green functions with arbitrary poles: the Möbius barrier (proved)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2445-2449 and
l.2466-2467 (overview in `CombQSMain.lean`). For a pole `q₀ ∈ S_R` over `w = π q₀`, `|w| < R`,
the barrier required by `combQS_exist_of_barrier` is the pull-back of the Green function of
the disc `|z| < R` with pole `w`:

`β = -log |M ∘ π|`, `M(z) = R (z - w) / (R² - conj(w) z)` (`combQS_mobius π R w = M ∘ π`).

Statement `combQS_exist_barrier` (proved): with `Z = π⁻¹(w)`,
* `Z` is finite (`hπ.finDeg`, `Set.finite_of_encard_le_coe`) and `Z ⊆ S_R`;
* `β` is harmonic and `≥ 0` on `S_R \ Z`: on `S_R` the denominator `R² - conj(w) π` does not
  vanish (`|conj(w) π| < R²`), so `M ∘ π` is holomorphic near every point of `S_R`
  (`hπ.holo`, `MDifferentiableAt.mul/sub/div`-type lemmas or
  `DifferentiableAt.comp_mdifferentiableAt` for the plane function `M`), it vanishes exactly on
  `Z`, and `|M ∘ π| < 1` on `S_R` by the identity
  `|R² - conj(w) z|² - R² |z - w|² = (R² - |z|²)(R² - |w|²)`;
  harmonicity by `combRS_mharmonicAt_log_norm`;
* boundary values: at a frontier point `|π| = R` (`combRS_frontier_sublevel`), `M ∘ π` is
  continuous with `|M ∘ π| = 1`;
* `β → +∞` at the points of `Z`: `M ∘ π → 0` there and `M ∘ π ≠ 0` on a punctured
  neighbourhood (`Z` is finite, hence discrete; `Real.tendsto_log_nhdsGT_zero` or
  `Real.tendsto_log_nhdsNE_zero`);
* local form at `q₀`: `(M ∘ π) ∘ chart⁻¹` is analytic at `c = chartAt ℂ q₀ q₀`, vanishes
  there and is not locally zero (`combRS_surfMax_not_eventually_const`), hence equals
  `(z - c)ⁿ h` with `n ≥ 1`, `h(c) ≠ 0` (`AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff`,
  as in `combQX_ge_local_form`), so `|β + n log |t|| = |log |h|| ≤ K` near `q₀`.

Proved here from it: `combQS_green_exists` (Green functions of `S_R` with arbitrary poles in
`S_R`, all large `R`).
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

section Defs

variable {S : Type}

/-- The Möbius transformation `z ↦ R (z - w) / (R² - conj(w) z)` of the disc `|z| < R` onto the
unit disc with `w ↦ 0`, composed with `π`. -/
def combQS_mobius (π : S → ℂ) (R : ℝ) (w : ℂ) (x : S) : ℂ :=
  (R : ℂ) * (π x - w) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * π x)

/-- `M ∘ π` vanishes exactly on the fibre `π⁻¹(w)`, at the points where the denominator does
not vanish (`R > 0`). -/
theorem combQS_eb_mobius_eq_zero_iff {R : ℝ} (hR : 0 < R) {π : S → ℂ} {w : ℂ} {x : S}
    (h : (R : ℂ) ^ 2 - (starRingEnd ℂ) w * π x ≠ 0) :
    combQS_mobius π R w x = 0 ↔ π x = w := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  simp only [combQS_mobius, div_eq_zero_iff, mul_eq_zero, hR0, h, or_false, false_or,
    sub_eq_zero]

end Defs

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

/-! ## The plane Möbius map -/

/-- The denominator `R² - conj(w) z` of the Möbius map does not vanish for `|w| < R` and
`|z| ≤ R`: `|conj(w) z| < R²`. -/
theorem combQS_eb_den_ne {R : ℝ} {w z : ℂ} (hw : ‖w‖ < R) (hz : ‖z‖ ≤ R) :
    (R : ℂ) ^ 2 - (starRingEnd ℂ) w * z ≠ 0 := by
  intro h
  have hR : 0 < R := (norm_nonneg w).trans_lt hw
  have h1 : (R : ℂ) ^ 2 = (starRingEnd ℂ) w * z := sub_eq_zero.1 h
  have h2 : R ^ 2 = ‖w‖ * ‖z‖ := by
    have h3 := congrArg norm h1
    rwa [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      at h3
  have h4 : ‖w‖ * ‖z‖ ≤ ‖w‖ * R := mul_le_mul_of_nonneg_left hz (norm_nonneg w)
  have h5 : ‖w‖ * R < R * R := mul_lt_mul_of_pos_right hw hR
  nlinarith

/-- The identity `|R² - conj(w) z|² - R² |z - w|² = (R² - |z|²)(R² - |w|²)` behind the Möbius
map of the disc `|z| < R`. -/
theorem combQS_eb_norm_identity (R : ℝ) (w z : ℂ) :
    ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) w * z‖ ^ 2 - R ^ 2 * ‖z - w‖ ^ 2 =
      (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) := by
  rw [← Complex.ofReal_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The norm of the Möbius map: `|R (z - w) / (R² - conj(w) z)| = R |z - w| / |R² - conj(w) z|`
(`R > 0`). -/
theorem combQS_eb_norm_eq {R : ℝ} (hR : 0 < R) (w z : ℂ) :
    ‖(R : ℂ) * (z - w) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * z)‖ =
      R * ‖z - w‖ / ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) w * z‖ := by
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]

/-- `|M(z)| < 1` for `|z| < R` (`|w| < R`): the Möbius map sends the disc `|z| < R` into the
unit disc. -/
theorem combQS_eb_norm_lt_one {R : ℝ} {w z : ℂ} (hw : ‖w‖ < R) (hz : ‖z‖ < R) :
    ‖(R : ℂ) * (z - w) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * z)‖ < 1 := by
  have hR : 0 < R := (norm_nonneg w).trans_lt hw
  have hD : 0 < ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) w * z‖ :=
    norm_pos_iff.2 (combQS_eb_den_ne hw hz.le)
  rw [combQS_eb_norm_eq hR, div_lt_one hD]
  have h1 := combQS_eb_norm_identity R w z
  have h2 : 0 < (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
  refine lt_of_pow_lt_pow_left₀ 2 hD.le ?_
  rw [mul_pow]
  linarith

/-- `|M(z)| = 1` for `|z| = R` (`|w| < R`): the Möbius map sends the circle `|z| = R` to the
unit circle. -/
theorem combQS_eb_norm_eq_one {R : ℝ} {w z : ℂ} (hw : ‖w‖ < R) (hz : ‖z‖ = R) :
    ‖(R : ℂ) * (z - w) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * z)‖ = 1 := by
  have hR : 0 < R := (norm_nonneg w).trans_lt hw
  have hD : 0 < ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) w * z‖ :=
    norm_pos_iff.2 (combQS_eb_den_ne hw hz.le)
  rw [combQS_eb_norm_eq hR, div_eq_one_iff_eq hD.ne']
  have h1 := combQS_eb_norm_identity R w z
  rw [hz, sub_self, zero_mul] at h1
  have h2 : (R * ‖z - w‖) ^ 2 = ‖(R : ℂ) ^ 2 - (starRingEnd ℂ) w * z‖ ^ 2 := by
    rw [mul_pow]
    linarith
  exact (sq_eq_sq₀ (mul_nonneg hR.le (norm_nonneg _)) hD.le).1 h2

/-! ## The Möbius map on the surface -/

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- `M ∘ π` is holomorphic near every point where the denominator `R² - conj(w) π` does not
vanish. -/
theorem combQS_eb_mdiff (hπ : combRS_CoverData π p) (R : ℝ) (w : ℂ) {x : S}
    (h : (R : ℂ) ^ 2 - (starRingEnd ℂ) w * π x ≠ 0) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (combQS_mobius π R w) y := by
  have hc : ContinuousAt (fun y ↦ (R : ℂ) ^ 2 - (starRingEnd ℂ) w * π y) x :=
    (continuous_const.sub (continuous_const.mul hπ.holo.continuous)).continuousAt
  filter_upwards [hc.eventually_ne h] with y hy
  have hm : DifferentiableAt ℂ
      (fun z : ℂ ↦ (R : ℂ) * (z - w) / ((R : ℂ) ^ 2 - (starRingEnd ℂ) w * z)) (π y) :=
    ((differentiableAt_id.sub_const w).const_mul (R : ℂ)).div
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul _)) hy
  exact hm.mdifferentiableAt.comp y (hπ.holo y)

omit [ConnectedSpace S] in
/-- **The Möbius barrier.** For `q₀ ∈ S_R` (`R > 0`), `w = π q₀`, `Z = π⁻¹(w)` and
`β = -log |M ∘ π|` (`M` the Möbius transformation of the disc `|z| < R` with `M(w) = 0`):
`Z` is finite and contained in `S_R`; `β` is harmonic and nonnegative on `S_R \ Z`, tends to
`0` at `∂S_R` and to `+∞` at the points of `Z`; and `|β + n log |t|| ≤ K` near `q₀` for some
`n ≥ 1`, `t` the chart coordinate centred at `q₀`. -/
theorem combQS_exist_barrier (hπ : combRS_CoverData π p) {R : ℝ} (hR : 0 < R) {q₀ : S}
    (hq₀ : q₀ ∈ combRS_sublevel π R) :
    (π ⁻¹' {π q₀}).Finite ∧ π ⁻¹' {π q₀} ⊆ combRS_sublevel π R ∧
    (∀ x ∈ combRS_sublevel π R \ π ⁻¹' {π q₀},
      combRS_MHarmonicAt (fun y ↦ -Real.log ‖combQS_mobius π R (π q₀) y‖) x ∧
        0 ≤ -Real.log ‖combQS_mobius π R (π q₀) x‖) ∧
    (∀ x ∈ frontier (combRS_sublevel π R),
      Tendsto (fun y ↦ -Real.log ‖combQS_mobius π R (π q₀) y‖)
        (𝓝[combRS_sublevel π R] x) (𝓝 0)) ∧
    (∀ z ∈ π ⁻¹' {π q₀},
      Tendsto (fun y ↦ -Real.log ‖combQS_mobius π R (π q₀) y‖) (𝓝[≠] z) atTop) ∧
    ∃ n : ℕ, 1 ≤ n ∧ ∃ K : ℝ, ∀ᶠ q in 𝓝[≠] q₀,
      |-Real.log ‖combQS_mobius π R (π q₀) q‖ +
        n * Real.log ‖chartAt ℂ q₀ q - chartAt ℂ q₀ q₀‖| ≤ K := by
  have hw : ‖π q₀‖ < R := mem_ball_zero_iff.1 hq₀
  have hSR : ∀ x ∈ combRS_sublevel π R, ‖π x‖ < R := fun x hx ↦ mem_ball_zero_iff.1 hx
  have hopen : IsOpen (combRS_sublevel π R) := isOpen_ball.preimage hπ.holo.continuous
  obtain ⟨d, hd⟩ := hπ.finDeg
  have hZ : (π ⁻¹' {π q₀}).Finite := Set.finite_of_encard_le_coe (hd (π q₀))
  have hZU : π ⁻¹' {π q₀} ⊆ combRS_sublevel π R := by
    intro x hx
    have hx' : π x = π q₀ := hx
    show π x ∈ ball (0 : ℂ) R
    rw [hx']
    exact hq₀
  have hcont : ∀ x : S, ‖π x‖ ≤ R → ContinuousAt (combQS_mobius π R (π q₀)) x := fun x hx ↦
    (combQS_eb_mdiff hπ R (π q₀) (combQS_eb_den_ne hw hx)).self_of_nhds.continuousAt
  refine ⟨hZ, hZU, ?_, ?_, ?_, ?_⟩
  · -- harmonic and nonnegative on `S_R \ Z`
    rintro x ⟨hx, hxZ⟩
    have hxR := hSR x hx
    have hD := combQS_eb_den_ne hw hxR.le
    have hne : combQS_mobius π R (π q₀) x ≠ 0 := fun h ↦
      hxZ ((combQS_eb_mobius_eq_zero_iff hR hD).1 h)
    refine ⟨InnerProductSpace.HarmonicAt.neg
      (combRS_mharmonicAt_log_norm _ x (combQS_eb_mdiff hπ R (π q₀) hD) hne), ?_⟩
    exact neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (combQS_eb_norm_lt_one hw hxR).le)
  · -- boundary values
    intro x hx
    rw [combRS_frontier_sublevel hπ hR] at hx
    have hxR : ‖π x‖ = R := mem_sphere_zero_iff_norm.1 hx
    have h1 : ‖combQS_mobius π R (π q₀) x‖ = 1 := combQS_eb_norm_eq_one hw hxR
    have h2 : ContinuousAt (fun y ↦ -Real.log ‖combQS_mobius π R (π q₀) y‖) x :=
      ((hcont x hxR.le).norm.log (by rw [h1]; exact one_ne_zero)).neg
    have h3 := h2.tendsto
    simp only [h1, Real.log_one, neg_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  · -- `β → +∞` at the points of `Z`
    intro z hz
    have hzR : ‖π z‖ < R := hSR z (hZU hz)
    have h0 : combQS_mobius π R (π q₀) z = 0 :=
      (combQS_eb_mobius_eq_zero_iff hR (combQS_eb_den_ne hw hzR.le)).2 hz
    have hh : Tendsto (combQS_mobius π R (π q₀)) (𝓝[≠] z) (𝓝 0) := by
      have h1 := (hcont z hzR.le).tendsto
      rw [h0] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hcl : IsClosed (π ⁻¹' {π q₀} \ {z}) := (hZ.subset Set.sdiff_subset).isClosed
    have hev : ∀ᶠ y in 𝓝 z, y ∈ combRS_sublevel π R ∧ y ∈ (π ⁻¹' {π q₀} \ {z})ᶜ :=
      (hopen.eventually_mem (hZU hz)).and (hcl.isOpen_compl.eventually_mem fun h ↦ h.2 rfl)
    have hh0 : ∀ᶠ y in 𝓝[≠] z, combQS_mobius π R (π q₀) y ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with y hy hyz h
      exact hy.2 ⟨(combQS_eb_mobius_eq_zero_iff hR
        (combQS_eb_den_ne hw (hSR y hy.1).le)).1 h, hyz⟩
    have h1 : Tendsto (fun y ↦ ‖combQS_mobius π R (π q₀) y‖) (𝓝[≠] z) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hh0.mono fun y hy ↦ norm_pos_iff.2 hy⟩
      simpa using hh.norm
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  · -- local form at `q₀`
    set e := chartAt ℂ q₀ with he
    have hq : q₀ ∈ e.source := mem_chart_source ℂ q₀
    set c := e q₀ with hc
    set F : ℂ → ℂ := combQS_mobius π R (π q₀) ∘ e.symm with hF
    have hD := combQS_eb_den_ne hw hw.le
    have hFa : AnalyticAt ℂ F c := by
      apply combRS_surfChart_analyticAt_of_mdiff
      filter_upwards [(e.tendsto_symm hq).eventually (combQS_eb_mdiff hπ R (π q₀) hD),
        e.open_target.mem_nhds (mem_chart_target ℂ q₀)] with z hz hzt
      exact hz.comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ q₀) hzt)
    have hFc : F c = 0 := by
      simp only [hF, hc, Function.comp_apply, e.left_inv hq]
      exact (combQS_eb_mobius_eq_zero_iff hR hD).2 rfl
    have hnz : ¬ ∀ᶠ z in 𝓝 c, F z = 0 := by
      intro h
      apply combRS_surfMax_not_eventually_const hπ q₀
      have h1 : ∀ᶠ y in 𝓝 q₀, combQS_mobius π R (π q₀) y = 0 :=
        combRS_surfMax_eventually_of_chart (f := combQS_mobius π R (π q₀))
          (P := fun a ↦ a = 0) h
      filter_upwards [h1, hopen.mem_nhds hq₀] with y hy hyR
      exact (combQS_eb_mobius_eq_zero_iff hR (combQS_eb_den_ne hw (hSR y hyR).le)).1 hy
    obtain ⟨n, g, hga, hgc, hFg⟩ := hFa.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnz
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        have h1 := hFg.self_of_nhds
        simp only [pow_zero, one_smul] at h1
        exact absurd (h1 ▸ hFc) hgc
      · exact h
    set m : ℝ := ‖g c‖ with hm
    have hm0 : 0 < m := norm_pos_iff.2 hgc
    have hg1 : ∀ᶠ z in 𝓝 c, m / 2 < ‖g z‖ ∧ ‖g z‖ < 2 * m := by
      have hgc' : ContinuousAt (fun z ↦ ‖g z‖) c := hga.continuousAt.norm
      exact (hgc'.eventually (lt_mem_nhds (by linarith))).and
        (hgc'.eventually (gt_mem_nhds (by linarith)))
    refine ⟨n, hn, |Real.log (m / 2)| + |Real.log (2 * m)|, ?_⟩
    have hev : ∀ᶠ q in 𝓝 q₀, q ∈ e.source ∧ (F (e q) = (e q - c) ^ n • g (e q) ∧
        (m / 2 < ‖g (e q)‖ ∧ ‖g (e q)‖ < 2 * m)) := by
      filter_upwards [e.open_source.mem_nhds hq,
        (e.continuousAt hq).eventually (hFg.and hg1)] with q h1 h2
      exact ⟨h1, h2⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hev] with q ⟨hqs, hqF, hg1, hg2⟩ hqq
    have hzc : e q - c ≠ 0 := by
      intro h
      exact hqq (e.injOn hqs hq (sub_eq_zero.1 h))
    have hMq : combQS_mobius π R (π q₀) q = (e q - c) ^ n * g (e q) := by
      rw [← smul_eq_mul, ← hqF]
      simp [hF, e.left_inv hqs]
    have hgq0 : g (e q) ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [hMq, norm_mul, norm_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 hzc))
      (norm_ne_zero_iff.2 hgq0), Real.log_pow]
    have hl1 : Real.log (m / 2) < Real.log ‖g (e q)‖ := Real.log_lt_log (by positivity) hg1
    have hl2 : Real.log ‖g (e q)‖ < Real.log (2 * m) := Real.log_lt_log (by linarith) hg2
    rw [show -((n : ℝ) * Real.log ‖e q - c‖ + Real.log ‖g (e q)‖) + n * Real.log ‖e q - c‖ =
      -Real.log ‖g (e q)‖ by ring, abs_le]
    constructor
    · linarith [abs_nonneg (Real.log (m / 2)), le_abs_self (Real.log (2 * m))]
    · linarith [neg_abs_le (Real.log (m / 2)), abs_nonneg (Real.log (2 * m))]

/-- **Green functions with arbitrary poles** (the cited existence theorem, l.2445, in the
generality needed for the symmetry): for every large `R` and every `q₀ ∈ S_R` there is a
positive Dirichlet Green function of `S_R` with pole `q₀`. -/
theorem combQS_green_exists (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ q₀ ∈ combRS_sublevel π R,
      ∃ g : S → ℝ, combQX_IsGreenAt π R q₀ g := by
  obtain ⟨R₂, hR₂⟩ := combRS_surfMax_sublevel_preconnected hπ
  refine ⟨max R₂ 1, fun R hR q₀ hq₀ ↦ ?_⟩
  have hR2 : R₂ ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := one_pos.trans_le ((le_max_right _ _).trans hR)
  obtain ⟨hZ, hZU, hβ, hβb, hβZ, n, hn, K, hK⟩ := combQS_exist_barrier hπ hR0 hq₀
  exact combQS_exist_of_barrier hπ (hR₂ R hR2).1 hq₀ hZ hZU rfl
    (fun x hx ↦ (hβ x hx).1) (fun x hx ↦ (hβ x hx).2) hβb hβZ hn hK

end

end Ising3D
