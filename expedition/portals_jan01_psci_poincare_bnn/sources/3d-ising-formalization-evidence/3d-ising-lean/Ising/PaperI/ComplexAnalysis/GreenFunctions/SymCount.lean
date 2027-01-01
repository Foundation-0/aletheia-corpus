import Ising.PaperI.ComplexAnalysis.GreenFunctions.Definitions

/-!
# Fibre counts near a point of the surface (helper for `CombQXGreenSym.lean`)

For a cover `π : S → ℂ` as in `combRS_CoverData` and a point `q₀ ∈ S` with ramification index
`e = combQX_ramIdx π q₀`, every neighbourhood `N` of `q₀` contains an open neighbourhood `V` of
`q₀` such that for every `z ≠ π q₀` close to `π q₀` the fibre `π⁻¹(z)` has exactly `e` points
in `V` (`combQX_gs_local_count`; `manuscript/ising_obstructions_combined.tex` l.2443, "`π` is
locally `t ↦ tᵉ`").

Route: in the preferred chart `π - π(q₀) = (w - w₀)ᵉ h(w)` with `h(w₀) ≠ 0`
(`AnalyticAt.analyticOrderNatAt_eq_iff`); an analytic `e`-th root `k` of `h`
(`combQX_gs_exists_root`, `k = c · exp (log (h / h(w₀)) / e)`) gives the coordinate
`τ = (w - w₀) k(w)` with `τ'(w₀) = k(w₀) ≠ 0` and `π - π(q₀) = τᵉ`; the inverse function theorem
(`HasStrictDerivAt.localInverse`) identifies the solutions near `w₀` with the `e`-th roots of
`z - π(q₀)`, of which there are exactly `e` (`combQX_gs_ncard_pow_eq`).
Also `combQX_gs_ramIdx_base`: `e = 1` at the unramified point `p`.
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

/-- For `n ≠ 0` and `z ≠ 0` the equation `tⁿ = z` has exactly `n` complex solutions. -/
theorem combQX_gs_ncard_pow_eq {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    {t : ℂ | t ^ n = z}.ncard = n := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp n hn
  have hset : {t : ℂ | t ^ n = z} = ↑(Polynomial.nthRoots n z).toFinset := by
    ext t
    simp [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
  have hex : ∃ α : ℂ, α ^ n = z := ⟨z ^ ((n : ℂ)⁻¹), Complex.cpow_nat_inv_pow z hn⟩
  rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hz),
    hζ.card_nthRoots, ite_eq_left_iff.2 fun h ↦ absurd hex h]

/-- An analytic function `h` with `h(w₀) ≠ 0` has an analytic `n`-th root near `w₀`, `n ≠ 0`:
`k = c · exp (log (h / h(w₀)) / n)` with `cⁿ = h(w₀)`. -/
theorem combQX_gs_exists_root {h : ℂ → ℂ} {w₀ : ℂ} (hh : AnalyticAt ℂ h w₀) (h0 : h w₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k w₀ ∧ k w₀ ≠ 0 ∧ ∀ᶠ w in 𝓝 w₀, k w ^ n = h w := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  set c : ℂ := h w₀ ^ ((n : ℂ)⁻¹) with hc
  have hc0 : c ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl h0)
  have h1 : AnalyticAt ℂ (fun w ↦ h w / h w₀) w₀ := hh.div analyticAt_const h0
  have hslit : (fun w ↦ h w / h w₀) w₀ ∈ Complex.slitPlane := by
    simp only [div_self h0]
    exact Complex.one_mem_slitPlane
  refine ⟨fun w ↦ c * Complex.exp (Complex.log (h w / h w₀) / n), ?_, ?_, ?_⟩
  · exact analyticAt_const.mul ((h1.clog hslit).div analyticAt_const hn').cexp
  · exact mul_ne_zero hc0 (Complex.exp_ne_zero _)
  · filter_upwards [hh.continuousAt.eventually_ne h0] with w hw
    rw [mul_pow, hc, Complex.cpow_nat_inv_pow _ hn, ← Complex.exp_natCast_mul,
      mul_div_cancel₀ _ hn', Complex.exp_log (div_ne_zero hw h0), mul_div_cancel₀ _ h0]

/-- **Local fibre count in the plane.** If `f(w) = (w - w₀)ⁿ h(w)` near `w₀` with `h` analytic,
`h(w₀) ≠ 0` and `n ≠ 0`, then every neighbourhood `N` of `w₀` contains an open neighbourhood
`U` of `w₀` on which `f(w) = z` has exactly `n` solutions for every small `z ≠ 0`. -/
theorem combQX_gs_plane_count {f h : ℂ → ℂ} {w₀ : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hh : AnalyticAt ℂ h w₀) (h0 : h w₀ ≠ 0) (hf : ∀ᶠ w in 𝓝 w₀, f w = (w - w₀) ^ n * h w)
    {N : Set ℂ} (hN : N ∈ 𝓝 w₀) :
    ∃ U : Set ℂ, IsOpen U ∧ w₀ ∈ U ∧ U ⊆ N ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → {w | w ∈ U ∧ f w = z}.ncard = n := by
  obtain ⟨k, hk, hk0, hkh⟩ := combQX_gs_exists_root hh h0 hn
  set τ : ℂ → ℂ := fun w ↦ (w - w₀) * k w with hτdef
  have hτan : AnalyticAt ℂ τ w₀ := (analyticAt_id.sub analyticAt_const).mul hk
  have hτ : HasStrictDerivAt τ (k w₀) w₀ := by
    have h1 := HasStrictDerivAt.mul ((hasStrictDerivAt_id w₀).sub_const w₀)
      hk.hasStrictDerivAt
    exact HasStrictDerivAt.congr_deriv h1 (by simp)
  have hτ0 : τ w₀ = 0 := by simp [hτdef]
  set σ := HasStrictDerivAt.localInverse τ (k w₀) w₀ hτ hk0 with hσdef
  have hleft : ∀ᶠ w in 𝓝 w₀, σ (τ w) = w := hτ.eventually_left_inverse hk0
  have hright : ∀ᶠ t in 𝓝 (τ w₀), τ (σ t) = t := hτ.eventually_right_inverse hk0
  have hσc : ContinuousAt σ (τ w₀) :=
    HasDerivAt.continuousAt (HasStrictDerivAt.hasDerivAt (hτ.to_localInverse hk0))
  have hσ0 : σ (τ w₀) = w₀ := hleft.self_of_nhds
  rw [hτ0] at hright hσc hσ0
  have hA : ∀ᶠ w in 𝓝 w₀, w ∈ N ∧ σ (τ w) = w ∧ f w = τ w ^ n ∧ ContinuousAt τ w := by
    filter_upwards [hN, hleft, hf, hkh, hτan.eventually_analyticAt] with w hwN hwl hwf hwk hwa
    refine ⟨hwN, hwl, ?_, hwa.continuousAt⟩
    rw [hwf, ← hwk, hτdef, mul_pow]
  obtain ⟨U₁, hU₁A, hU₁o, hw₀U₁⟩ := _root_.mem_nhds_iff.1 hA
  have hB : ∀ᶠ t in 𝓝 (0 : ℂ), τ (σ t) = t ∧ σ t ∈ U₁ :=
    hright.and (hσc.preimage_mem_nhds (by rw [hσ0]; exact hU₁o.mem_nhds hw₀U₁))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hB
  have hτcont : ContinuousOn τ U₁ := fun w hw ↦ (hU₁A hw).2.2.2.continuousWithinAt
  refine ⟨U₁ ∩ τ ⁻¹' ball 0 η, hτcont.isOpen_inter_preimage hU₁o isOpen_ball,
    ⟨hw₀U₁, by simp [hτ0, hη]⟩, fun w hw ↦ (hU₁A hw.1).1, η ^ n, pow_pos hη n, ?_⟩
  intro z hz hzη
  have hinj : Set.InjOn τ {w | w ∈ U₁ ∩ τ ⁻¹' ball 0 η ∧ f w = z} := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [← (hU₁A hw₁.1.1).2.1, ← (hU₁A hw₂.1.1).2.1, heq]
  have himg : τ '' {w | w ∈ U₁ ∩ τ ⁻¹' ball 0 η ∧ f w = z} = {t | t ^ n = z} := by
    ext t
    constructor
    · rintro ⟨w, ⟨hwU, hwz⟩, rfl⟩
      show τ w ^ n = z
      rw [← (hU₁A hwU.1).2.2.1, hwz]
    · intro ht
      have ht' : t ^ n = z := ht
      have htη : t ∈ ball (0 : ℂ) η := by
        rw [mem_ball_zero_iff]
        have h1 : ‖t‖ ^ n < η ^ n := by
          rw [← norm_pow, ht']
          exact hzη
        exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hη.le hn).1 h1
      obtain ⟨h1, h2⟩ := hball t htη
      refine ⟨σ t, ⟨⟨h2, ?_⟩, ?_⟩, h1⟩
      · show τ (σ t) ∈ ball 0 η
        rw [h1]
        exact htη
      · rw [(hU₁A h2).2.2.1, h1, ht']
  rw [← hinj.ncard_image, himg, combQX_gs_ncard_pow_eq hn hz]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {π : S → ℂ} {p : S}

/-- **Local fibre count on the surface** (l.2443). Every neighbourhood `N` of `q₀` contains an
open neighbourhood `V` of `q₀` such that for all `z ≠ π q₀` close to `π q₀` the fibre `π⁻¹(z)`
has exactly `e = combQX_ramIdx π q₀` points in `V`. -/
theorem combQX_gs_local_count (hπ : combRS_CoverData π p) (q₀ : S) {N : Set S}
    (hN : N ∈ 𝓝 q₀) :
    ∃ V : Set S, IsOpen V ∧ q₀ ∈ V ∧ V ⊆ N ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, z ≠ π q₀ → ‖z - π q₀‖ < δ →
        (π ⁻¹' {z} ∩ V).ncard = combQX_ramIdx π q₀ := by
  have hw₀t : chartAt ℂ q₀ q₀ ∈ (chartAt ℂ q₀).target := mem_chart_target ℂ q₀
  have hsw₀ : (chartAt ℂ q₀).symm (chartAt ℂ q₀ q₀) = q₀ :=
    (chartAt ℂ q₀).left_inv (mem_chart_source ℂ q₀)
  set F : ℂ → ℂ := fun w ↦ π ((chartAt ℂ q₀).symm w) - π q₀ with hF
  have hFan : AnalyticAt ℂ F (chartAt ℂ q₀ q₀) :=
    (combRS_surfMax_analyticAt_chart hπ.holo q₀ hw₀t).sub analyticAt_const
  have htop : analyticOrderAt F (chartAt ℂ q₀ q₀) ≠ ⊤ := by
    intro htop
    apply combRS_surfMax_not_eventually_const hπ q₀
    refine combRS_surfMax_eventually_of_chart (P := fun a ↦ a = π q₀) ?_
    filter_upwards [analyticOrderAt_eq_top.1 htop] with w hw
    exact sub_eq_zero.1 hw
  have hram : analyticOrderNatAt F (chartAt ℂ q₀ q₀) = combQX_ramIdx π q₀ := rfl
  obtain ⟨h, hh, h0, hFeq⟩ := (hFan.analyticOrderNatAt_eq_iff htop).1 hram
  have hn : combQX_ramIdx π q₀ ≠ 0 := by
    intro hn0
    have h1 := hFeq.self_of_nhds
    rw [hn0, pow_zero, one_smul] at h1
    apply h0
    rw [← h1]
    simp [hF, hsw₀]
  have hNt : (chartAt ℂ q₀) '' (N ∩ (chartAt ℂ q₀).source) ∩ (chartAt ℂ q₀).target ∈
      𝓝 (chartAt ℂ q₀ q₀) :=
    Filter.inter_mem ((chartAt ℂ q₀).image_mem_nhds (mem_chart_source ℂ q₀)
      (Filter.inter_mem hN ((chartAt ℂ q₀).open_source.mem_nhds (mem_chart_source ℂ q₀))))
      ((chartAt ℂ q₀).open_target.mem_nhds hw₀t)
  obtain ⟨U, hUo, hw₀U, hUN, δ, hδ, hcount⟩ :=
    combQX_gs_plane_count hn hh h0 (by simpa only [smul_eq_mul] using hFeq) hNt
  refine ⟨(chartAt ℂ q₀).source ∩ (chartAt ℂ q₀) ⁻¹' U,
    (chartAt ℂ q₀).isOpen_inter_preimage hUo, ⟨mem_chart_source ℂ q₀, hw₀U⟩, ?_, δ, hδ, ?_⟩
  · rintro x ⟨hxs, hxU⟩
    obtain ⟨⟨y, ⟨hyN, hys⟩, hyx⟩, -⟩ := hUN hxU
    rw [← (chartAt ℂ q₀).injOn hys hxs hyx]
    exact hyN
  · intro z hz hzδ
    have hz' : z - π q₀ ≠ 0 := sub_ne_zero.2 hz
    rw [← hcount (z - π q₀) hz' hzδ]
    have hinj : Set.InjOn (chartAt ℂ q₀)
        (π ⁻¹' {z} ∩ ((chartAt ℂ q₀).source ∩ (chartAt ℂ q₀) ⁻¹' U)) :=
      (chartAt ℂ q₀).injOn.mono fun x hx ↦ hx.2.1
    rw [← hinj.ncard_image]
    congr 1
    ext w
    constructor
    · rintro ⟨x, ⟨hxz, hxs, hxU⟩, rfl⟩
      refine ⟨hxU, ?_⟩
      have hxz' : π x = z := hxz
      simp only [hF, (chartAt ℂ q₀).left_inv hxs, hxz']
    · rintro ⟨hwU, hwz⟩
      have hwt : w ∈ (chartAt ℂ q₀).target := (hUN hwU).2
      refine ⟨(chartAt ℂ q₀).symm w, ⟨?_, (chartAt ℂ q₀).map_target hwt, ?_⟩,
        (chartAt ℂ q₀).right_inv hwt⟩
      · have h1 : π ((chartAt ℂ q₀).symm w) - π q₀ = z - π q₀ := hwz
        exact sub_left_injective h1
      · show (chartAt ℂ q₀) ((chartAt ℂ q₀).symm w) ∈ U
        rw [(chartAt ℂ q₀).right_inv hwt]
        exact hwU

/-- **`e = 1` at the unramified point `p`** (l.2443): `dπ_p ≠ 0` makes `π - π(p)` vanish to
order exactly one in the preferred chart at `p`. -/
theorem combQX_gs_ramIdx_base (hπ : combRS_CoverData π p) : combQX_ramIdx π p = 1 := by
  have hz₀ : chartAt ℂ p p ∈ (chartAt ℂ p).target :=
    (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  have han : AnalyticAt ℂ (π ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
    combRS_surfMax_analyticAt_chart hπ.holo p hz₀
  have hval : (π ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = π p := by
    rw [Function.comp_apply, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  have hd : deriv (π ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun h0 ↦
    hπ.unram ((combRS_surfMax_mfderiv_eq_zero_iff hπ.holo p p (mem_chart_source ℂ p)).mpr h0)
  have h1 := han.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  rw [hval] at h1
  have h2 : (fun z ↦ π ((chartAt ℂ p).symm z) - π p) =
      fun z ↦ (π ∘ (chartAt ℂ p).symm) z - π p := rfl
  rw [combQX_ramIdx, analyticOrderNatAt, h2, h1]
  rfl

end

end Ising3D
