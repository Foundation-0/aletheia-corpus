import Ising.PaperI.ComplexAnalysis.GreenFunctions.Tools

/-!
# Symmetry of the Green function: plane tools (all statements proved)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:green`, l.2466-2467:
"Combining the symmetry of the Green function with (eq:greenfiber) gives ...". The files
`CombQS*.lean` prove the symmetry `g_R(a, b) = g_R(b, a)` of the Dirichlet Green function of
`S_R = π⁻¹(|z| < R)` by the maximum principle alone (no Stokes theorem): the Green function is
harmonic in its pole. This file collects the statements about the complex plane that the
argument needs and that are neither in Mathlib nor in `CombRSTools*.lean`.

* `combQS_plane_riemann`: equally spaced Riemann sums of a continuous function on a circle
  converge to its circle average.
  Route: `θ ↦ f (circleMap c ρ θ)` is uniformly continuous on `[0, 2π]`
  (`isCompact_Icc.uniformContinuousOn_of_continuous`); split
  `∫ θ in 0..2π` into the `n` intervals `[2πk/n, 2π(k+1)/n]`
  (`intervalIntegral.sum_integral_adjacent_intervals`) and bound each
  `|∫ - (2π/n) f(θ_k)|` by `(2π/n) ε` (`intervalIntegral.norm_integral_le_of_norm_le_const`
  applied to `f - f(θ_k)`).
* `combQS_plane_harmonic_of_mean`: converse of the mean value property. A continuous function
  on an open set with the mean value property on all small circles is harmonic.
  Route: on a closed disc `closedBall z₀ r ⊆ V` let `P = combRS_poisson f z₀ r`
  (`combRS_poisson_harmonic`, `combRS_poisson_tendsto`), `d = ±(f - P)` on the open disc; `d` is
  continuous, tends to `0` at the circle and has the mean value property on small circles
  (`InnerProductSpace.HarmonicOnNhd.circleAverage_eq` for `P`). If `sup d > 0`, the set where
  the maximum is attained is compact in the open disc; at a point `z₁` of it of maximal distance
  to `z₀`, the average of `d ≤ max` over a small circle is `< max` because `d < max` on an arc
  around the point of the circle farthest from `z₀` - a contradiction. Hence `f = P`.
* `combQS_plane_le_of_sphere`: maximum principle on a closed disc
  (`combRS_tools_le_zero_of_frontier` applied to `H - M` on the open disc).
* `combQS_plane_abs_log_one_sub`: `|log |1 - ζ|| ≤ -log (1 - s)` for `|ζ| ≤ s < 1`
  (`1 - s ≤ |1 - ζ| ≤ 1 + s ≤ 1/(1 - s)`).
* `combQS_plane_roots_mean_bound`: for the `n` points `z_k = c + ρ e^{2πik/n}` and
  `|z - c| ≥ ρ₁ > ρ`, `|(1/n) Σ_k log |z - z_k| - log |z - c|| ≤ -log (1 - (ρ/ρ₁)ⁿ)`.
  Route: `Π_k (ζ - ρ ω^k) = ζⁿ - ρⁿ` with `ω = e^{2πi/n}`
  (`IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul`, `Complex.isPrimitiveRoot_exp`,
  `Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean`; the roots of unity are the powers
  `ω^k`, `k < n`: `IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots` or a bijection
  `Finset.range n → nthRootsFinset n 1` from `IsPrimitiveRoot.pow_inj`), so the sum is
  `(1/n) log |1 - (ρ/ζ)ⁿ|`, `ζ = z - c`; then `combQS_plane_abs_log_one_sub`.
* `combQS_plane_log_norm_sub`: at a simple zero, `log |f - f(z₀)| = log |z - z₀| + harmonic`
  (`AnalyticAt.analyticOrderAt_sub_eq_one_of_deriv_ne_zero`, `analyticOrderAt_eq_natCast`,
  `AnalyticAt.harmonicAt_log_norm`); used for changes of the local coordinate.

Helpers: `combQS_plane_mean_lt` (strict mean inequality on a circle),
`combQS_plane_le_zero_of_mean` (maximum principle for continuous functions with the mean value
property; the maximum point is taken with maximal real part and the arc `0 < θ < π/2` of a
small circle about it is used), `combQS_plane_prod_roots` (`Π_{k<n} (x - ω^k y) = xⁿ - yⁿ`).
-/

set_option autoImplicit false

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

/-- **Riemann sums on a circle.** For `f` continuous on the circle `|z - c| = ρ`, the averages
`(1/n) Σ_{k<n} f (c + ρ e^{2πik/n})` converge to the circle average of `f`. -/
theorem combQS_plane_riemann {f : ℂ → ℝ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (sphere c ρ)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n,
      f (circleMap c ρ (2 * Real.pi * (k : ℝ) / (n : ℝ)))) / (n : ℝ)) atTop
      (𝓝 (Real.circleAverage f c ρ)) := by
  have hg : Continuous fun θ : ℝ ↦ f (circleMap c ρ θ) :=
    hf.comp_continuous (continuous_circleMap c ρ) fun θ ↦ circleMap_mem_sphere c hρ.le θ
  set g : ℝ → ℝ := fun θ ↦ f (circleMap c ρ θ) with hgdef
  have huc : UniformContinuousOn g (Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hnR : (0 : ℝ) < n := lt_of_lt_of_le hNpos (by exact_mod_cast hn)
  have hstep : 2 * Real.pi / n < δ := by
    have h1 : 2 * Real.pi / δ < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
    rw [div_lt_iff₀ hδ] at h1
    rw [div_lt_iff₀ hnR]
    linarith
  set a : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / (n : ℝ) with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have han : a n = 2 * Real.pi := by
    simp only [ha]
    field_simp
  have hastep : ∀ k, a (k + 1) - a k = 2 * Real.pi / n := by
    intro k
    simp only [ha]
    push_cast
    ring
  have hanonneg : ∀ k, 0 ≤ a k := fun k ↦ by positivity
  have hale : ∀ k ≤ n, a k ≤ 2 * Real.pi := by
    intro k hk
    simp only [ha]
    rw [div_le_iff₀ hnR]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hpi.le
  have hstep0 : 0 < 2 * Real.pi / n := by positivity
  have hk : ∀ k < n, |(∫ x in a k..a (k + 1), g x) - 2 * Real.pi / n * g (a k)| ≤
      ε / 2 * (2 * Real.pi / n) := by
    intro k hk
    have h1 : (∫ x in a k..a (k + 1), g x) - 2 * Real.pi / n * g (a k) =
        ∫ x in a k..a (k + 1), (g x - g (a k)) := by
      rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, hastep]
    rw [h1, ← Real.norm_eq_abs]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (C := ε / 2) (f := fun x ↦ g x - g (a k)) ?_
    · rwa [hastep, abs_of_pos hstep0] at h2
    · intro x hx
      have hakk := hastep k
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hak1 := hale (k + 1) hk
      have hak0 := hanonneg k
      have hxI : x ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have haI : a k ∈ Set.Icc 0 (2 * Real.pi) := ⟨hak0, by linarith⟩
      have hdist : dist x (a k) < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [hx.1])]
        linarith [hx.2]
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hδg x hxI (a k) haI hdist).le
  have hsumI : ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), g x =
      ∫ x in (0 : ℝ)..2 * Real.pi, g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hg.intervalIntegrable _ _,
      ha0, han]
  have hmain : |(∫ x in (0 : ℝ)..2 * Real.pi, g x) -
      2 * Real.pi / n * ∑ k ∈ Finset.range n, g (a k)| ≤ ε / 2 * (2 * Real.pi) := by
    rw [← hsumI, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk' ↦ hk k (Finset.mem_range.1 hk')).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply le_of_eq
    field_simp
  rw [Real.dist_eq, Real.circleAverage_def, smul_eq_mul]
  have hrew : (∑ k ∈ Finset.range n, g (a k)) / n -
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ =
      -(2 * Real.pi)⁻¹ * ((∫ x in (0 : ℝ)..2 * Real.pi, g x) -
        2 * Real.pi / n * ∑ k ∈ Finset.range n, g (a k)) := by
    field_simp
    ring
  rw [hrew, abs_mul, abs_neg, abs_of_pos (inv_pos.2 hpi)]
  calc (2 * Real.pi)⁻¹ * |(∫ x in (0 : ℝ)..2 * Real.pi, g x) -
        2 * Real.pi / n * ∑ k ∈ Finset.range n, g (a k)|
      ≤ (2 * Real.pi)⁻¹ * (ε / 2 * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hmain (inv_pos.2 hpi).le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Strict mean inequality.** If `d` is continuous on the circle `|w - z| = r`, bounded by `m`
there and `< m` at the points of the circle to the right of the centre, then the circle average
of `d` is `< m`. -/
theorem combQS_plane_mean_lt {d : ℂ → ℝ} {z : ℂ} {r m : ℝ} (hr : 0 < r)
    (hd : ContinuousOn d (sphere z r)) (hle : ∀ w ∈ sphere z r, d w ≤ m)
    (hlt : ∀ w ∈ sphere z r, z.re < w.re → d w < m) : Real.circleAverage d z r < m := by
  have hdc : Continuous fun θ : ℝ ↦ d (circleMap z r θ) :=
    hd.comp_continuous (continuous_circleMap z r) fun θ ↦ circleMap_mem_sphere z hr.le θ
  set g : ℝ → ℝ := fun θ ↦ m - d (circleMap z r θ) with hg
  have hgc : Continuous g := continuous_const.sub hdc
  have hg0 : ∀ θ, 0 ≤ g θ := fun θ ↦ sub_nonneg.2 (hle _ (circleMap_mem_sphere z hr.le θ))
  have hgpos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < g θ := by
    intro θ hθ
    refine sub_pos.2 (hlt _ (circleMap_mem_sphere z hr.le θ) ?_)
    rw [circleMap, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have := mul_pos hr hcos
    linarith
  have h1 : 0 < ∫ θ in (0 : ℝ)..Real.pi / 2, g θ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hgc.intervalIntegrable _ _) hgpos
      (by positivity)
  have h2 : 0 ≤ ∫ θ in Real.pi / 2..2 * Real.pi, g θ :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ hg0 θ
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hgc.intervalIntegrable 0 (Real.pi / 2)) (hgc.intervalIntegrable (Real.pi / 2) (2 * Real.pi))
  have h4 : ∫ θ in (0 : ℝ)..2 * Real.pi, g θ =
      2 * Real.pi * m - ∫ θ in (0 : ℝ)..2 * Real.pi, d (circleMap z r θ) := by
    rw [hg, intervalIntegral.integral_sub intervalIntegrable_const (hdc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [Real.circleAverage_def, smul_eq_mul]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [inv_mul_lt_iff₀ hpi]
  linarith

/-- **Maximum principle for functions with the mean value property.** If `d` is continuous on
the bounded open set `U`, has the mean value property on all small circles about every point of
`U` and `limsup d ≤ 0` at every frontier point of `U`, then `d ≤ 0` on `U`. -/
theorem combQS_plane_le_zero_of_mean {U : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {d : ℂ → ℝ} (hd : ContinuousOn d U)
    (hm : ∀ z ∈ U, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      Real.circleAverage d z r = d z)
    (hbd : ∀ ζ ∈ frontier U, ∀ ε > 0, ∀ᶠ z in 𝓝[U] ζ, d z < ε) :
    ∀ z ∈ U, d z ≤ 0 := by
  intro z1 hz1
  by_contra hpos
  push Not at hpos
  set a := d z1 with ha
  set A : Set ℂ := {z | z ∈ U ∧ a ≤ d z} with hA
  have hAU : A ⊆ U := fun z hz ↦ hz.1
  have hclA : closure A ⊆ U := by
    intro ζ hζ
    by_contra hζU
    have hfr : ζ ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨closure_mono hAU hζ, hζU⟩
    have hne : (𝓝[A] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ
    have hev2 : ∀ᶠ z in 𝓝[A] ζ, d z < a := nhdsWithin_mono ζ hAU (hbd ζ hfr a hpos)
    have hev3 : ∀ᶠ z in 𝓝[A] ζ, a ≤ d z := eventually_nhdsWithin_of_forall fun z hz ↦ hz.2
    obtain ⟨z, h1, h2⟩ := (hev2.and hev3).exists
    linarith
  have hK : IsCompact (closure A) := (hUb.subset hAU).isCompact_closure
  have hdc : ContinuousOn d (closure A) := hd.mono hclA
  have hz1A : z1 ∈ closure A := subset_closure ⟨hz1, le_refl _⟩
  obtain ⟨zs, hzs, hmax⟩ := hK.exists_isMaxOn ⟨z1, hz1A⟩ hdc
  have hSU : ∀ z ∈ U, d z ≤ d zs := by
    intro z hz
    by_cases h : a ≤ d z
    · exact hmax (subset_closure ⟨hz, h⟩)
    · push Not at h
      have : a ≤ d zs := hmax hz1A
      linarith
  have hMcl : IsClosed (closure A ∩ d ⁻¹' {d zs}) :=
    hdc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hMc : IsCompact (closure A ∩ d ⁻¹' {d zs}) :=
    hK.of_isClosed_subset hMcl Set.inter_subset_left
  obtain ⟨z0, hz0, hz0max⟩ :=
    hMc.exists_isMaxOn ⟨zs, hzs, rfl⟩ Complex.continuous_re.continuousOn
  have hz0U : z0 ∈ U := hclA hz0.1
  have hdz0 : d z0 = d zs := hz0.2
  obtain ⟨r₀, hr₀, hmean⟩ := hm z0 hz0U
  obtain ⟨η, hη, hηball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz0U)
  set r : ℝ := min η r₀ / 2 with hr
  have hmin : 0 < min η r₀ := lt_min hη hr₀
  have hr0 : 0 < r := by positivity
  have hrη : r ≤ η := by
    have := min_le_left η r₀
    linarith
  have hrr₀ : r < r₀ := by
    have := min_le_right η r₀
    linarith
  have hsph : sphere z0 r ⊆ U := fun w hw ↦
    hηball (closedBall_subset_closedBall hrη (sphere_subset_closedBall hw))
  have hlt : Real.circleAverage d z0 r < d zs := by
    refine combQS_plane_mean_lt hr0 (hd.mono hsph) (fun w hw ↦ hSU w (hsph hw)) ?_
    intro w hw hre
    refine lt_of_le_of_ne (hSU w (hsph hw)) fun heq ↦ ?_
    have hwA : w ∈ A := ⟨hsph hw, by rw [heq]; exact hmax hz1A⟩
    have hwM : w ∈ closure A ∩ d ⁻¹' {d zs} := ⟨subset_closure hwA, heq⟩
    have hle : w.re ≤ z0.re := hz0max hwM
    linarith
  rw [hmean r hr0 hrr₀, hdz0] at hlt
  exact lt_irrefl _ hlt

/-- **Converse of the mean value property.** A function continuous on an open set `V` whose
average over every sufficiently small circle about every point of `V` equals its value at the
centre is harmonic on `V`. -/
theorem combQS_plane_harmonic_of_mean {f : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hf : ContinuousOn f V)
    (hm : ∀ z ∈ V, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      Real.circleAverage f z r = f z) :
    InnerProductSpace.HarmonicOnNhd f V := by
  intro z₀ hz₀
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hz₀)
  have hballV : ball z₀ r ⊆ V := ball_subset_closedBall.trans hsub
  have hfs : ContinuousOn f (sphere z₀ r) := hf.mono (sphere_subset_closedBall.trans hsub)
  set P : ℂ → ℝ := combRS_poisson f z₀ r with hP
  have hPh : InnerProductSpace.HarmonicOnNhd P (ball z₀ r) := combRS_poisson_harmonic hr hfs
  have hcmp : ∀ σ : ℝ, ∀ z ∈ ball z₀ r, σ * (f z - P z) ≤ 0 := by
    intro σ
    refine combQS_plane_le_zero_of_mean (d := fun z ↦ σ * (f z - P z)) isOpen_ball
      isBounded_ball ?_ ?_ ?_
    · exact continuousOn_const.mul ((hf.mono hballV).sub hPh.continuousOn)
    · intro z hz
      obtain ⟨r₀, hr₀, hmean⟩ := hm z (hballV hz)
      have hr₁ : 0 < r - dist z z₀ := sub_pos.2 (mem_ball.1 hz)
      refine ⟨min r₀ (r - dist z z₀), lt_min hr₀ hr₁, fun s hs hs' ↦ ?_⟩
      have hs₀ : s < r₀ := lt_of_lt_of_le hs' (min_le_left _ _)
      have hs₁ : s < r - dist z z₀ := lt_of_lt_of_le hs' (min_le_right _ _)
      have hcb : closedBall z s ⊆ ball z₀ r := by
        intro w hw
        rw [mem_closedBall] at hw
        rw [mem_ball]
        have := dist_triangle w z z₀
        linarith
      have hfi : CircleIntegrable f z s :=
        (hf.mono ((sphere_subset_closedBall.trans hcb).trans hballV)).circleIntegrable hs.le
      have hPi : CircleIntegrable P z s :=
        (hPh.continuousOn.mono (sphere_subset_closedBall.trans hcb)).circleIntegrable hs.le
      have hPm : Real.circleAverage P z s = P z := by
        apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
        rw [abs_of_pos hs]
        exact fun w hw ↦ hPh w (hcb hw)
      have h1 : Real.circleAverage (fun w ↦ σ * (f w - P w)) z s =
          σ * Real.circleAverage (fun w ↦ f w - P w) z s :=
        Real.circleAverage_fun_smul (a := σ) (f := fun w ↦ f w - P w)
      rw [h1, Real.circleAverage_fun_sub hfi hPi, hmean s hs hs₀, hPm]
    · intro ζ hζ ε hε
      rw [frontier_ball z₀ hr.ne'] at hζ
      have hζV : ζ ∈ V := hsub (sphere_subset_closedBall hζ)
      have huc : Tendsto f (𝓝[ball z₀ r] ζ) (𝓝 (f ζ)) :=
        (hf.continuousAt (hV.mem_nhds hζV)).tendsto.mono_left nhdsWithin_le_nhds
      have hPt : Tendsto P (𝓝[ball z₀ r] ζ) (𝓝 (f ζ)) := combRS_poisson_tendsto hr hfs hζ
      have hT := (huc.sub hPt).const_mul σ
      rw [sub_self, mul_zero] at hT
      exact hT.eventually (gt_mem_nhds hε)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hPh z₀ (mem_ball_self hr))
  filter_upwards [ball_mem_nhds z₀ hr] with y hy
  have h1 := hcmp 1 y hy
  have h2 := hcmp (-1) y hy
  linarith

/-- **Maximum principle on a closed disc.** A function harmonic near `closedBall c ρ` and
bounded by `M` on the circle is bounded by `M` on the closed disc. -/
theorem combQS_plane_le_of_sphere {H : ℂ → ℝ} {c : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hH : InnerProductSpace.HarmonicOnNhd H (closedBall c ρ))
    (hM : ∀ z ∈ sphere c ρ, H z ≤ M) : ∀ z ∈ closedBall c ρ, H z ≤ M := by
  have key : ∀ z ∈ ball c ρ, H z - M ≤ 0 := by
    apply combRS_tools_le_zero_of_frontier isOpen_ball isBounded_ball
    · intro z hz
      exact (hH z (ball_subset_closedBall hz)).sub
        (InnerProductSpace.harmonicAt_const (x := z) M)
    · intro ζ hζ ε hε
      rw [frontier_ball c hρ.ne'] at hζ
      have hc : ContinuousAt H ζ := (hH ζ (sphere_subset_closedBall hζ)).1.continuousAt
      have hlt : H ζ < M + ε := by linarith [hM ζ hζ]
      filter_upwards [nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds hlt))] with z hz
      linarith
  intro z hz
  rcases eq_or_lt_of_le (mem_closedBall.1 hz) with h | h
  · exact hM z (mem_sphere.2 h)
  · linarith [key z (mem_ball.2 h)]

/-- `|log |1 - ζ|| ≤ -log (1 - s)` for `|ζ| ≤ s < 1`. -/
theorem combQS_plane_abs_log_one_sub {ζ : ℂ} {s : ℝ} (hζ : ‖ζ‖ ≤ s) (hs : s < 1) :
    |Real.log ‖1 - ζ‖| ≤ -Real.log (1 - s) := by
  have hs0 : 0 ≤ s := (norm_nonneg ζ).trans hζ
  have h1 : 1 - s ≤ ‖1 - ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one] at this
    linarith
  have h2 : ‖1 - ζ‖ ≤ 1 + s := by
    have := norm_sub_le (1 : ℂ) ζ
    rw [norm_one] at this
    linarith
  have hpos : 0 < 1 - s := by linarith
  have hpos2 : 0 < ‖1 - ζ‖ := lt_of_lt_of_le hpos h1
  rw [abs_le]
  constructor
  · rw [neg_neg]
    exact Real.log_le_log hpos h1
  · rw [← Real.log_inv]
    apply Real.log_le_log hpos2
    refine h2.trans ?_
    rw [← one_div, le_div_iff₀ hpos]
    nlinarith

/-- **Product over the vertices of a regular polygon.** With `ω = e^{2πi/n}`:
`Π_{k<n} (x - ω^k y) = x^n - y^n`. -/
theorem combQS_plane_prod_roots {n : ℕ} (hn : 0 < n) (x y : ℂ) :
    ∏ k ∈ Finset.range n, (x - Complex.exp (2 * Real.pi * Complex.I / n) ^ k * y) =
      x ^ n - y ^ n := by
  have hω := Complex.isPrimitiveRoot_exp n hn.ne'
  have hinj : Set.InjOn (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I / n) ^ k)
      (Finset.range n : Set ℕ) := by
    intro i hi j hj h
    exact hω.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have himg : (Finset.range n).image (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I / n) ^ k)
      = Polynomial.nthRootsFinset n (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro μ hμ
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hμ
      rw [Polynomial.mem_nthRootsFinset hn, ← pow_mul, mul_comm k n, pow_mul, hω.pow_eq_one,
        one_pow]
    · rw [hω.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [hω.pow_sub_pow_eq_prod_sub_mul x y hn, ← himg, Finset.prod_image hinj]

/-- **Logarithmic means over the vertices of a regular polygon.** For the `n` points
`z_k = c + ρ e^{2πik/n}` of the circle of radius `ρ` and `z` with `|z - c| ≥ ρ₁ > ρ`:
`|(1/n) Σ_k log |z - z_k| - log |z - c|| ≤ -log (1 - (ρ/ρ₁)ⁿ)`
(the left side is `(1/n) |log |1 - (ρ/(z - c))ⁿ||`). -/
theorem combQS_plane_roots_mean_bound {n : ℕ} (hn : 0 < n) {c z : ℂ} {ρ ρ₁ : ℝ} (hρ : 0 < ρ)
    (hρ₁ : ρ < ρ₁) (hz : ρ₁ ≤ ‖z - c‖) :
    |(∑ k ∈ Finset.range n,
        Real.log ‖z - circleMap c ρ (2 * Real.pi * (k : ℝ) / (n : ℝ))‖) / (n : ℝ) -
      Real.log ‖z - c‖| ≤ -Real.log (1 - (ρ / ρ₁) ^ n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hρ₁0 : 0 < ρ₁ := hρ.trans hρ₁
  set ζ : ℂ := z - c with hζ
  have hζpos : 0 < ‖ζ‖ := hρ₁0.trans_le hz
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 hζpos
  have hterm : ∀ k : ℕ, z - circleMap c ρ (2 * Real.pi * (k : ℝ) / (n : ℝ)) =
      ζ - Complex.exp (2 * Real.pi * Complex.I / n) ^ k * (ρ : ℂ) := by
    intro k
    rw [← Complex.exp_natCast_mul, circleMap, hζ]
    have : ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi * Complex.I / n) := by
      push_cast
      ring
    rw [this]
    ring
  have hprod : ∏ k ∈ Finset.range n, (ζ - Complex.exp (2 * Real.pi * Complex.I / n) ^ k * (ρ : ℂ))
      = ζ ^ n * (1 - ((ρ : ℂ) / ζ) ^ n) := by
    rw [combQS_plane_prod_roots hn, div_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (pow_ne_zero n hζ0)]
  set u : ℂ := ((ρ : ℂ) / ζ) ^ n with hu
  have hunorm : ‖u‖ ≤ (ρ / ρ₁) ^ n := by
    rw [hu, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hρ.le hρ₁0 hz) n
  have hs1 : (ρ / ρ₁) ^ n < 1 :=
    pow_lt_one₀ (by positivity) ((div_lt_one hρ₁0).2 hρ₁) hn.ne'
  have hbound := combQS_plane_abs_log_one_sub hunorm hs1
  have hu1 : ‖1 - u‖ ≠ 0 := by
    intro h0
    rw [h0, Real.log_zero, abs_zero] at hbound
    have h1 : (1 : ℝ) - (ρ / ρ₁) ^ n ≤ ‖1 - u‖ := by
      have := norm_sub_norm_le (1 : ℂ) u
      rw [norm_one] at this
      linarith
    rw [h0] at h1
    linarith
  have hsum : ∑ k ∈ Finset.range n,
      Real.log ‖z - circleMap c ρ (2 * Real.pi * (k : ℝ) / (n : ℝ))‖ =
      n * Real.log ‖ζ‖ + Real.log ‖1 - u‖ := by
    have hne : ∀ k ∈ Finset.range n,
        ‖ζ - Complex.exp (2 * Real.pi * Complex.I / n) ^ k * (ρ : ℂ)‖ ≠ 0 := by
      intro k hk h0
      have hz0 : ∏ k ∈ Finset.range n,
          ‖ζ - Complex.exp (2 * Real.pi * Complex.I / n) ^ k * (ρ : ℂ)‖ = 0 :=
        Finset.prod_eq_zero hk h0
      rw [← norm_prod, hprod, norm_mul, norm_pow] at hz0
      rcases mul_eq_zero.1 hz0 with h | h
      · exact (pow_ne_zero n hζpos.ne') h
      · exact hu1 h
    simp only [hterm]
    rw [← Real.log_prod hne, ← norm_prod, hprod, norm_mul, norm_pow,
      Real.log_mul (pow_ne_zero n hζpos.ne') hu1, Real.log_pow]
  have hnonneg : 0 ≤ -Real.log (1 - (ρ / ρ₁) ^ n) := (abs_nonneg _).trans hbound
  have heq : (∑ k ∈ Finset.range n,
      Real.log ‖z - circleMap c ρ (2 * Real.pi * (k : ℝ) / (n : ℝ))‖) / (n : ℝ) -
      Real.log ‖ζ‖ = Real.log ‖1 - u‖ / n := by
    rw [hsum]
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hnR]
  exact (div_le_div_of_nonneg_right hbound hnR.le).trans
    (div_le_self hnonneg (by exact_mod_cast hn))

/-- **Logarithm at a simple zero.** If `f` is analytic at `z₀` with `f'(z₀) ≠ 0`, then near
`z₀`, off `z₀`, `log |f z - f z₀| = log |z - z₀| + w z` with `w` harmonic at `z₀`. -/
theorem combQS_plane_log_norm_sub {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hd : deriv f z₀ ≠ 0) :
    ∃ w : ℂ → ℝ, InnerProductSpace.HarmonicAt w z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀, Real.log ‖f z - f z₀‖ = Real.log ‖z - z₀‖ + w z := by
  have h1 := hf.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  have hg : AnalyticAt ℂ (f · - f z₀) z₀ := hf.sub analyticAt_const
  obtain ⟨h, hh, hh0, heq⟩ := (hg.analyticOrderAt_eq_natCast (n := 1)).1 (by simpa using h1)
  refine ⟨fun z ↦ Real.log ‖h z‖, hh.harmonicAt_log_norm hh0, ?_⟩
  have hne : ∀ᶠ z in 𝓝 z₀, h z ≠ 0 := hh.continuousAt.eventually_ne hh0
  filter_upwards [nhdsWithin_le_nhds heq, nhdsWithin_le_nhds hne, self_mem_nhdsWithin]
    with z hz1 hz2 hz3
  have hz4 : f z - f z₀ = (z - z₀) * h z := by
    simpa using hz1
  rw [hz4, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hz3))
    (norm_ne_zero_iff.2 hz2)]

end

end Ising3D
