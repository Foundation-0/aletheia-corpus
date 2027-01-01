import Ising.Shared.HighField.Scalar.Definitions

/-!
# Scalar bounds from complex positivity (Lemma 3.1 of the source)

For every `F` holomorphic on the open unit disc with `Re M_F ≥ 0`, where
`M_F(z) = 1 - 2 z F'(z)`:

* `‖M_F(z) - 1‖ (1 - ‖z‖) ≤ 2 ‖z‖` (Schwarz lemma for the Cayley transform
  `g = (M_F - 1)/(M_F + 1)`),
* `‖F'(z)‖ ≤ 1/(1 - ‖z‖)`,
* `‖F(z)‖ ≤ -log(1 - ‖z‖)` if moreover `F 0 = 0`.

No coefficient input and no real-axis hypothesis is used.
-/

open Filter Topology Metric

namespace Ising3D

/-- `M_F(0) = 1` for every `F`. -/
theorem hfScalarMag_zero (F : ℂ → ℂ) : hfScalarMag F 0 = 1 := by
  simp [hfScalarMag]

/-- If `F` is holomorphic on the open unit disc, so is `M_F`. -/
theorem hfScalarMag_differentiableOn {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) :
    DifferentiableOn ℂ (hfScalarMag F) (ball 0 1) := by
  have hd : DifferentiableOn ℂ (deriv F) (ball 0 1) := hF.deriv isOpen_ball
  have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ 2 * z) (ball 0 1) :=
    (differentiableOn_const 2).mul differentiableOn_id
  exact (differentiableOn_const 1).sub (h2.mul hd)

/-- **Schwarz step.** If `F` is holomorphic on the open unit disc and `Re M_F ≥ 0` there, then
`‖M_F(z) - 1‖ (1 - ‖z‖) ≤ 2 ‖z‖`, i.e. `‖M_F(z) - 1‖ ≤ 2‖z‖/(1 - ‖z‖)`. -/
theorem hfScalarMag_norm_sub_one_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖hfScalarMag F z - 1‖ * (1 - ‖z‖) ≤ 2 * ‖z‖ := by
  have hMd := hfScalarMag_differentiableOn hF
  have hne : ∀ w : ℂ, ‖w‖ < 1 → hfScalarMag F w + 1 ≠ 0 := by
    intro w hw h0
    have h1 := congrArg Complex.re h0
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at h1
    linarith [hre w hw]
  have hle : ∀ w : ℂ, ‖w‖ < 1 → ‖hfScalarMag F w - 1‖ ≤ ‖hfScalarMag F w + 1‖ := by
    intro w hw
    have h := hre w hw
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im]
    nlinarith
  set g : ℂ → ℂ := fun w ↦ (hfScalarMag F w - 1) / (hfScalarMag F w + 1) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hMd.sub_const 1).div (hMd.add_const 1) fun w hw ↦ hne w (mem_ball_zero_iff.1 hw)
  have hmaps : Set.MapsTo g (ball 0 1) (closedBall 0 1) := by
    intro w hw
    have hw' := mem_ball_zero_iff.1 hw
    rw [mem_closedBall_zero_iff, hg, norm_div]
    exact div_le_one_of_le₀ (hle w hw') (norm_nonneg _)
  have hg0 : g 0 = 0 := by
    simp [hg, hfScalarMag_zero]
  have hS : ‖g z‖ ≤ ‖z‖ := Complex.norm_le_norm_of_mapsTo_ball hgd hmaps hg0 hz
  have hmul : hfScalarMag F z - 1 = g z * (hfScalarMag F z + 1) := by
    rw [hg]
    exact (div_mul_cancel₀ _ (hne z hz)).symm
  have hadd : ‖hfScalarMag F z + 1‖ ≤ ‖hfScalarMag F z - 1‖ + 2 := by
    have e : hfScalarMag F z + 1 = (hfScalarMag F z - 1) + 2 := by ring
    calc ‖hfScalarMag F z + 1‖ = ‖(hfScalarMag F z - 1) + 2‖ := by rw [← e]
      _ ≤ ‖hfScalarMag F z - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = ‖hfScalarMag F z - 1‖ + 2 := by simp
  have h1 : ‖hfScalarMag F z - 1‖ ≤ ‖z‖ * (‖hfScalarMag F z - 1‖ + 2) := by
    calc ‖hfScalarMag F z - 1‖ = ‖g z‖ * ‖hfScalarMag F z + 1‖ := by
          conv_lhs => rw [hmul]
          exact norm_mul _ _
      _ ≤ ‖z‖ * (‖hfScalarMag F z - 1‖ + 2) :=
          mul_le_mul hS hadd (norm_nonneg _) (norm_nonneg _)
  nlinarith [h1]

/-- **Lemma 3.1, derivative bound.** If `F` is holomorphic on the open unit disc and
`Re M_F ≥ 0` there, then `‖F'(z)‖ ≤ 1/(1 - ‖z‖)` for `|z| < 1`. -/
theorem hfScalar_norm_deriv_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv F z‖ ≤ 1 / (1 - ‖z‖) := by
  have key : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → ‖deriv F w‖ ≤ 1 / (1 - ‖w‖) := by
    intro w hw hw0
    have h := hfScalarMag_norm_sub_one_le hF hre hw
    have e : hfScalarMag F w - 1 = -(2 * w * deriv F w) := by
      unfold hfScalarMag
      ring
    rw [e, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat] at h
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h1 : 0 < 1 - ‖w‖ := by linarith
    rw [le_div_iff₀ h1]
    have h2 : 2 * ‖w‖ * (‖deriv F w‖ * (1 - ‖w‖)) ≤ 2 * ‖w‖ * 1 := by
      calc 2 * ‖w‖ * (‖deriv F w‖ * (1 - ‖w‖)) = 2 * ‖w‖ * ‖deriv F w‖ * (1 - ‖w‖) := by ring
        _ ≤ 2 * ‖w‖ := h
        _ = 2 * ‖w‖ * 1 := (mul_one _).symm
    exact le_of_mul_le_mul_left h2 (by positivity)
  rcases eq_or_ne z 0 with rfl | hz0
  · have hd : DifferentiableOn ℂ (deriv F) (ball 0 1) := hF.deriv isOpen_ball
    have hc : ContinuousAt (deriv F) 0 :=
      hd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)
    have h1 : Tendsto (fun w : ℂ ↦ ‖deriv F w‖) (𝓝[≠] 0) (𝓝 ‖deriv F 0‖) :=
      (hc.norm.tendsto).mono_left nhdsWithin_le_nhds
    have hne : (1 : ℝ) - ‖(0 : ℂ)‖ ≠ 0 := by norm_num
    have hc2 : ContinuousAt (fun w : ℂ ↦ 1 / (1 - ‖w‖)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuous_norm.continuousAt) hne
    have h2 : Tendsto (fun w : ℂ ↦ 1 / (1 - ‖w‖)) (𝓝[≠] 0) (𝓝 (1 / (1 - ‖(0 : ℂ)‖))) :=
      hc2.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    have hball : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ∈ ball (0 : ℂ) 1 :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos)
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hw0
    exact key w (mem_ball_zero_iff.1 hw) hw0
  · exact key z hz hz0

/-- **Lemma 3.1, logarithmic bound.** If `F` is holomorphic on the open unit disc, `F 0 = 0` and
`Re M_F ≥ 0` there, then `‖F(z)‖ ≤ -log(1 - ‖z‖)` for `|z| < 1`. -/
theorem hfScalar_norm_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    (hre : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖F z‖ ≤ -Real.log (1 - ‖z‖) := by
  have hmem : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ‖(t : ℂ) * z‖ < 1 := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz
  have hpos : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 0 < 1 - t * ‖z‖ := by
    intro t ht
    have := mul_le_of_le_one_left (norm_nonneg z) ht.2
    linarith
  have hderiv : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun s : ℝ ↦ F ((s : ℂ) * z)) (deriv F ((t : ℂ) * z) * z) t := by
    intro t ht
    have hd : HasDerivAt F (deriv F ((t : ℂ) * z)) ((t : ℂ) * z) :=
      ((hF.differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (hmem t ht)))).hasDerivAt)
    have hin : HasDerivAt (fun w : ℂ ↦ w * z) z (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const z
    exact (hd.comp (t : ℂ) hin).comp_ofReal
  have hB : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s * ‖z‖)) (‖z‖ / (1 - t * ‖z‖)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s * ‖z‖) (-‖z‖) t := by
      simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_sub 1
    have h2 := (h1.log (hpos t ht).ne').neg
    convert h2 using 1
    ring
  have hcont : ContinuousOn (fun s : ℝ ↦ F ((s : ℂ) * z)) (Set.Icc 0 1) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hBcont : ContinuousOn (fun s : ℝ ↦ -Real.log (1 - s * ‖z‖)) (Set.Icc 0 1) := fun t ht ↦
    (hB t ht).continuousAt.continuousWithinAt
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s : ℝ ↦ F ((s : ℂ) * z)) (f' := fun t : ℝ ↦ deriv F ((t : ℂ) * z) * z)
    (B := fun s : ℝ ↦ -Real.log (1 - s * ‖z‖)) (B' := fun t : ℝ ↦ ‖z‖ / (1 - t * ‖z‖))
    (a := 0) (b := 1) hcont
    (fun t ht ↦ (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [hF0]) hBcont
    (fun t ht ↦ (hB t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have h := hfScalar_norm_deriv_le hF hre (hmem t ht')
      have hn : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [hn] at h
      rw [norm_mul]
      calc ‖deriv F ((t : ℂ) * z)‖ * ‖z‖ ≤ 1 / (1 - t * ‖z‖) * ‖z‖ :=
            mul_le_mul_of_nonneg_right h (norm_nonneg z)
        _ = ‖z‖ / (1 - t * ‖z‖) := by ring)
  have h1 := hmain (Set.right_mem_Icc.2 zero_le_one)
  simpa using h1

end Ising3D
