import Ising.Shared.HighField.Scalar.Physical

/-!
# The radial limit of a scalar in the class `H` (Lemma 3.2 of the source)

For `F` in the class `H` (`HfScalarClass F`):

* `F` is real on `[0, 1)`, with `0 ≤ F'(x) ≤ 1/(2x)` on `(0, 1)`;
* the finite radial limit `F(1⁻) = hfScalarRadial F` exists;
* `0 ≤ F(1⁻) - F(x) ≤ -(log x)/2` for `0 < x < 1`, i.e. `0 ≤ F(1⁻) - F(e^{-2h}) ≤ h`.

For the physical scalar, `3K + F*_K(1⁻) = ψ(K)`, the zero-field pressure.
-/

open Filter Topology Metric

namespace Ising3D

/-- `Re M_F(x) = 1 - 2 x Re F'(x)` at a real point `x`. -/
theorem hfScalarMag_ofReal_re (F : ℂ → ℂ) (x : ℝ) :
    (hfScalarMag F (x : ℂ)).re = 1 - 2 * x * (deriv F (x : ℂ)).re := by
  simp [hfScalarMag]

/-- `Im M_F(x) = -2 x Im F'(x)` at a real point `x`. -/
theorem hfScalarMag_ofReal_im (F : ℂ → ℂ) (x : ℝ) :
    (hfScalarMag F (x : ℂ)).im = -(2 * x * (deriv F (x : ℂ)).im) := by
  simp [hfScalarMag]

/-- For `F` in `H` and `0 < x < 1`: `F'(x)` is real and `0 ≤ F'(x) ≤ 1/(2x)`. -/
theorem hfScalarClass_deriv_bounds {F : ℂ → ℂ} (hF : HfScalarClass F) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    (deriv F (x : ℂ)).im = 0 ∧ 0 ≤ (deriv F (x : ℂ)).re ∧ (deriv F (x : ℂ)).re ≤ 1 / (2 * x) := by
  have him := hF.mag_im_eq_zero x hx0 hx1
  have hle := hF.mag_re_le_one x hx0 hx1
  have hge := hF.mag_re_nonneg (x : ℂ)
    (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0])
  rw [hfScalarMag_ofReal_im] at him
  rw [hfScalarMag_ofReal_re] at hle hge
  have h2x : 0 < 2 * x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h0 : 2 * x * (deriv F (x : ℂ)).im = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact h
  · by_contra hneg
    have : 2 * x * (deriv F (x : ℂ)).re < 0 := mul_neg_of_pos_of_neg h2x (not_le.1 hneg)
    linarith
  · rw [le_div_iff₀ h2x]
    linarith

/-- The real and imaginary parts of `x ↦ F(x)` along the real axis are differentiable inside
the unit interval, with derivatives the real and imaginary parts of `F'(x)`. -/
theorem hfScalarClass_hasDerivAt_re_im {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).re) (deriv F (x : ℂ)).re x ∧
      HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).im) (deriv F (x : ℂ)).im x := by
  have hx' : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hd : HasDerivAt F (deriv F (x : ℂ)) (x : ℂ) :=
    (hF.differentiableAt (isOpen_ball.mem_nhds hx')).hasDerivAt
  refine ⟨hd.real_of_complex, ?_⟩
  have h2 := (hd.const_mul (-Complex.I)).real_of_complex
  simpa using h2

/-- A scalar in `H` is real on `[0, 1)`. -/
theorem hfScalarClass_im_eq_zero {F : ℂ → ℂ} (hF : HfScalarClass F) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : (F (x : ℂ)).im = 0 := by
  rcases hx0.eq_or_lt with rfl | hx0
  · simp [hF.map_zero]
  set ψ : ℝ → ℝ := fun t ↦ (F (t : ℂ)).im with hψ
  have hder : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ 0 t := by
    intro t ht
    have h := (hfScalarClass_hasDerivAt_re_im hF.differentiableOn
      (x := t) (by rw [abs_of_pos ht.1]; exact ht.2)).2
    rwa [(hfScalarClass_deriv_bounds hF ht.1 ht.2).1] at h
  have hconst : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ψ t = ψ x :=
    fun t ht ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hder s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hder s hs).deriv) ht ⟨hx0, hx1⟩
  have hcont : ContinuousAt ψ 0 :=
    (hfScalarClass_hasDerivAt_re_im hF.differentiableOn (x := 0) (by simp)).2.continuousAt
  have h1 : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact (hconst t ht).symm
  have h3 : ψ x = ψ 0 := tendsto_nhds_unique h2 h1
  have h4 : ψ 0 = 0 := by simp [hψ, hF.map_zero]
  exact h3.trans h4

/-- A scalar in `H` is nondecreasing on `(0, 1)`. -/
theorem hfScalarClass_re_monotoneOn {F : ℂ → ℂ} (hF : HfScalarClass F) :
    MonotoneOn (fun x : ℝ ↦ (F (x : ℂ)).re) (Set.Ioo 0 1) := by
  have hder : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (F (x : ℂ)).re) (deriv F (t : ℂ)).re t := fun t ht ↦
    (hfScalarClass_hasDerivAt_re_im hF.differentiableOn
      (x := t) (by rw [abs_of_pos ht.1]; exact ht.2)).1
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioo]
    exact fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro t ht
    rw [(hder t ht).deriv]
    exact (hfScalarClass_deriv_bounds hF ht.1 ht.2).2.1

/-- For `F` in `H` and `0 < x ≤ y < 1`: `F(y) - F(x) ≤ (log y - log x)/2`. -/
theorem hfScalarClass_re_sub_le {F : ℂ → ℂ} (hF : HfScalarClass F) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hy : y < 1) :
    (F (y : ℂ)).re - (F (x : ℂ)).re ≤ (Real.log y - Real.log x) / 2 := by
  have hder : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (F (s : ℂ)).re - Real.log s / 2)
        ((deriv F (t : ℂ)).re - t⁻¹ / 2) t := fun t ht ↦
    ((hfScalarClass_hasDerivAt_re_im hF.differentiableOn
      (x := t) (by rw [abs_of_pos ht.1]; exact ht.2)).1).sub
        ((Real.hasDerivAt_log ht.1.ne').div_const 2)
  have hanti : AntitoneOn (fun s : ℝ ↦ (F (s : ℂ)).re - Real.log s / 2) (Set.Ioo 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
      (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro t ht
      rw [(hder t ht).deriv]
      have h := (hfScalarClass_deriv_bounds hF ht.1 ht.2).2.2
      have e : (1 : ℝ) / (2 * t) = t⁻¹ / 2 := by
        field_simp
      rw [e] at h
      linarith
  have h := hanti ⟨hx, hxy.trans_lt hy⟩ ⟨hx.trans_le hxy, hy⟩ hxy
  simp only at h
  linarith

/-- **Lemma 3.2, existence of the radial limit (real part).** For `F` in `H`,
`Re F(x) → hfScalarRadial F` as `x ↑ 1`. -/
theorem hfScalarRadial_tendsto_re {F : ℂ → ℂ} (hF : HfScalarClass F) :
    Tendsto (fun x : ℝ ↦ (F (x : ℂ)).re) (𝓝[<] 1) (𝓝 (hfScalarRadial F)) := by
  have hmono : MonotoneOn (fun x : ℝ ↦ (F (x : ℂ)).re) (Set.Ioo (1 / 2) 1) :=
    (hfScalarClass_re_monotoneOn hF).mono (Set.Ioo_subset_Ioo (by norm_num) le_rfl)
  have hbdd : BddAbove ((fun x : ℝ ↦ (F (x : ℂ)).re) '' Set.Ioo (1 / 2) 1) := by
    refine ⟨(F ((1 / 2 : ℝ) : ℂ)).re + -Real.log (1 / 2) / 2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h := hfScalarClass_re_sub_le hF (x := 1 / 2) (y := t) (by norm_num) ht.1.le ht.2
    have hlog : Real.log t ≤ 0 := Real.log_nonpos (by linarith [ht.1]) ht.2.le
    simp only
    linarith
  have hlim := hmono.tendsto_nhdsWithin_Ioo_left ⟨3 / 4, by norm_num, by norm_num⟩ hbdd
  rw [hfScalarRadial, hlim.limUnder_eq]
  exact hlim

/-- **Lemma 3.2, existence of the radial limit.** For `F` in `H` the finite real radial limit
`F(1⁻) = lim_{x ↑ 1} F(x)` exists and equals `hfScalarRadial F`. -/
theorem hfScalarRadial_tendsto {F : ℂ → ℂ} (hF : HfScalarClass F) :
    Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 ((hfScalarRadial F : ℝ) : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto (hfScalarRadial F)).comp
    (hfScalarRadial_tendsto_re hF)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  refine Complex.ext ?_ ?_
  · simp
  · simp [hfScalarClass_im_eq_zero hF hx.1.le hx.2]

/-- **Lemma 3.2, the bounds (3.2) in the variable `x`.** For `F` in `H` and `0 < x < 1`:
`0 ≤ F(1⁻) - F(x) ≤ -(log x)/2`. -/
theorem hfScalarRadial_sub_mem {F : ℂ → ℂ} (hF : HfScalarClass F) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) :
    0 ≤ hfScalarRadial F - (F (x : ℂ)).re ∧
      hfScalarRadial F - (F (x : ℂ)).re ≤ -(Real.log x) / 2 := by
  have hlim := hfScalarRadial_tendsto_re hF
  have hev : ∀ᶠ y : ℝ in 𝓝[<] 1, y ∈ Set.Ioo x 1 := Ioo_mem_nhdsLT hx1
  constructor
  · have h : (F (x : ℂ)).re ≤ hfScalarRadial F := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hev] with y hy
      exact hfScalarClass_re_monotoneOn hF ⟨hx0, hx1⟩ ⟨hx0.trans hy.1, hy.2⟩ hy.1.le
    linarith
  · have h : hfScalarRadial F ≤ (F (x : ℂ)).re + -(Real.log x) / 2 := by
      refine le_of_tendsto hlim ?_
      filter_upwards [hev] with y hy
      have h1 := hfScalarClass_re_sub_le hF hx0 hy.1.le hy.2
      have hlog : Real.log y ≤ 0 := Real.log_nonpos (hx0.trans hy.1).le hy.2.le
      linarith
    linarith

/-- **Lemma 3.2, the bounds (3.2).** For `F` in `H` and `h > 0`:
`0 ≤ F(1⁻) - F(e^{-2h}) ≤ h`. -/
theorem hfScalarRadial_sub_exp_mem {F : ℂ → ℂ} (hF : HfScalarClass F) {h : ℝ} (hh : 0 < h) :
    0 ≤ hfScalarRadial F - (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re ∧
      hfScalarRadial F - (F ((Real.exp (-2 * h) : ℝ) : ℂ)).re ≤ h := by
  have h1 := hfScalarRadial_sub_mem hF (Real.exp_pos (-2 * h))
    (Real.exp_lt_one_iff.2 (by linarith))
  rw [Real.log_exp] at h1
  exact ⟨h1.1, h1.2.trans_eq (by ring)⟩

/-- For `K ≥ 0` the radial limit of the physical scalar is `ψ(K) - 3K`. -/
theorem hfScalarRadial_hfScalar {K : ℝ} (hK : 0 ≤ K) :
    hfScalarRadial (hfScalar K) = isoPressure K - 3 * K := by
  have hlog : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun x hx ↦ hx
  have hh : Tendsto (fun x : ℝ ↦ -(Real.log x) / 2) (𝓝[<] 1) (𝓝 0) := by
    simpa using hlog.neg.div_const 2
  have hP : Tendsto (fun x : ℝ ↦ pressure (fun _ ↦ K) (-(Real.log x) / 2)) (𝓝[<] 1)
      (𝓝 (isoPressure K)) := by
    have hup := (tendsto_const_nhds (x := isoPressure K)).add hh
    rw [add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hev] with x hx
      exact isoPressure_le_pressure_field K _ (by linarith [Real.log_neg hx.1 hx.2])
    · filter_upwards [hev] with x hx
      linarith [pressure_field_sub_le K (-(Real.log x) / 2)
        (by linarith [Real.log_neg hx.1 hx.2])]
  have hlim : Tendsto (fun x : ℝ ↦ (hfScalar K (x : ℂ)).re) (𝓝[<] 1)
      (𝓝 (isoPressure K - 3 * K)) := by
    have := (hP.sub_const (3 * K)).add (hlog.div_const 2)
    rw [zero_div, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hev] with x hx
    rw [hfScalar_ofReal hK hx.1 hx.2, Complex.ofReal_re]
  rw [hfScalarRadial, hlim.limUnder_eq]

/-- **G1, physical identification of the zero-field value.** For `K ≥ 0`,
`p_{F*_K} = 3K + F*_K(1⁻) = ψ(K)`, the zero-field pressure. -/
theorem hfScalarZeroField_hfScalar {K : ℝ} (hK : 0 ≤ K) :
    hfScalarZeroField K (hfScalar K) = isoPressure K := by
  rw [hfScalarZeroField, hfScalarRadial_hfScalar hK]
  ring

end Ising3D
