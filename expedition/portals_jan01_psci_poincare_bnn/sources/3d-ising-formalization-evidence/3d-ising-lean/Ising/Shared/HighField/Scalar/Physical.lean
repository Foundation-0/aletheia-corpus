import Ising.Shared.HighField.Scalar.Definitions

/-!
# The physical scalar belongs to the class `H` (§2 of the source)

For `K ≥ 0` the scalar `F*_K = hfScalar K` satisfies

* `Re M_{F*_K}(z) ≥ 0` on the open unit disc: with the Lee–Yang measure `μ_K` on the unit circle
  (`exists_leeYang_measure`), `M_{F*_K}(z) = ∫ (1 + zζ)/(1 - zζ) dμ_K(ζ)` (Herglotz form), and
  the integrand has nonnegative real part;
* `M_{F*_K}(x)` is real on `(0, 1)` (real Mayer coefficients);
* `M_{F*_K}(x) ≤ 1` on `(0, 1)`: `F*_K` is nondecreasing there, because
  `h ↦ Ψ(K, h) - h` is nonincreasing (termwise bound on the partition function).

The source obtains the same facts from the finite-volume factorisation and the convergence of
derivatives; the measure `μ_K` is the weak limit of those finite-volume root distributions.
-/

open MeasureTheory Filter Topology Metric

namespace Ising3D

/-! ### Monotonicity of `Ψ(K, h) - h` in the field -/

/-- Raising the field from `h₁` to `h₂ ≥ h₁` multiplies the partition function by at most
`exp ((h₂ - h₁) |Λ|)`. -/
theorem hfScalar_partitionFn_le_exp (Λ : Finset Site) (K : Fin 3 → ℝ) {h₁ h₂ : ℝ}
    (h : h₁ ≤ h₂) :
    partitionFn Λ K h₂ ≤ Real.exp ((h₂ - h₁) * Λ.card) * partitionFn Λ K h₁ := by
  rw [partitionFn, partitionFn, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [boltzmann, boltzmann, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm : ∑ x ∈ Λ, spin S x ≤ Λ.card := by
    have := Finset.sum_le_card_nsmul Λ (spin S) 1 fun x _ ↦ by
      unfold spin
      split_ifs <;> norm_num
    simpa using this
  have := mul_le_mul_of_nonneg_left hm (sub_nonneg.2 h)
  nlinarith [this]

/-- `h ↦ Ψ(K, h) - h` is nonincreasing: `Ψ(K, h₂) - h₂ ≤ Ψ(K, h₁) - h₁` for `h₁ ≤ h₂`. -/
theorem hfScalar_pressure_sub_antitone (K : ℝ) {h₁ h₂ : ℝ} (h : h₁ ≤ h₂) :
    pressure (fun _ ↦ K) h₂ - h₂ ≤ pressure (fun _ ↦ K) h₁ - h₁ := by
  refine le_of_tendsto_of_tendsto' ((tendsto_pressure (fun _ ↦ K) h₂).sub_const h₂)
    ((tendsto_pressure (fun _ ↦ K) h₁).sub_const h₁) fun L ↦ ?_
  set N : ℝ := ((L 0 * L 1 * L 2 : ℕ) : ℝ)
  have hcard : ((box L).card : ℝ) = N := by
    rw [card_box]
  have hlog : Real.log (partitionFn (box L) (fun _ ↦ K) h₂) ≤
      (h₂ - h₁) * N + Real.log (partitionFn (box L) (fun _ ↦ K) h₁) := by
    rw [← hcard, ← Real.log_exp ((h₂ - h₁) * _), ← Real.log_mul (Real.exp_pos _).ne'
      (partitionFn_pos _ _ _).ne']
    exact Real.log_le_log (partitionFn_pos _ _ _) (hfScalar_partitionFn_le_exp _ _ h)
  rcases (Nat.cast_nonneg _ : (0 : ℝ) ≤ N).eq_or_lt with hN | hN
  · have hN0 : N = 0 := hN.symm
    rw [hN0, div_zero, div_zero]
    linarith
  · have h1 : Real.log (partitionFn (box L) (fun _ ↦ K) h₂) / N ≤
        (h₂ - h₁) + Real.log (partitionFn (box L) (fun _ ↦ K) h₁) / N := by
      rw [div_le_iff₀ hN]
      rw [add_mul, div_mul_cancel₀ _ hN.ne']
      exact hlog
    linarith

/-- For `K ≥ 0` the real function `x ↦ F*_K(x)` is nondecreasing on `(0, 1)`. -/
theorem hfScalar_re_monotoneOn {K : ℝ} (hK : 0 ≤ K) :
    MonotoneOn (fun x : ℝ ↦ (hfScalar K (x : ℂ)).re) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  simp only [hfScalar_ofReal hK hx.1 hx.2, hfScalar_ofReal hK hy.1 hy.2, Complex.ofReal_re]
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx.1 hxy
  have h := hfScalar_pressure_sub_antitone K
    (h₁ := -(Real.log y) / 2) (h₂ := -(Real.log x) / 2) (by linarith)
  linarith

/-! ### Herglotz positivity -/

/-- `Re (w/(1 - w)) ≥ -1/2` for `|w| < 1`; equivalently `Re ((1 + w)/(1 - w)) ≥ 0`. -/
theorem hfScalar_re_div_one_sub_ge {w : ℂ} (hw : ‖w‖ < 1) : -(1 / 2 : ℝ) ≤ (w / (1 - w)).re := by
  have hn : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hne : (1 : ℂ) - w ≠ 0 := by
    intro h
    have h1 : w = 1 := (sub_eq_zero.1 h).symm
    rw [h1, norm_one] at hw
    exact lt_irrefl _ hw
  have hpos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 hne
  rw [Complex.div_re, ← add_div, le_div_iff₀ hpos]
  rw [Complex.normSq_apply] at hn ⊢
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  nlinarith

/-- **Herglotz positivity of the physical scalar.** For `K ≥ 0` and `|z| < 1`,
`Re M_{F*_K}(z) ≥ 0`. -/
theorem hfScalarMag_hfScalar_re_nonneg {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    0 ≤ (hfScalarMag (hfScalar K) z).re := by
  obtain ⟨μ, hprob, hinv, hmom⟩ := exists_leeYang_measure K hK
  have := hprob
  have hnorm : ∀ ζ : Circle, ‖z * (ζ : ℂ)‖ = ‖z‖ := fun ζ ↦ by simp
  -- complex moments of the measure
  have hcm : ∀ n : ℕ, ∫ ζ : Circle, (z * (ζ : ℂ)) ^ (n + 1) ∂μ =
      -(((n + 1 : ℕ) : ℂ) * (mayerCoeff (n + 1) K : ℂ) * z ^ (n + 1)) := by
    intro n
    have h1 := integral_coe_zpow_of_map_inv μ hinv ((n + 1 : ℕ) : ℤ)
    rw [Int.natAbs_natCast, hmom (n + 1) (Nat.succ_le_succ (Nat.zero_le n))] at h1
    simp only [zpow_natCast] at h1
    simp_rw [mul_pow]
    rw [integral_const_mul, h1]
    push_cast
    ring
  -- the Herglotz kernel is the sum of the geometric series
  have hsumI : HasSum (fun n : ℕ ↦ ∫ ζ : Circle, (z * (ζ : ℂ)) ^ (n + 1) ∂μ)
      (∫ ζ : Circle, z * (ζ : ℂ) / (1 - z * (ζ : ℂ)) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence
      (F := fun (n : ℕ) (ζ : Circle) ↦ (z * (ζ : ℂ)) ^ (n + 1))
      (f := fun ζ : Circle ↦ z * (ζ : ℂ) / (1 - z * (ζ : ℂ)))
      (fun n _ ↦ ‖z‖ ^ (n + 1)) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
    · fun_prop
    · exact Eventually.of_forall fun ζ ↦ le_of_eq (by rw [norm_pow, hnorm])
    · exact Eventually.of_forall fun _ ↦ by
        simpa [pow_succ] using (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right ‖z‖
    · exact integrable_const _
    · refine Eventually.of_forall fun ζ ↦ ?_
      have hw : ‖z * (ζ : ℂ)‖ < 1 := by rw [hnorm]; exact hz
      have h := (hasSum_geometric_of_norm_lt_one hw).mul_left (z * (ζ : ℂ))
      rw [← div_eq_mul_inv] at h
      convert h using 2 with n
      exact pow_succ' _ _
  -- the series of `z F'(z)`
  have hsumS : Summable fun n : ℕ ↦ ((n : ℂ) * (mayerCoeff n K : ℂ)) * z ^ n := by
    refine Summable.of_norm_bounded (g := fun n ↦ ‖z‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n ↦ ?_
    rw [norm_mul, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) (hfScalar_abs_natCast_mul_mayerCoeff_le hK n)
  have h2 := (hasSum_nat_add_iff' 1).2 hsumS.hasSum
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at h2
  have h3 : HasSum (fun n : ℕ ↦ ∫ ζ : Circle, (z * (ζ : ℂ)) ^ (n + 1) ∂μ)
      (-∑' n : ℕ, ((n : ℂ) * (mayerCoeff n K : ℂ)) * z ^ n) := by
    simp_rw [hcm]
    exact h2.neg
  have hS : ∑' n : ℕ, ((n : ℂ) * (mayerCoeff n K : ℂ)) * z ^ n =
      -∫ ζ : Circle, z * (ζ : ℂ) / (1 - z * (ζ : ℂ)) ∂μ := by
    rw [← h3.unique hsumI, neg_neg]
  -- integrability and positivity of the kernel
  have hne : ∀ ζ : Circle, (1 : ℂ) - z * (ζ : ℂ) ≠ 0 := by
    intro ζ h
    have h1 : z * (ζ : ℂ) = 1 := (sub_eq_zero.1 h).symm
    have h2 := hnorm ζ
    rw [h1, norm_one] at h2
    linarith
  have hint : Integrable (fun ζ : Circle ↦ z * (ζ : ℂ) / (1 - z * (ζ : ℂ))) μ := by
    have hc1 : Continuous fun ζ : Circle ↦ z * (ζ : ℂ) := by fun_prop
    have hc2 : Continuous fun ζ : Circle ↦ 1 - z * (ζ : ℂ) := by fun_prop
    refine Integrable.of_bound (hc1.div hc2 hne).aestronglyMeasurable (‖z‖ / (1 - ‖z‖))
      (Eventually.of_forall fun ζ ↦ ?_)
    · rw [norm_div, hnorm]
      refine div_le_div_of_nonneg_left (norm_nonneg z) (by linarith) ?_
      have := norm_sub_norm_le (1 : ℂ) (z * (ζ : ℂ))
      rw [norm_one, hnorm] at this
      exact this
  have hre : (∫ ζ : Circle, z * (ζ : ℂ) / (1 - z * (ζ : ℂ)) ∂μ).re =
      ∫ ζ : Circle, (z * (ζ : ℂ) / (1 - z * (ζ : ℂ))).re ∂μ := (integral_re hint).symm
  have hlow : -(1 / 2 : ℝ) ≤ ∫ ζ : Circle, (z * (ζ : ℂ) / (1 - z * (ζ : ℂ))).re ∂μ := by
    have hmono := integral_mono (μ := μ) (integrable_const (-(1 / 2 : ℝ))) hint.re
      (fun ζ ↦ hfScalar_re_div_one_sub_ge (w := z * (ζ : ℂ)) (by rw [hnorm]; exact hz))
    simpa using hmono
  have hM : hfScalarMag (hfScalar K) z =
      1 + 2 * ∫ ζ : Circle, z * (ζ : ℂ) / (1 - z * (ζ : ℂ)) ∂μ := by
    unfold hfScalarMag
    rw [mul_assoc, hfScalar_mul_deriv hK hz, hS]
    ring
  have e2 : (2 * ∫ ζ : Circle, z * (ζ : ℂ) / (1 - z * (ζ : ℂ)) ∂μ).re =
      2 * (∫ ζ : Circle, z * (ζ : ℂ) / (1 - z * (ζ : ℂ)) ∂μ).re := by
    simp
  rw [hM, Complex.add_re, Complex.one_re, e2, hre]
  linarith

/-! ### The real axis -/

/-- For `K ≥ 0` and real `|x| < 1` the derivative `F*_K'(x)` is real. -/
theorem hfScalar_deriv_ofReal_im {K : ℝ} (hK : 0 ≤ K) {x : ℝ} (hx : |x| < 1) :
    (deriv (hfScalar K) (x : ℂ)).im = 0 := by
  have hx' : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have e : deriv (hfScalar K) (x : ℂ) =
      ((∑' n : ℕ, ((n : ℝ) * mayerCoeff n K) * x ^ (n - 1) : ℝ) : ℂ) := by
    rw [(hfScalar_hasDerivAt hK hx').deriv, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    push_cast
    rfl
  rw [e, Complex.ofReal_im]

/-- For `K ≥ 0` and `0 < x < 1` the derivative `F*_K'(x)` is nonnegative. -/
theorem hfScalar_deriv_ofReal_re_nonneg {K : ℝ} (hK : 0 ≤ K) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) : 0 ≤ (deriv (hfScalar K) (x : ℂ)).re := by
  have hx' : ‖(x : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hd : HasDerivAt (fun t : ℝ ↦ (hfScalar K (t : ℂ)).re) (deriv (hfScalar K) (x : ℂ)).re x :=
    ((hfScalar_differentiableOn hK).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx'))).hasDerivAt.real_of_complex
  have hmem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have h1 := (hd.hasDerivWithinAt (s := Set.Ioo 0 1)).derivWithin
    (isOpen_Ioo.uniqueDiffWithinAt hmem)
  rw [← h1]
  exact (hfScalar_re_monotoneOn hK).derivWithin_nonneg

/-- **§2 of the source: the physical scalar belongs to `H`.** For `K ≥ 0`, `F*_K = hfScalar K`
is holomorphic on the unit disc, vanishes at `0`, has `Re M ≥ 0` on the disc, and `M` is real
with values in `[0, 1]` on the real interval `(0, 1)`. -/
theorem hfScalar_mem_class {K : ℝ} (hK : 0 ≤ K) : HfScalarClass (hfScalar K) where
  differentiableOn := hfScalar_differentiableOn hK
  map_zero := hfScalar_zero hK
  mag_re_nonneg := fun _ hz ↦ hfScalarMag_hfScalar_re_nonneg hK hz
  mag_im_eq_zero := fun x hx0 hx1 ↦ by
    have h := hfScalar_deriv_ofReal_im hK (x := x) (by rw [abs_of_pos hx0]; exact hx1)
    simp [hfScalarMag, h]
  mag_re_le_one := fun x hx0 hx1 ↦ by
    have h := hfScalar_deriv_ofReal_im hK (x := x) (by rw [abs_of_pos hx0]; exact hx1)
    have h' := hfScalar_deriv_ofReal_re_nonneg hK hx0 hx1
    have e : (hfScalarMag (hfScalar K) (x : ℂ)).re =
        1 - 2 * x * (deriv (hfScalar K) (x : ℂ)).re := by
      simp [hfScalarMag, h]
    rw [e]
    nlinarith [mul_nonneg hx0.le h']

end Ising3D
