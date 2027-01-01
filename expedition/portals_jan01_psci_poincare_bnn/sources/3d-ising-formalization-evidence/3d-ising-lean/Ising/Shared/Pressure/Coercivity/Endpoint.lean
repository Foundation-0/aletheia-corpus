import Ising.Shared.Pressure.Coercivity.Convex

/-!
# Curvature floors: the pressure near `K = 0` and its right derivative

Tools for stage C5 of the module `coerc_` (claim SCALAR-COMPACT-COERCIVITY-v2).

* `coerc_isoPressure_upper`: for `0 ≤ K ≤ 1/100`, `ψ(K) - log 2 ≤ (3/2) K² + C K⁴` with
  `C = 192 · 2700²`. It comes from the high-temperature series of the library
  (`isoPressure_eq_series`), whose coefficients of order `0` and `1` vanish, and the coefficient
  bound `abs_coeff_isotropicSeries_le`.
* `coerc_log_two_le_isoPressure`: `ψ(K) ≥ log 2` for `K ≥ 0`.
* `coerc_hasDerivWithinAt_rderiv`: the right derivative `ψ'_+(a)` exists at every `a ≥ 0` (the
  slopes of the convex function `ψ` from `a` are monotone and bounded below by `U(a) ≥ 0`).
* `coerc_rderiv_zero`: `ψ'_+(0) = 0`.
* `coerc_zslope_tendsto`: for `a > 0`, the slope of `ψ` with respect to the temperature
  coordinate `z = log cosh 6K` between `a` and `x` tends to `ψ'_+(a) / (6 tanh 6a)` as `x → a⁺`.
-/

open Filter Topology

namespace Ising3D

/-! ### Elementary bounds -/

/-- `tanh K ≥ 0` for `K ≥ 0`. -/
theorem coerc_tanh_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ Real.tanh K := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hK) (Real.cosh_pos _).le

/-- `tanh K ≤ K` for `K ≥ 0` (the derivative of `tanh` is `sech² ≤ 1`). -/
theorem coerc_tanh_le_self {K : ℝ} (hK : 0 ≤ K) : Real.tanh K ≤ K := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ y - Real.tanh y) (1 - 1 / Real.cosh x ^ 2) x :=
    fun x ↦ (hasDerivAt_id' x).sub (coerc_hasDerivAt_tanh x)
  have hmono : MonotoneOn (fun y ↦ y - Real.tanh y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
    rw [(hd x).deriv, sub_nonneg, div_le_one (by positivity)]
    exact one_le_pow₀ (Real.one_le_cosh x)
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hK) hK
  simp only [Real.tanh_zero, sub_zero] at h
  linarith

/-- `log cosh x ≤ x² / 2`. -/
theorem coerc_log_cosh_le (x : ℝ) : Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by
  have h := Real.log_le_log (Real.cosh_pos x) (Real.cosh_le_exp_half_sq x)
  rwa [Real.log_exp] at h

/-- `cosh y ≥ 1 + y² / 2`. -/
theorem coerc_one_add_sq_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have e : Real.cosh y = 1 + 2 * Real.sinh (y / 2) ^ 2 := by
    have h := Real.cosh_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring, Real.cosh_sq] at h
    linarith
  have hs : (y / 2) ^ 2 ≤ Real.sinh (y / 2) ^ 2 := by
    rw [← sq_abs (y / 2), ← sq_abs (Real.sinh (y / 2)), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.2 (abs_nonneg _)) 2
  rw [e]
  nlinarith

/-- `log cosh y ≥ (y²/2) / (1 + y²/2)`. -/
theorem coerc_log_cosh_ge (y : ℝ) :
    y ^ 2 / 2 / (1 + y ^ 2 / 2) ≤ Real.log (Real.cosh y) := by
  have hpos : 0 < 1 + y ^ 2 / 2 := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 := Real.log_le_log hpos (coerc_one_add_sq_le_cosh y)
  have e : 1 - (1 + y ^ 2 / 2)⁻¹ = y ^ 2 / 2 / (1 + y ^ 2 / 2) := by
    rw [eq_div_iff hpos.ne', sub_mul, inv_mul_cancel₀ hpos.ne']
    ring
  linarith

/-- `(2n + 1)³ ≤ 27ⁿ` (from `2n + 1 ≤ 3ⁿ`). -/
theorem coerc_two_mul_add_one_pow_le (n : ℕ) : ((2 : ℝ) * n + 1) ^ 3 ≤ 27 ^ n := by
  have h := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) n
  have h' : (2 : ℝ) * n + 1 ≤ 3 ^ n := by
    norm_num at h
    linarith
  calc ((2 : ℝ) * n + 1) ^ 3 ≤ (3 ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) h' 3
    _ = 27 ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num

/-! ### The pressure near `K = 0` -/

/-- Bound on the isotropic high-temperature series: for `0 ≤ s` with `2700 s ≤ 1/2`,
`|Σ_n p_n sⁿ| ≤ 192 (2700 s)²` (the coefficients of order `0` and `1` vanish and
`|p_n| ≤ 24 (2n+1)³ 100ⁿ ≤ 24 · 2700ⁿ`). -/
theorem coerc_abs_series_le {s : ℝ} (hs0 : 0 ≤ s) (hs : 2700 * s ≤ 1 / 2) :
    |∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * s ^ n| ≤
      192 * (2700 * s) ^ 2 := by
  have hu0 : 0 ≤ 2700 * s := by positivity
  have hb : ∀ n : ℕ, ‖((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * s ^ n‖ ≤
      96 * (2700 * s) ^ 2 * (1 / 2) ^ n := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0 n)]
    match n with
    | 0 =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries]
      simp only [Rat.cast_zero, abs_zero, zero_mul]
      positivity
    | 1 =>
      rw [coeff_one_isotropicSeries]
      simp only [Rat.cast_zero, abs_zero, zero_mul]
      positivity
    | m + 2 =>
      have hc := abs_coeff_isotropicSeries_le (m + 2)
      have hp := coerc_two_mul_add_one_pow_le (m + 2)
      have hum : (2700 * s) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ hu0 hs m
      calc |((PowerSeries.coeff (m + 2) isotropicSeries : ℚ) : ℝ)| * s ^ (m + 2)
          ≤ 24 * 27 ^ (m + 2) * 100 ^ (m + 2) * s ^ (m + 2) := by
            refine mul_le_mul_of_nonneg_right (hc.trans ?_) (pow_nonneg hs0 _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
              (by positivity)
        _ = 24 * (27 ^ (m + 2) * 100 ^ (m + 2)) * s ^ (m + 2) := by ring
        _ = 24 * 2700 ^ (m + 2) * s ^ (m + 2) := by
            rw [← mul_pow]
            norm_num
        _ = 24 * (2700 * s) ^ 2 * (2700 * s) ^ m := by ring
        _ ≤ 24 * (2700 * s) ^ 2 * (1 / 2) ^ m :=
            mul_le_mul_of_nonneg_left hum (by positivity)
        _ = 96 * (2700 * s) ^ 2 * (1 / 2) ^ (m + 2) := by ring
  have h := tsum_of_norm_bounded (hasSum_geometric_two.mul_left (96 * (2700 * s) ^ 2)) hb
  rw [Real.norm_eq_abs] at h
  linarith

/-- **Upper bound near `K = 0`.** For `0 ≤ K ≤ 1/100`,
`ψ(K) - log 2 ≤ (3/2) K² + 192 · 2700² K⁴`. -/
theorem coerc_isoPressure_upper {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 1 / 100) :
    isoPressure K - Real.log 2 ≤ 3 / 2 * K ^ 2 + 192 * 2700 ^ 2 * K ^ 4 := by
  have ht0 := coerc_tanh_nonneg hK0
  have hs : Real.tanh K ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ ht0 (coerc_tanh_le_self hK0) 2
  have hK2 : K ^ 2 ≤ 1 / 10000 := by nlinarith
  have hser := coerc_abs_series_le (s := Real.tanh K ^ 2) (sq_nonneg _) (by linarith)
  have hlc := coerc_log_cosh_le K
  have h4 : (2700 * Real.tanh K ^ 2) ^ 2 ≤ 2700 ^ 2 * K ^ 4 := by
    calc (2700 * Real.tanh K ^ 2) ^ 2 = 2700 ^ 2 * (Real.tanh K ^ 2) ^ 2 := by ring
      _ ≤ 2700 ^ 2 * (K ^ 2) ^ 2 := by gcongr
      _ = 2700 ^ 2 * K ^ 4 := by ring
  have habs := le_abs_self
    (∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * (Real.tanh K ^ 2) ^ n)
  rw [isoPressure_eq_series K (by linarith)]
  linarith

/-- `ψ(K) ≥ log 2` for `K ≥ 0`. -/
theorem coerc_log_two_le_isoPressure {K : ℝ} (hK : 0 ≤ K) : Real.log 2 ≤ isoPressure K := by
  have h := (zeroField_isoPressure_sub_bounds le_rfl hK).1
  have hU := (zeroField_U_bounds_mono.1 0 le_rfl).1
  rw [isoPressure_zero] at h
  nlinarith

/-- The comparison function vanishes at `K = 0`. -/
theorem coerc_g_zero : coerc_g 0 = 0 := by simp [coerc_g]

/-! ### The right derivative -/

/-- The slopes of `ψ` from a point `a ≥ 0` to the right are nonnegative. -/
theorem coerc_slope_nonneg {a y : ℝ} (ha : 0 ≤ a) (hay : a < y) :
    0 ≤ slope isoPressure a y := by
  have h := (zeroField_isoPressure_sub_bounds ha hay.le).1
  have hU := (zeroField_U_bounds_mono.1 a ha).1
  rw [slope_def_field]
  exact div_nonneg (by nlinarith) (by linarith)

/-- The right derivative `ψ'_+(a) = derivWithin ψ (a, ∞) a` exists at every `a ≥ 0`. -/
theorem coerc_hasDerivWithinAt_rderiv {a : ℝ} (ha : 0 ≤ a) :
    HasDerivWithinAt isoPressure (coerc_rderiv a) (Set.Ioi a) a := by
  have hmono : MonotoneOn (slope isoPressure a) (Set.Ioi a) :=
    (coerc_isoPressure_convex.monotoneOn_slope_gt (Set.mem_Ici.2 ha)).mono
      fun y hy ↦ ⟨Set.mem_Ici.2 (ha.trans (le_of_lt hy)), hy⟩
  have hbdd : BddBelow (slope isoPressure a '' Set.Ioi a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact coerc_slope_nonneg ha hy
  have hd : HasDerivWithinAt isoPressure (sInf (slope isoPressure a '' Set.Ioi a))
      (Set.Ioi a) a :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).2 (hmono.tendsto_nhdsGT hbdd)
  rw [coerc_rderiv, hd.derivWithin (uniqueDiffWithinAt_Ioi a)]
  exact hd

/-- The right derivative of the pressure at `K = 0` is `0`: the slopes from `0` lie in
`[0, (3/2) x + C x³]`. -/
theorem coerc_rderiv_zero : coerc_rderiv 0 = 0 := by
  have hup : Tendsto (fun x : ℝ ↦ 3 / 2 * x + 192 * 2700 ^ 2 * x ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ 3 / 2 * x + 192 * 2700 ^ 2 * x ^ 3) := by fun_prop
    convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    norm_num
  have hd : HasDerivWithinAt isoPressure 0 (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact coerc_slope_nonneg le_rfl hx
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100)] with x hx
      have h := coerc_isoPressure_upper hx.1.le hx.2.le
      rw [slope_def_field, isoPressure_zero, sub_zero, div_le_iff₀ hx.1]
      have e : (3 / 2 * x + 192 * 2700 ^ 2 * x ^ 3) * x =
          3 / 2 * x ^ 2 + 192 * 2700 ^ 2 * x ^ 4 := by ring
      rw [e]
      exact h
  rw [coerc_rderiv, hd.derivWithin (uniqueDiffWithinAt_Ioi 0)]

/-! ### Slopes in the temperature coordinate -/

/-- Chord slopes of `ψ` in the temperature coordinate, left form: for `0 ≤ x < y < w`,
`(ψ y - ψ x)(z w - z x) ≤ (ψ w - ψ x)(z y - z x)`. -/
theorem coerc_zslope_left {x y w : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyw : y < w) :
    (isoPressure y - isoPressure x) * (coerc_z w - coerc_z x) ≤
      (isoPressure w - isoPressure x) * (coerc_z y - coerc_z x) := by
  have h := coerc_isoPressure_slopes hx hxy hyw
  nlinarith [h]

/-- For `a > 0`, the slope of `ψ` with respect to `z = log cosh 6K` between `a` and `x` tends
to `ψ'_+(a) / (6 tanh 6a)` as `x → a⁺`. -/
theorem coerc_zslope_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ (isoPressure x - isoPressure a) / (coerc_z x - coerc_z a)) (𝓝[>] a)
      (𝓝 (coerc_rderiv a / (6 * Real.tanh (6 * a)))) := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1
    (coerc_hasDerivWithinAt_rderiv ha.le)
  have h2' : HasDerivWithinAt coerc_z (6 * Real.tanh (6 * a)) (Set.Ioi a) a :=
    (coerc_hasDerivAt_z a).hasDerivWithinAt
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1 h2'
  have hne : 6 * Real.tanh (6 * a) ≠ 0 := (mul_pos (by norm_num) (coerc_tanh_six_pos ha)).ne'
  refine (h1.div h2 hne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x - a ≠ 0 := sub_ne_zero.2 (ne_of_gt hx)
  simp only [Pi.div_apply, slope_def_field]
  exact div_div_div_cancel_right₀ hx' _ _

end Ising3D
