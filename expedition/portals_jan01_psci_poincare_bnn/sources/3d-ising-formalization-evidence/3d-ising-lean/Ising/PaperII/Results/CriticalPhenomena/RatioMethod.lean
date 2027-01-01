import Ising.PaperII.Results.Definitions.RatioMethod

/-!
# Paper II, section 8.3 and appendix D.1: the ratio method (C79, C80)

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics

noncomputable section

namespace IsingGalois

/-- **C79 (section 8.3, the ratios).** If `c_r ∼ C v_c^{-r} r^{γ-1}` with `C ≠ 0` and `v_c > 0`,
the ratios `c_{r-1}/c_r` tend to `v_c`. -/
theorem ratio_limit (c : ℕ → ℝ) (C vc γ : ℝ) (hC : C ≠ 0) (hvc : 0 < vc)
    (hc : Tendsto (fun r : ℕ ↦ c r / (C * vc ^ (-(r : ℝ)) * (r : ℝ) ^ (γ - 1))) atTop (𝓝 1)) :
    Tendsto (fun r : ℕ ↦ c (r - 1) / c r) atTop (𝓝 vc) := by
  have hf1 : Tendsto (fun r : ℕ ↦ c (r - 1) /
      (C * vc ^ (-((r - 1 : ℕ) : ℝ)) * ((r - 1 : ℕ) : ℝ) ^ (γ - 1))) atTop (𝓝 1) :=
    hc.comp (tendsto_sub_atTop_nat 1)
  have hq : Tendsto (fun r : ℕ ↦ (1 - 1 / (r : ℝ)) ^ (γ - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℕ ↦ 1 - 1 / (r : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    simpa using h1.rpow_const (Or.inl one_ne_zero)
  have hlim := (hf1.div hc one_ne_zero).mul (hq.const_mul vc)
  rw [show (𝓝 vc) = 𝓝 (1 / 1 * (vc * 1)) by simp]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hpos : (0 : ℝ) < 1 - 1 / (r : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hv : vc ^ (-((r : ℝ) - 1)) = vc ^ (-(r : ℝ)) * vc := by
    rw [show -((r : ℝ) - 1) = -(r : ℝ) + 1 by ring, Real.rpow_add hvc, Real.rpow_one]
  have hp : ((r : ℝ) - 1) ^ (γ - 1) = (r : ℝ) ^ (γ - 1) * (1 - 1 / (r : ℝ)) ^ (γ - 1) := by
    rw [← Real.mul_rpow (by linarith) hpos.le]
    congr 1
    field_simp
  have h1 : vc ^ (-(r : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hvc _).ne'
  have h2 : (r : ℝ) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have h3 : (1 - 1 / (r : ℝ)) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  simp only [Pi.div_apply, hcast, hv, hp]
  generalize (1 - 1 / (r : ℝ)) ^ (γ - 1) = q at h3 ⊢
  field_simp


/-- `ℓ(t) = 2 log(t - 2) - log t - log(t - 4)`: for a pure power `c_r = C v_c^{-r} r^{γ-1}`,
`ℓ_r = (γ - 1) ℓ(r)`. -/
def chRM_aux_ell (t : ℝ) : ℝ := 2 * Real.log (t - 2) - Real.log t - Real.log (t - 4)

/-- `s(t) = (ℓ(t)⁻¹ + ℓ(t - 1)⁻¹)/2`: for a pure power, `s_r = s(r)/(γ - 1)`. -/
def chRM_aux_s (t : ℝ) : ℝ := ((chRM_aux_ell t)⁻¹ + (chRM_aux_ell (t - 1))⁻¹) / 2

/-- `Φ(t) = (s(t) + s(t - 2))/(2 s(t) (s(t) - s(t - 2)))`: for a pure power, the exponent of the
second factor of the modified ratio is `(γ - 1) Φ(r)`. -/
def chRM_aux_phi (t : ℝ) : ℝ :=
  (chRM_aux_s t + chRM_aux_s (t - 2)) / (2 * chRM_aux_s t * (chRM_aux_s t - chRM_aux_s (t - 2)))

/-- `m(t) = log(t - 2) + log(t - 3) - log t - log(t - 1)`: for a pure power, the first factor of
the modified ratio is `v_c exp((γ - 1) m(r)/4)`. -/
def chRM_aux_m (t : ℝ) : ℝ :=
  Real.log (t - 2) + Real.log (t - 3) - Real.log t - Real.log (t - 1)

/-- For `t ≥ 5`, `4/(t - 2)² ≤ ℓ(t) ≤ 4/(t (t - 4))`. -/
theorem chRM_aux_ell_bounds (t : ℝ) (ht : 5 ≤ t) :
    4 / (t - 2) ^ 2 ≤ chRM_aux_ell t ∧ chRM_aux_ell t ≤ 4 / (t * (t - 4)) := by
  have h0 : 0 < t - 4 := by linarith
  have h2 : 0 < t - 2 := by linarith
  have ht0 : 0 < t := by linarith
  have hy : 0 < (t - 2) ^ 2 / (t * (t - 4)) := by positivity
  have he : chRM_aux_ell t = Real.log ((t - 2) ^ 2 / (t * (t - 4))) := by
    rw [Real.log_div (pow_pos h2 2).ne' (mul_pos ht0 h0).ne', Real.log_mul ht0.ne' h0.ne',
      Real.log_pow]
    unfold chRM_aux_ell
    push_cast
    ring
  rw [he]
  constructor
  · calc 4 / (t - 2) ^ 2 = 1 - ((t - 2) ^ 2 / (t * (t - 4)))⁻¹ := by field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hy
  · calc _ ≤ (t - 2) ^ 2 / (t * (t - 4)) - 1 := Real.log_le_sub_one_of_pos hy
      _ = 4 / (t * (t - 4)) := by field_simp; ring

/-- For `t ≥ 5`, `t (t - 4)/4 ≤ ℓ(t)⁻¹ ≤ t (t - 4)/4 + 1`. -/
theorem chRM_aux_ell_inv_bounds (t : ℝ) (ht : 5 ≤ t) :
    t * (t - 4) / 4 ≤ (chRM_aux_ell t)⁻¹ ∧ (chRM_aux_ell t)⁻¹ ≤ t * (t - 4) / 4 + 1 := by
  obtain ⟨h1, h2⟩ := chRM_aux_ell_bounds t ht
  have h0 : 0 < t - 4 := by linarith
  have h2' : 0 < t - 2 := by linarith
  have ht0 : 0 < t := by linarith
  have hp : 0 < 4 / (t - 2) ^ 2 := by positivity
  constructor
  · calc t * (t - 4) / 4 = (4 / (t * (t - 4)))⁻¹ := by rw [inv_div]
      _ ≤ _ := inv_anti₀ (by linarith) h2
  · calc _ ≤ (4 / (t - 2) ^ 2)⁻¹ := inv_anti₀ hp h1
      _ = _ := by rw [inv_div]; ring

/-- For `t ≥ 6`, `s(t)` lies within `1` above `(t (t - 4) + (t - 1)(t - 5))/8`. -/
theorem chRM_aux_s_bounds (t : ℝ) (ht : 6 ≤ t) :
    (t * (t - 4) + (t - 1) * (t - 5)) / 8 ≤ chRM_aux_s t ∧
      chRM_aux_s t ≤ (t * (t - 4) + (t - 1) * (t - 5)) / 8 + 1 := by
  obtain ⟨a1, a2⟩ := chRM_aux_ell_inv_bounds t (by linarith)
  obtain ⟨b1, b2⟩ := chRM_aux_ell_inv_bounds (t - 1) (by linarith)
  unfold chRM_aux_s
  constructor <;> nlinarith

/-- For `t ≥ 10`, `|Φ(t) - 1/t| ≤ 13/t²`. -/
theorem chRM_aux_phi_bound (t : ℝ) (ht : 10 ≤ t) : |chRM_aux_phi t - 1 / t| ≤ 13 / t ^ 2 := by
  obtain ⟨a1, a2⟩ := chRM_aux_s_bounds t (by linarith)
  obtain ⟨b1, b2⟩ := chRM_aux_s_bounds (t - 2) (by linarith)
  unfold chRM_aux_phi
  set S := chRM_aux_s t
  set S' := chRM_aux_s (t - 2)
  have ht0 : 0 < t := by linarith
  have hS : t ^ 2 / 8 ≤ S := by nlinarith
  have hD1 : t - 9 / 2 ≤ S - S' := by nlinarith
  have hD2 : S - S' ≤ t - 5 / 2 := by nlinarith
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hDpos : 0 < S - S' := by linarith
  have hphi : (S + S') / (2 * S * (S - S')) - 1 / t =
      (t - (S - S')) / (t * (S - S')) - 1 / (2 * S) := by
    field_simp
    ring
  rw [hphi]
  have e1 : |(t - (S - S')) / (t * (S - S'))| ≤ 9 / t ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < t * (S - S')),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h : |t - (S - S')| ≤ 9 / 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t), abs_nonneg (t - (S - S'))]
  have e2 : |1 / (2 * S)| ≤ 4 / t ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc _ ≤ |(t - (S - S')) / (t * (S - S'))| + |1 / (2 * S)| := abs_sub _ _
    _ ≤ 9 / t ^ 2 + 4 / t ^ 2 := add_le_add e1 e2
    _ = 13 / t ^ 2 := by ring

/-- For `t ≥ 4`, `m(t) = log(1 - 2/t) + log(1 - 3/t) - log(1 - 1/t)`. -/
theorem chRM_aux_m_eq (t : ℝ) (ht : 4 ≤ t) :
    chRM_aux_m t = Real.log (1 - 2 / t) + Real.log (1 - 3 / t) - Real.log (1 - 1 / t) := by
  have ht0 : 0 < t := by linarith
  have hk : ∀ k : ℝ, k < t → Real.log (1 - k / t) = Real.log (t - k) - Real.log t := by
    intro k hk
    rw [← Real.log_div (by linarith) ht0.ne']
    congr 1
    field_simp
  rw [hk 2 (by linarith), hk 3 (by linarith), hk 1 (by linarith)]
  unfold chRM_aux_m
  ring

/-- For a pure power, `c_n > 0` and `log c_n = log C - n log v_c + (γ - 1) log n` (`n ≥ 1`). -/
theorem chRM_aux_log_c (c : ℕ → ℝ) (C vc γ : ℝ) (hC : 0 < C) (hvc : 0 < vc)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = C * vc ^ (-(r : ℝ)) * (r : ℝ) ^ (γ - 1)) (n : ℕ) (hn : 1 ≤ n) :
    0 < c n ∧ Real.log (c n) = Real.log C - n * Real.log vc + (γ - 1) * Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < vc ^ (-(n : ℝ)) := Real.rpow_pos_of_pos hvc _
  have h2 : 0 < (n : ℝ) ^ (γ - 1) := Real.rpow_pos_of_pos hn' _
  rw [hc n hn]
  refine ⟨by positivity, ?_⟩
  rw [Real.log_mul (by positivity) h2.ne', Real.log_mul hC.ne' h1.ne', Real.log_rpow hvc,
    Real.log_rpow hn']
  ring

/-- For a pure power and `n ≥ 5`, `ℓ_n = (γ - 1) ℓ(n)`. -/
theorem chRM_aux_ellOf (c : ℕ → ℝ) (C vc γ : ℝ) (hC : 0 < C) (hvc : 0 < vc)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = C * vc ^ (-(r : ℝ)) * (r : ℝ) ^ (γ - 1)) (n : ℕ) (hn : 5 ≤ n) :
    ellOf c n = (γ - 1) * chRM_aux_ell n := by
  obtain ⟨p0, l0⟩ := chRM_aux_log_c c C vc γ hC hvc hc n (by omega)
  obtain ⟨p2, l2⟩ := chRM_aux_log_c c C vc γ hC hvc hc (n - 2) (by omega)
  obtain ⟨p4, l4⟩ := chRM_aux_log_c c C vc γ hC hvc hc (n - 4) (by omega)
  unfold ellOf chRM_aux_ell
  rw [Real.log_div (pow_pos p2 2).ne' (mul_pos p0 p4).ne', Real.log_mul p0.ne' p4.ne',
    Real.log_pow, l0, l2, l4, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 4 ≤ n)]
  push_cast
  ring

/-- For a pure power and `n ≥ 6`, `s_n = s(n)/(γ - 1)`. -/
theorem chRM_aux_sOf (c : ℕ → ℝ) (C vc γ : ℝ) (hC : 0 < C) (hvc : 0 < vc)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = C * vc ^ (-(r : ℝ)) * (r : ℝ) ^ (γ - 1)) (n : ℕ) (hn : 6 ≤ n) :
    sOf c n = (γ - 1)⁻¹ * chRM_aux_s n := by
  unfold sOf chRM_aux_s
  rw [chRM_aux_ellOf c C vc γ hC hvc hc n (by omega),
    chRM_aux_ellOf c C vc γ hC hvc hc (n - 1) (by omega), Nat.cast_sub (by omega : 1 ≤ n),
    mul_inv, mul_inv]
  push_cast
  ring

/-- For a pure power with `γ ≠ 1` and `n ≥ 8`, the second factor of the modified ratio is
`exp((γ - 1) Φ(n))`. -/
theorem chRM_aux_ratioExpOf (c : ℕ → ℝ) (C vc γ : ℝ) (hC : 0 < C) (hvc : 0 < vc) (hγ : γ ≠ 1)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = C * vc ^ (-(r : ℝ)) * (r : ℝ) ^ (γ - 1)) (n : ℕ) (hn : 8 ≤ n) :
    ratioExpOf c n = Real.exp ((γ - 1) * chRM_aux_phi n) := by
  have hg : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  unfold ratioExpOf chRM_aux_phi
  rw [chRM_aux_sOf c C vc γ hC hvc hc n (by omega),
    chRM_aux_sOf c C vc γ hC hvc hc (n - 2) (by omega), Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  congr 1
  generalize chRM_aux_s n = a
  generalize chRM_aux_s (n - 2) = b
  rw [show (γ - 1)⁻¹ * a + (γ - 1)⁻¹ * b = (γ - 1)⁻¹ * (a + b) by ring,
    show 2 * ((γ - 1)⁻¹ * a) * ((γ - 1)⁻¹ * a - (γ - 1)⁻¹ * b) =
      (γ - 1)⁻¹ * ((γ - 1)⁻¹ * (2 * a * (a - b))) by ring,
    mul_div_mul_left _ _ (inv_ne_zero hg), div_mul_eq_div_div, div_inv_eq_mul]
  ring

/-- For a pure power and `n ≥ 4`, the first factor of the modified ratio is
`v_c exp((γ - 1) m(n)/4)`. -/
theorem chRM_aux_ratioRootOf (c : ℕ → ℝ) (C vc γ : ℝ) (hC : 0 < C) (hvc : 0 < vc)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = C * vc ^ (-(r : ℝ)) * (r : ℝ) ^ (γ - 1)) (n : ℕ) (hn : 4 ≤ n) :
    ratioRootOf c n = vc * Real.exp ((γ - 1) / 4 * chRM_aux_m n) := by
  obtain ⟨p0, l0⟩ := chRM_aux_log_c c C vc γ hC hvc hc n (by omega)
  obtain ⟨p1, l1⟩ := chRM_aux_log_c c C vc γ hC hvc hc (n - 1) (by omega)
  obtain ⟨p2, l2⟩ := chRM_aux_log_c c C vc γ hC hvc hc (n - 2) (by omega)
  obtain ⟨p3, l3⟩ := chRM_aux_log_c c C vc γ hC hvc hc (n - 3) (by omega)
  unfold ratioRootOf
  rw [Real.rpow_def_of_pos (by positivity), Real.log_div (mul_pos p2 p3).ne' (mul_pos p0 p1).ne',
    Real.log_mul p2.ne' p3.ne', Real.log_mul p0.ne' p1.ne', l0, l1, l2, l3,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), ← Real.exp_log hvc, ← Real.exp_add, Real.exp_log hvc]
  congr 1
  unfold chRM_aux_m
  push_cast
  ring

/-- `log(1 - k/r) = -k/r + O(r⁻²)`. -/
theorem chRM_aux_log_expand (k : ℝ) :
    (fun r : ℕ ↦ Real.log (1 - k / r) + k / r) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) := by
  refine IsBigO.of_bound (2 * k ^ 2) ?_
  have h0 : Tendsto (fun r : ℕ ↦ k / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards
    [h0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 1] with r hr hr1
  rw [Real.dist_eq, sub_zero] at hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have h := Real.abs_log_sub_add_sum_range_le (x := k / r) (by linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_comm,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / r ^ 2)]
  calc _ ≤ |k / r| ^ 2 / (1 - |k / r|) := h
    _ ≤ 2 * |k / r| ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg |k / r|]
    _ = 2 * k ^ 2 * (1 / r ^ 2) := by rw [sq_abs]; field_simp

/-- If `y_r = a/r + O(r⁻²)`, then `exp(y_r) = 1 + a/r + O(r⁻²)`. -/
theorem chRM_aux_exp_expand (y : ℕ → ℝ) (a : ℝ)
    (hy : (fun r : ℕ ↦ y r - a / r) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2)) :
    (fun r : ℕ ↦ Real.exp (y r) - (1 + a / r)) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) := by
  have h21 : (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity), one_mul]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have ha : (fun r : ℕ ↦ a / (r : ℝ)) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r) := by
    exact ((isBigO_refl (fun r : ℕ ↦ (1 : ℝ) / r) atTop).const_mul_left a).congr_left
      (fun r ↦ mul_one_div a _)
  have hy1 : y =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r) := by
    simpa using (hy.trans h21).add ha
  have hy0 : Tendsto y atTop (𝓝 0) := hy1.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat
  have hsq : (fun r : ℕ ↦ Real.exp (y r) - 1 - y r) =O[atTop] (fun r ↦ y r ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hy0.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with r hr
    rw [Real.dist_eq, sub_zero] at hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sq_nonneg (y r))]
    exact Real.abs_exp_sub_one_sub_id_le hr
  have hsq2 : (fun r ↦ y r ^ 2) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) := by
    simpa [div_pow] using hy1.pow 2
  exact ((hsq.trans hsq2).add hy).congr_left (fun r ↦ by ring)

/-- The modified-ratio expansion of C80 in the case `C > 0`. -/
theorem chRM_aux_modified_ratio_pos (c : ℕ → ℝ) (C vc γ : ℝ) (hC : 0 < C) (hvc : 0 < vc)
    (hγ : γ ≠ 1) (hc : ∀ r : ℕ, 1 ≤ r → c r = C * vc ^ (-(r : ℝ)) * (r : ℝ) ^ (γ - 1)) :
    (fun r : ℕ ↦ ratioRootOf c r / vc - (1 - (γ - 1) / r)) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) ∧
      (fun r : ℕ ↦ ratioExpOf c r - (1 + (γ - 1) / r)) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) ∧
      (fun r : ℕ ↦ modRatioOf c r - vc) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) ∧
      ∀ r : ℕ, modRatio r = modRatioOf (fun j ↦ (chiCoeff j : ℝ)) r := by
  have hroot : (fun r : ℕ ↦ ratioRootOf c r / vc - (1 - (γ - 1) / r)) =O[atTop]
      (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) := by
    have hm : (fun r : ℕ ↦ (γ - 1) / 4 * chRM_aux_m r - (-(γ - 1)) / r) =O[atTop]
        (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) := by
      refine ((((chRM_aux_log_expand 2).add (chRM_aux_log_expand 3)).sub
        (chRM_aux_log_expand 1)).const_mul_left ((γ - 1) / 4)).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 4] with r hr
      have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
      rw [chRM_aux_m_eq r hr']
      field_simp
      ring
    refine (chRM_aux_exp_expand _ _ hm).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 4] with r hr
    rw [chRM_aux_ratioRootOf c C vc γ hC hvc hc r hr, mul_div_cancel_left₀ _ hvc.ne']
    ring
  have hexp : (fun r : ℕ ↦ ratioExpOf c r - (1 + (γ - 1) / r)) =O[atTop]
      (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) := by
    have hphi : (fun r : ℕ ↦ (γ - 1) * chRM_aux_phi r - (γ - 1) / r) =O[atTop]
        (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) := by
      refine IsBigO.of_bound (|γ - 1| * 13) ?_
      filter_upwards [eventually_ge_atTop 10] with r hr
      have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show (γ - 1) * chRM_aux_phi r - (γ - 1) / r = (γ - 1) * (chRM_aux_phi r - 1 / r) by ring,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (r : ℝ) ^ 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc _ ≤ 13 / (r : ℝ) ^ 2 := chRM_aux_phi_bound r hr'
        _ = _ := by ring
    refine (chRM_aux_exp_expand _ _ hphi).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 10] with r hr
    rw [chRM_aux_ratioExpOf c C vc γ hC hvc hγ hc r (by omega)]
  refine ⟨hroot, hexp, ?_, fun r ↦ rfl⟩
  have h2 : Tendsto (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℕ ↦ (1 : ℝ) / r) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa [div_pow] using h.pow 2
  have h1 : Tendsto (fun r : ℕ ↦ (γ - 1) / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hE : (fun r : ℕ ↦ ratioExpOf c r) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    have := (hexp.trans_tendsto h2).add ((tendsto_const_nhds (x := (1 : ℝ))).add h1)
    exact (this.congr (fun r ↦ by ring)).isBigO_one ℝ
  have hp : (fun r : ℕ ↦ 1 - (γ - 1) / r) =O[atTop] (fun _ ↦ (1 : ℝ)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).isBigO_one ℝ
  have h3 : (fun r : ℕ ↦ (γ - 1) ^ 2 / (r : ℝ) ^ 2) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) := by
    exact ((isBigO_refl (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) atTop).const_mul_left
      ((γ - 1) ^ 2)).congr_left (fun r ↦ mul_one_div _ _)
  have hA := (hroot.mul hE).congr_right (fun r ↦ mul_one _)
  have hB := (hp.mul hexp).congr_right (fun r ↦ one_mul _)
  have := ((hA.add hB).sub h3).const_mul_left vc
  refine this.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  unfold modRatioOf
  field_simp
  ring

/-- `ℓ_r` is unchanged under `c ↦ -c`. -/
theorem chRM_aux_ellOf_neg (c : ℕ → ℝ) (r : ℕ) : ellOf (fun j ↦ -c j) r = ellOf c r := by
  unfold ellOf
  rw [neg_sq, neg_mul_neg]

/-- `s_r` is unchanged under `c ↦ -c`. -/
theorem chRM_aux_sOf_neg (c : ℕ → ℝ) (r : ℕ) : sOf (fun j ↦ -c j) r = sOf c r := by
  unfold sOf
  rw [chRM_aux_ellOf_neg, chRM_aux_ellOf_neg]

/-- The first factor of the modified ratio is unchanged under `c ↦ -c`. -/
theorem chRM_aux_ratioRootOf_neg (c : ℕ → ℝ) (r : ℕ) :
    ratioRootOf (fun j ↦ -c j) r = ratioRootOf c r := by
  unfold ratioRootOf
  rw [neg_mul_neg, neg_mul_neg]

/-- The second factor of the modified ratio is unchanged under `c ↦ -c`. -/
theorem chRM_aux_ratioExpOf_neg (c : ℕ → ℝ) (r : ℕ) :
    ratioExpOf (fun j ↦ -c j) r = ratioExpOf c r := by
  unfold ratioExpOf
  rw [chRM_aux_sOf_neg, chRM_aux_sOf_neg]

/-- The modified ratio is unchanged under `c ↦ -c`. -/
theorem chRM_aux_modRatioOf_neg (c : ℕ → ℝ) (r : ℕ) :
    modRatioOf (fun j ↦ -c j) r = modRatioOf c r := by
  unfold modRatioOf
  rw [chRM_aux_ratioRootOf_neg, chRM_aux_ratioExpOf_neg]

/-- **C80 (section 8.3 and appendix D.1, the modified ratio).** For coefficients that are a pure
power `c_r = C v_c^{-r} r^{γ-1}` (`r ≥ 1`) with `C ≠ 0`, `v_c > 0` and susceptibility exponent
`γ ≠ 1`, the two factors of (eq:modified-ratio) carry the opposite relative corrections
`∓(γ - 1)/r`, and their product, the modified ratio approximant, approaches `v_c` with no `1/r`
correction: all three up to `O(r^{-2})`. The approximant of section 18 is the one of the
sequence `c_r = [v^r] χ₂`. -/
theorem modified_ratio_cancels (c : ℕ → ℝ) (C vc γ : ℝ) (hC : C ≠ 0) (hvc : 0 < vc)
    (hγ : γ ≠ 1) (hc : ∀ r : ℕ, 1 ≤ r → c r = C * vc ^ (-(r : ℝ)) * (r : ℝ) ^ (γ - 1)) :
    (fun r : ℕ ↦ ratioRootOf c r / vc - (1 - (γ - 1) / r)) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) ∧
      (fun r : ℕ ↦ ratioExpOf c r - (1 + (γ - 1) / r)) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) ∧
      (fun r : ℕ ↦ modRatioOf c r - vc) =O[atTop] (fun r : ℕ ↦ (1 : ℝ) / r ^ 2) ∧
      ∀ r : ℕ, modRatio r = modRatioOf (fun j ↦ (chiCoeff j : ℝ)) r := by
  rcases lt_or_gt_of_ne hC with hneg | hpos
  · have hc' : ∀ r : ℕ, 1 ≤ r →
        (fun j ↦ -c j) r = -C * vc ^ (-(r : ℝ)) * (r : ℝ) ^ (γ - 1) := by
      intro r hr
      simp only [hc r hr]
      ring
    have h := chRM_aux_modified_ratio_pos (fun j ↦ -c j) (-C) vc γ (neg_pos.mpr hneg) hvc hγ hc'
    simpa only [chRM_aux_ratioRootOf_neg, chRM_aux_ratioExpOf_neg, chRM_aux_modRatioOf_neg]
      using h
  · exact chRM_aux_modified_ratio_pos c C vc γ hpos hvc hγ hc

end IsingGalois
