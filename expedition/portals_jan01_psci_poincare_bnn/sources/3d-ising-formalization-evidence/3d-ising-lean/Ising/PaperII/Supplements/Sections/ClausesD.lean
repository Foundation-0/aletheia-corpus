import Ising.PaperII.Supplements.Sections.ClausesA
import Ising.PaperII.Supplements.Sections.ClausesB
import Ising.PaperII.Pressure.Truncation.Pressure

set_option autoImplicit false

/-!
# Paper II: parts of clauses found by the audit of the late stages

Statements and proofs by the independent auditor of 2026-12-16, who compared every clause of the
paper with the library. Each docstring names the passage.
-/

open Filter Topology Polynomial Asymptotics

namespace Ising3D

/-- (Section 7, l.17-22) "Since `Q_V(0, y) = 1`, the Lee–Yang zeros in the complex fugacity plane
are precisely the zeros of the degree-`V` polynomial `Q_V(t, y)` in `t = e^{-2h}`": equality of
the two sets. In particular `0` is not a zero, so that every zero of `Q_V` is of the form
`e^{-2h}`. -/
theorem p2Y_zeros_fugacity (L : ℕ) [NeZero L] (K : ℝ) :
    let Z : ℂ → ℂ := fun h ↦ ∑ S : Finset (InfraSite L),
      Complex.exp ((K : ℂ) * ∑ b : InfraSite L × Fin 3,
        ((spin S b.1 * spin S (b.1 + infraUnit L b.2) : ℝ) : ℂ) + h * ∑ x, ((spin S x : ℝ) : ℂ))
    (exAH_QR L K).eval 0 = 1 ∧
      {t : ℂ | ∃ h : ℂ, Z h = 0 ∧ t = Complex.exp (-2 * h)} = {t : ℂ | t ∈ exAH_zeros L K} := by
  intro Z
  have h0 : (exAH_QR L K).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, exAH_QR, coeff_map, exAH_Q_coeff_zero, map_one]
  refine ⟨h0, Set.ext fun t ↦ ⟨?_, fun ht ↦ ?_⟩⟩
  · rintro ⟨h, hZ, rfl⟩
    exact (p2Y_complex_field L K h).2.1 hZ
  · have ht0 : t ≠ 0 := by
      rintro rfl
      have h1 := (mem_aroots'.1 (show (0 : ℂ) ∈ (exAH_QR L K).aroots ℂ from ht)).2
      have h2 : aeval (0 : ℂ) (exAH_QR L K) = ((exAH_QR L K).eval 0 : ℝ) := by
        have := aeval_algebraMap_apply ℂ (0 : ℝ) (exAH_QR L K)
        rw [map_zero, coe_aeval_eq_eval] at this
        exact this
      rw [h2, h0] at h1
      norm_num at h1
    have he : Complex.exp (-2 * (-Complex.log t / 2)) = t := by
      rw [show -2 * (-Complex.log t / 2) = Complex.log t by ring, Complex.exp_log ht0]
    refine ⟨-Complex.log t / 2, (p2Y_complex_field L K _).2.2 ?_, he.symm⟩
    rw [he]
    exact ht

/-- (Section 6, l.398-399) "The convergence of the pressure at `ξ₀` need not extend to `𝓑` there":
at every `K > K_c` the series of `𝓕` at `ξ₀` converges and the series of `𝓑` at `ξ₀` diverges,
and such `K` exist. -/
theorem p2Y_pressure_converges_calB_diverges :
    (∀ K : ℝ, criticalCoupling < K →
      (Summable fun n : ℕ ↦
        exAE_d K ^ (n + 1) / ((n : ℝ) + 1) * aeval (exAE_y K) (exAE_B (n + 1))) ∧
      ¬ Summable fun n : ℕ ↦ exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) ∧
    ∃ K : ℝ, 0 < K ∧
      (Summable fun n : ℕ ↦
        exAE_d K ^ (n + 1) / ((n : ℝ) + 1) * aeval (exAE_y K) (exAE_B (n + 1))) ∧
      ¬ Summable fun n : ℕ ↦ exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) := by
  have h : ∀ K : ℝ, criticalCoupling < K →
      (Summable fun n : ℕ ↦
        exAE_d K ^ (n + 1) / ((n : ℝ) + 1) * aeval (exAE_y K) (exAE_B (n + 1))) ∧
      ¬ Summable fun n : ℕ ↦ exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) := by
    intro K hK
    have hK0 : 0 ≤ K := (criticalCoupling_pos.trans hK).le
    exact ⟨(p2F_zero_uniform.1 K hK0).of_abs, p2Y_calB_diverges K hK0 (p2S_calB_ordered K hK).1⟩
  exact ⟨h, criticalCoupling + 1, by linarith [criticalCoupling_pos],
    h _ (by linarith [criticalCoupling_pos])⟩

/-- `x/2 ≤ 1 - e^{-x}` for `0 ≤ x ≤ 1`. -/
theorem p2Y_exp_bound_aux (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h2 := Real.add_one_le_exp x
  have h3 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h4 : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- (Section 6, l.317-320) the choice `h = A log ℒ/ℒ`, `ℒ = log(1/δ)`: for small `δ`, `0 < h < A/2`,
`θ_h = h/(A - h) ≥ h/A` and `δ^{θ_h} ≤ 1/ℒ`; and `-2 log(1 - e^{-h}) = O(log ℒ)`. -/
theorem p2Y_choice_of_h (A : ℝ) (hA : 0 < A) :
    (∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ h ℒ : ℝ, ℒ = Real.log (1 / δ) → h = A * Real.log ℒ / ℒ →
      0 < h ∧ h < A / 2 ∧ h / A ≤ h / (A - h) ∧ δ ^ (h / (A - h)) ≤ 1 / ℒ) ∧
    (fun ℒ : ℝ ↦ -2 * Real.log (1 - Real.exp (-(A * Real.log ℒ / ℒ)))) =O[atTop]
      fun ℒ : ℝ ↦ Real.log ℒ := by
  have hlim : Tendsto (fun ℒ : ℝ ↦ A * Real.log ℒ / ℒ) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul A
    rw [mul_zero] at h
    exact h.congr fun x ↦ by simp [mul_div_assoc]
  constructor
  · have hL : Tendsto (fun δ : ℝ ↦ Real.log (1 / δ)) (𝓝[>] 0) atTop := by
      simp only [one_div]
      exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have h1 := hL.eventually ((hlim.eventually (gt_mem_nhds (half_pos hA))).and
      (eventually_gt_atTop 1))
    filter_upwards [h1, self_mem_nhdsWithin] with δ hδ hδ0 h ℒ hℒ hh
    rw [← hℒ, ← hh] at hδ
    obtain ⟨hhA, hℒ1⟩ := hδ
    have hlog : 0 < Real.log ℒ := Real.log_pos hℒ1
    have hpos : 0 < h := by
      rw [hh]
      have : 0 < ℒ := by linarith
      positivity
    exact ⟨hpos, hhA, p2Y_theta_bounds A δ hA hδ0 h ℒ hℒ hℒ1 hh (by linarith)⟩
  · refine IsBigO.of_bound 4 ?_
    filter_upwards [hlim.eventually (gt_mem_nhds one_pos), eventually_gt_atTop (Real.exp 1),
      eventually_gt_atTop (2 / A), eventually_gt_atTop 0] with ℒ h1 h2 h3 h4
    have hlog : 1 < Real.log ℒ := (Real.lt_log_iff_exp_lt h4).2 h2
    set h := A * Real.log ℒ / ℒ with hh
    have hhl : A / ℒ ≤ h := by
      rw [hh]
      exact div_le_div_of_nonneg_right (by nlinarith) h4.le
    have hA4 : 0 < A / ℒ := div_pos hA h4
    have hpos : 0 < h := hA4.trans_le hhl
    have h5 := p2Y_exp_bound_aux h hpos.le h1.le
    have h6 : A / ℒ / 2 ≤ 1 - Real.exp (-h) := by linarith
    have h7 : 1 - Real.exp (-h) ≤ 1 := by linarith [Real.exp_pos (-h)]
    have h8 : Real.log (1 - Real.exp (-h)) ≤ 0 := Real.log_nonpos (by linarith) h7
    have h9 := Real.log_le_log (by positivity) h6
    have h10 : Real.log (A / ℒ / 2) = -(Real.log (2 / A) + Real.log ℒ) := by
      rw [← Real.log_mul (by positivity) h4.ne', ← Real.log_inv]
      congr 1
      field_simp
    have h11 : Real.log (2 / A) ≤ Real.log ℒ := Real.log_le_log (by positivity) h3.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
    linarith

/-- (Section 7, l.243-244) for `m_sp(y) = 0`: `e Σ_j m_j(y) e^{-j/n} = o(√n)`, the last step in the
bound of `S_n`. -/
theorem p2Y_tauberian_little_o (K : ℝ) (hK : 0 ≤ K) (hm : spontaneousMagnetization K = 0) :
    (fun n : ℕ ↦ Real.exp 1 * ∑' j : ℕ, exAE_M (j + 1) K * Real.exp (-((j + 1 : ℕ) : ℝ) / n))
      =o[atTop] fun n : ℕ ↦ Real.sqrt n := by
  have hw : Tendsto (fun n : ℕ ↦ Real.exp (-(1 / (n : ℝ)))) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (Real.continuous_exp.tendsto 0).comp
        (by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg :
          Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ))) atTop (𝓝 0))
      rw [Real.exp_zero] at h
      exact h
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := Nat.cast_pos.2 hn
      exact (Real.exp_lt_one_iff.2 (by simpa using this) : Real.exp (-(1 / (n : ℝ))) < 1)
  have h1 := (p2S_partial_sums K hK).1.comp hw
  rw [hm] at h1
  refine IsLittleO.const_mul_left ?_ _
  have hT : ∀ n : ℕ, ∑' j : ℕ, exAE_M (j + 1) K * Real.exp (-(1 / (n : ℝ))) ^ (j + 1) =
      ∑' j : ℕ, exAE_M (j + 1) K * Real.exp (-((j + 1 : ℕ) : ℝ) / n) := fun n ↦
    tsum_congr fun j ↦ by
      rw [← Real.exp_natCast_mul]
      congr 2
      ring
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with n hn h
    exact absurd h (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne')]
  have h2 := h1.const_mul (Real.sqrt 2)
  rw [mul_zero] at h2
  have hT0 : ∀ n : ℕ, 0 ≤ ∑' j : ℕ, exAE_M (j + 1) K * Real.exp (-((j + 1 : ℕ) : ℝ) / n) :=
    fun n ↦ tsum_nonneg fun j ↦ mul_nonneg (exAP_M_nonneg K hK _) (Real.exp_pos _).le
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hT0 n) (Real.sqrt_nonneg _)) ?_ h2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 := p2Y_exp_bound_aux (1 / (n : ℝ)) (by positivity) (by rw [div_le_one hn0]; exact hn1)
  have h4 : 1 / Real.sqrt n ≤ Real.sqrt 2 * Real.sqrt (1 - Real.exp (-(1 / (n : ℝ)))) := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [Real.sqrt_one]
    linarith
  simp only [Function.comp]
  rw [hT n, ← mul_assoc, div_eq_mul_one_div, mul_comm _ (1 / Real.sqrt _)]
  exact mul_le_mul_of_nonneg_right h4 (hT0 n)

/-- (Section 2, l.77-78) "For fixed `J > 0` and `0 < T < ∞`, we have `0 < y < 1` and `0 < x < ∞`. As
`T ↓ 0`, `y` tends to zero", in the temperature `T` itself, `K = J/(k_B T)`. -/
theorem p2Y_temperature_ranges (J kB : ℝ) (hJ : 0 < J) (hk : 0 < kB) :
    (∀ T : ℝ, 0 < T → 0 < exAE_y (J / (kB * T)) ∧ exAE_y (J / (kB * T)) < 1 ∧
      0 < -Real.log (exAE_y (J / (kB * T)))) ∧
    Tendsto (fun T : ℝ ↦ exAE_y (J / (kB * T))) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun T hT ↦ ?_, p2Y_variable_ranges.2.1.comp ?_⟩
  · have hK : 0 < J / (kB * T) := by positivity
    obtain ⟨h1, h2, h3⟩ := p2Y_variable_ranges.1 _ hK
    exact ⟨h1, h2, by rw [h3]; positivity⟩
  · have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (div_pos hJ hk)
    refine h.congr fun T ↦ ?_
    rw [← div_eq_mul_inv, div_div]

/-- (Section 3, l.647-649) "`Q_{V,o}` and `Q_V - 1` are both divisible by `t`", which cuts the
geometric expansion at `j ≤ m - 1`. -/
theorem p2Y_divisible_by_t (L : ℕ) [NeZero L] (o : InfraSite L) :
    (X : (ℤ[X])[X]) ∣ p2G_QVo L o ∧ (X : (ℤ[X])[X]) ∣ exAH_Q L - 1 := by
  rw [X_dvd_iff, X_dvd_iff, coeff_sub, exAH_Q_coeff_zero, Polynomial.coeff_one, ite_eq_left rfl,
    sub_self]
  refine ⟨?_, rfl⟩
  rw [p2G_QVo, finsetSum_coeff]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  exact Polynomial.coeff_monomial_of_ne _
    (Finset.card_ne_zero_of_mem (Finset.mem_filter.1 hS).2).symm

end Ising3D
