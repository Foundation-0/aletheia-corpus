import Ising.PaperII.Pressure.Truncation.Measure
import Ising.PaperII.MagneticField.Overview.Intro

/-!
# Stage P2F: spontaneous magnetization and the zero-field remainder

Paper II, section 7.3 (`07-yang-lee.tex`, lines 204-260, cor:zero-field-remainder) and section 8
(`08-conclusions.tex`, lines 53-63).

`y = e^{-4K}`, `K ≥ 0`; `m_n(y) = exAE_M n K`; `m_sp(y) = spontaneousMagnetization K`;
`ψ^{[N]}(y, 0) - ψ_{3D}(y, 0) = exAP_psiSeries N K 0 - isoPressure K`. The ordered phase is
`K > criticalCoupling`.

* `p2F_remainder`: the remainder is `½ Σ_{n > N} m_n(y)/n`;
* `p2F_sqrt_tail_tendsto`: `√N Σ_{n > N} n^{-3/2} → 2`;
* `p2F_weighted_tail_tendsto`: if `√n a_n → c` then `√N Σ_{n > N} a_n/n → 2c`;
* `p2F_zero_field_remainder`: cor:zero-field-remainder as a whole;
* `p2F_error_equivalent`, `p2F_error_ordered`, `p2F_error_sharp`: in the ordered phase the error
  is asymptotic to `m_sp/√(πN)` and the order `N^{-1/2}` is sharp;
* `p2F_error_isLittleO`, `p2F_error_critical`, `p2F_error_disordered`: where `m_sp = 0` the error
  is `o(N^{-1/2})`; this includes the critical coupling.
-/

open Polynomial MeasureTheory Filter Topology Asymptotics

set_option autoImplicit false

namespace Ising3D

/-- **"The remainder is `½ Σ_{n > N} m_n(y)/n`"** (`07`, line 258): for `K ≥ 0` and `N ≥ 1`, with
a convergent series. -/
theorem p2F_remainder (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    (Summable fun n : ℕ ↦ exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ)) ∧
      exAP_psiSeries N K 0 - isoPressure K =
        1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) := by
  obtain ⟨h1, -, h2, -⟩ := p2F_field_error_chain K hK 0 N hN
  simp only [Real.cosh_zero, one_pow, div_one, mul_one] at h2
  exact ⟨h1, h2⟩

/-- Telescoping bound from below: `2/√x - 2/√(x+1) ≤ x^{-3/2}` for real `x > 0`. -/
theorem p2F_term_lower (x : ℝ) (hx : 0 < x) :
    2 / Real.sqrt x - 2 / Real.sqrt (x + 1) ≤ x ^ (-(3 / 2 : ℝ)) := by
  have hx1 : 0 < x + 1 := by positivity
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have ht : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.2 hx1
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have ht2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt hx1.le
  rw [exAB_gam_rpow_neg _ hx]
  generalize Real.sqrt x = s at *
  generalize Real.sqrt (x + 1) = t at *
  subst hs2
  rw [← sub_nonneg]
  have e : 1 / (s ^ 2 * s) - (2 / s - 2 / t) = (t - s) ^ 2 * (t + 2 * s) / (s ^ 3 * t) := by
    field_simp
    linear_combination (-t) * ht2
  rw [e]
  positivity

/-- The lower bound `2/√(N+1) ≤ Σ_{n > N} n^{-3/2}` (comparison with `∫_{N+1}^∞`). -/
theorem p2F_tail_lower (N : ℕ) :
    2 / Real.sqrt ((N : ℝ) + 1) ≤ ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hpart : ∀ m : ℕ, 2 / Real.sqrt ((N : ℝ) + 1) - 2 / Real.sqrt ((m : ℝ) + N + 1) ≤
      ∑ n ∈ Finset.range m, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h := p2F_term_lower ((m + N + 1 : ℕ) : ℝ) (by positivity)
      push_cast at h ih ⊢
      have e : (m : ℝ) + 1 + N + 1 = (m : ℝ) + N + 1 + 1 := by ring
      rw [e]
      linarith
  have hlim : Tendsto (fun m : ℕ ↦ 2 / Real.sqrt ((N : ℝ) + 1) -
      2 / Real.sqrt ((m : ℝ) + N + 1)) atTop (𝓝 (2 / Real.sqrt ((N : ℝ) + 1) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + N + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact (Real.tendsto_sqrt_atTop.comp h1).const_div_atTop 2
  rw [sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hlim (exAB_summable_tail N).hasSum.tendsto_sum_nat hpart

/-- **`√N Σ_{n > N} n^{-3/2} → 2`** (`07`, line 259). -/
theorem p2F_sqrt_tail_tendsto :
    Tendsto (fun N : ℕ ↦ Real.sqrt N * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) atTop
      (𝓝 2) := by
  have hlow : ∀ N : ℕ, 2 * (Real.sqrt N / Real.sqrt ((N : ℝ) + 1)) ≤
      Real.sqrt N * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun N ↦ by
    have h1 := mul_le_mul_of_nonneg_left (p2F_tail_lower N) (Real.sqrt_nonneg (N : ℝ))
    refine le_trans (le_of_eq ?_) h1
    ring
  have hup : ∀ᶠ N : ℕ in atTop,
      Real.sqrt N * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
    refine (mul_le_mul_of_nonneg_left (exAB_tail_le N hN) hs.le).trans (le_of_eq ?_)
    field_simp
  have hlim : Tendsto (fun N : ℕ ↦ 2 * (Real.sqrt N / Real.sqrt ((N : ℝ) + 1))) atTop
      (𝓝 2) := by
    have h1 : Tendsto (fun N : ℕ ↦ 2 * Real.sqrt ((N : ℝ) / ((N : ℝ) + 1))) atTop
        (𝓝 (2 * Real.sqrt 1)) :=
      ((Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (1 : ℝ))).const_mul 2
    rw [Real.sqrt_one, mul_one] at h1
    refine h1.congr fun N ↦ ?_
    rw [Real.sqrt_div (Nat.cast_nonneg N)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (Eventually.of_forall hlow) hup

/-- **From the terms to the remainder** (`07`, lines 258-259): if `√n a_n → c` then
`√N Σ_{n > N} a_n/n → 2c`. -/
theorem p2F_weighted_tail_tendsto (a : ℕ → ℝ) (c : ℝ)
    (ha : Tendsto (fun n : ℕ ↦ Real.sqrt n * a n) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ Real.sqrt N * ∑' n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ)) atTop
      (𝓝 (2 * c)) := by
  have hdiff : Tendsto (fun N : ℕ ↦ Real.sqrt N *
      (∑' n : ℕ, a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) -
        c * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 ha (ε / 3) (by positivity)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_of_max_le_right hN
    have hN2 : N₀ ≤ N := le_of_max_le_left hN
    have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN1)
    have hsum := exAB_summable_tail N
    have hb : ∀ n : ℕ, ‖a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) -
        c * ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))‖ ≤
        ε / 3 * ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun n ↦ by
      have h1 := hN₀ (n + N + 1) (by omega)
      rw [Real.dist_eq] at h1
      have hpos : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
      generalize ((n + N + 1 : ℕ) : ℝ) = x at h1 hpos ⊢
      generalize a (n + N + 1) = b at h1 ⊢
      have hx : 0 < Real.sqrt x := Real.sqrt_pos.2 hpos
      have h2 : b / x - c * x ^ (-(3 / 2 : ℝ)) =
          (Real.sqrt x * b - c) * x ^ (-(3 / 2 : ℝ)) := by
        rw [exAB_gam_rpow_neg _ hpos]
        field_simp
      rw [h2, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      exact mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg hpos.le _)
    have hs1 : Summable fun n : ℕ ↦ a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) -
        c * ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Summable.of_norm_bounded (hsum.mul_left (ε / 3)) hb
    have hs2 : Summable fun n : ℕ ↦ a (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) :=
      (hs1.add (hsum.mul_left c)).congr fun n ↦ sub_add_cancel _ _
    have h3 := tsum_of_norm_bounded (hsum.mul_left (ε / 3)).hasSum hb
    rw [hs2.tsum_sub (hsum.mul_left c), tsum_mul_left, tsum_mul_left] at h3
    rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hs.le]
    have h4 := mul_le_mul_of_nonneg_left (exAB_tail_le N hN1) (by positivity : 0 ≤ ε / 3)
    have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) hs.le
    have h6 : Real.sqrt (N : ℝ) * (ε / 3 * (2 / Real.sqrt N)) = 2 * ε / 3 := by
      field_simp
    rw [h6] at h5
    linarith
  have h := hdiff.add (p2F_sqrt_tail_tendsto.const_mul c)
  rw [zero_add, mul_comm c 2] at h
  refine h.congr fun N ↦ ?_
  ring

/-- **cor:zero-field-remainder, (eq:moment-amplitude), as a whole.** For each fixed `0 < y ≤ 1`
(`K ≥ 0`): `lim_n √n m_n(y) = lim_N √N [ψ^{[N]}(y, 0) - ψ_{3D}(y, 0)] = m_sp(y)/√π`. -/
theorem p2F_zero_field_remainder (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * exAE_M n K) atTop
      (𝓝 (spontaneousMagnetization K / Real.sqrt Real.pi)) ∧
    Tendsto (fun N : ℕ ↦ Real.sqrt N * (exAP_psiSeries N K 0 - isoPressure K)) atTop
      (𝓝 (spontaneousMagnetization K / Real.sqrt Real.pi)) := by
  have h1 := p2F_sqrt_moment_tendsto K hK
  refine ⟨h1, ?_⟩
  have h2 := (p2F_weighted_tail_tendsto (fun n ↦ exAE_M n K) _ h1).const_mul (1 / 2)
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [(p2F_remainder K hK N hN).2]
  ring

/-- **cor:zero-field-remainder in the variable `y`**, for `0 < y ≤ 1`, with
`K = p2F_K y = -(1/4) log y`, `m_n(y) = 2 ((1 - y)/4)^n B_n(y)` (`n ≥ 1`). -/
theorem p2F_zero_field_remainder_y (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (2 * ((1 - y) / 4) ^ n * aeval y (exAE_B n))) atTop
      (𝓝 (spontaneousMagnetization (p2F_K y) / Real.sqrt Real.pi)) ∧
    Tendsto (fun N : ℕ ↦ Real.sqrt N * (p2F_psiN N y 0 - p2F_psi3D y 0)) atTop
      (𝓝 (spontaneousMagnetization (p2F_K y) / Real.sqrt Real.pi)) := by
  refine p2F_forall_y (fun y ↦
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (2 * ((1 - y) / 4) ^ n * aeval y (exAE_B n))) atTop
      (𝓝 (spontaneousMagnetization (p2F_K y) / Real.sqrt Real.pi)) ∧
    Tendsto (fun N : ℕ ↦ Real.sqrt N * (p2F_psiN N y 0 - p2F_psi3D y 0)) atTop
      (𝓝 (spontaneousMagnetization (p2F_K y) / Real.sqrt Real.pi))) (fun K hK ↦ ?_) y hy
  obtain ⟨h1, h2⟩ := p2F_zero_field_remainder K hK
  simp only [p2F_K_y, p2F_psiN_eq, p2F_psi3D_eq]
  refine ⟨h1.congr' ?_, h2⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [exAG_M_eq K n hn, exAE_d]

/-- `f_N = o(N^{-1/2})` if and only if `√N f_N → 0`. -/
theorem p2F_isLittleO_iff (f : ℕ → ℝ) :
    f =o[atTop] (fun N : ℕ ↦ 1 / Real.sqrt N) ↔
      Tendsto (fun N : ℕ ↦ Real.sqrt N * f N) atTop (𝓝 0) := by
  rw [isLittleO_iff_tendsto']
  · refine tendsto_congr fun N ↦ ?_
    rw [div_div_eq_mul_div, div_one, mul_comm]
  · filter_upwards [eventually_ge_atTop 1] with N hN h
    have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
    exact absurd h (one_div_pos.2 hs).ne'

/-- **"This error is asymptotic to `m_sp(y)/√(πN)`"** (`08`, lines 57-58), for every `K ≥ 0` with
`m_sp(y) > 0`. -/
theorem p2F_error_equivalent (K : ℝ) (hK : 0 ≤ K) (hm : 0 < spontaneousMagnetization K) :
    IsEquivalent atTop (fun N : ℕ ↦ exAP_psiSeries N K 0 - isoPressure K)
      (fun N : ℕ ↦ spontaneousMagnetization K / Real.sqrt (Real.pi * N)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [isEquivalent_iff_tendsto_one]
  · have h1 := (p2F_zero_field_remainder K hK).2.mul_const
      (Real.sqrt Real.pi / spontaneousMagnetization K)
    have h2 : spontaneousMagnetization K / Real.sqrt Real.pi *
        (Real.sqrt Real.pi / spontaneousMagnetization K) = 1 := by
      field_simp
    rw [h2] at h1
    refine h1.congr fun N ↦ ?_
    rw [Pi.div_apply, Real.sqrt_mul Real.pi_pos.le]
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    positivity

/-- **The zero-field error in the ordered phase** (`08`, lines 55-58): for
`K > K_c = criticalCoupling`, `m_sp(y) > 0` and `ψ^{[N]}(y, 0) - ψ_{3D}(y, 0) ~ m_sp(y)/√(πN)`
as `N → ∞`. -/
theorem p2F_error_ordered (K : ℝ) (hK : criticalCoupling < K) :
    0 < spontaneousMagnetization K ∧
    IsEquivalent atTop (fun N : ℕ ↦ exAP_psiSeries N K 0 - isoPressure K)
      (fun N : ℕ ↦ spontaneousMagnetization K / Real.sqrt (Real.pi * N)) := by
  have h1 := spontaneousMagnetization_pos_of_criticalCoupling_lt hK
  exact ⟨h1, p2F_error_equivalent K (criticalCoupling_pos.le.trans hK.le) h1⟩

/-- **"The order `N^{-1/2}` in (eq:error) is sharp"** (`08`, lines 58-59): for
`K > K_c` the error `ψ^{[N]}(y, 0) - ψ_{3D}(y, 0)` is of exact order `N^{-1/2}`; it is not
`o(N^{-1/2})`, so (eq:error) does not hold with any bound `ε_N/√N`, `ε_N → 0`, uniformly in the
temperature. -/
theorem p2F_error_sharp (K : ℝ) (hK : criticalCoupling < K) :
    (fun N : ℕ ↦ exAP_psiSeries N K 0 - isoPressure K) =Θ[atTop]
      (fun N : ℕ ↦ 1 / Real.sqrt N) ∧
    ¬ (fun N : ℕ ↦ exAP_psiSeries N K 0 - isoPressure K) =o[atTop]
      (fun N : ℕ ↦ 1 / Real.sqrt N) ∧
    ¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ N : ℕ, 1 ≤ N → ∀ K' : ℝ, 0 ≤ K' →
      exAP_psiSeries N K' 0 - isoPressure K' ≤ ε N / Real.sqrt N := by
  have hK0 : 0 ≤ K := criticalCoupling_pos.le.trans hK.le
  have hm := spontaneousMagnetization_pos_of_criticalCoupling_lt hK
  have hc : 0 < spontaneousMagnetization K / Real.sqrt Real.pi :=
    div_pos hm (Real.sqrt_pos.2 Real.pi_pos)
  have hlim := (p2F_zero_field_remainder K hK0).2
  refine ⟨?_, fun ho ↦ ?_, ?_⟩
  · refine (p2F_error_equivalent K hK0 hm).isTheta.trans ?_
    have h1 : (fun N : ℕ ↦ spontaneousMagnetization K / Real.sqrt (Real.pi * N)) =
        fun N : ℕ ↦ spontaneousMagnetization K / Real.sqrt Real.pi * (1 / Real.sqrt N) := by
      funext N
      rw [Real.sqrt_mul Real.pi_pos.le, div_mul_div_comm, mul_one]
    rw [h1]
    exact (isTheta_const_mul_left hc.ne').2 (isTheta_refl _ _)
  · have h1 := (p2F_isLittleO_iff _).1 ho
    exact hc.ne' (tendsto_nhds_unique hlim h1)
  · rintro ⟨ε, hε, hb⟩
    refine not_le.2 hc (le_of_tendsto_of_tendsto hlim hε ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
    have h1 := hb N hN K hK0
    rw [le_div_iff₀ hs] at h1
    rwa [mul_comm]

/-- **"Where the spontaneous magnetization vanishes the error is `o(N^{-1/2})`"** (`08`, lines
59-60): `K ≥ 0` with `m_sp(y) = 0`. -/
theorem p2F_error_isLittleO (K : ℝ) (hK : 0 ≤ K) (hm : spontaneousMagnetization K = 0) :
    (fun N : ℕ ↦ exAP_psiSeries N K 0 - isoPressure K) =o[atTop]
      (fun N : ℕ ↦ 1 / Real.sqrt N) := by
  rw [p2F_isLittleO_iff]
  have h := (p2F_zero_field_remainder K hK).2
  rwa [hm, zero_div] at h

/-- **"This includes the critical temperature"** (`08`, lines 60-63): at
`K = K_c = criticalCoupling` the spontaneous magnetization vanishes and the zero-field error
after `N` terms is `o(N^{-1/2})`. -/
theorem p2F_error_critical :
    spontaneousMagnetization criticalCoupling = 0 ∧
    (fun N : ℕ ↦ exAP_psiSeries N criticalCoupling 0 - isoPressure criticalCoupling) =o[atTop]
      (fun N : ℕ ↦ 1 / Real.sqrt N) := by
  exact ⟨spontaneousMagnetization_criticalCoupling, p2F_error_isLittleO criticalCoupling
    criticalCoupling_pos.le spontaneousMagnetization_criticalCoupling⟩

/-- **The zero-field error outside the ordered phase**: for every `0 ≤ K ≤ K_c` (the critical
coupling included) the spontaneous magnetization vanishes and the error after `N` terms is
`o(N^{-1/2})`. -/
theorem p2F_error_disordered (K : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ criticalCoupling) :
    spontaneousMagnetization K = 0 ∧
    (fun N : ℕ ↦ exAP_psiSeries N K 0 - isoPressure K) =o[atTop]
      (fun N : ℕ ↦ 1 / Real.sqrt N) := by
  have hm : spontaneousMagnetization K = 0 := by
    rcases hK.eq_or_lt with rfl | hK1
    · exact spontaneousMagnetization_criticalCoupling
    rcases hK0.eq_or_lt with rfl | hK2
    · have h1 := (p2F_zero_field_remainder 0 le_rfl).1
      have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt n * exAE_M n 0) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [(exAP_main_J54).2.1.1 n hn, mul_zero]
      have h3 := tendsto_nhds_unique h1 h2
      rwa [div_eq_zero_iff, or_iff_left (Real.sqrt_pos.2 Real.pi_pos).ne'] at h3
    · exact spontaneousMagnetization_eq_zero_of_lt hK2 hK1
  exact ⟨hm, p2F_error_isLittleO K hK0 hm⟩

end Ising3D
