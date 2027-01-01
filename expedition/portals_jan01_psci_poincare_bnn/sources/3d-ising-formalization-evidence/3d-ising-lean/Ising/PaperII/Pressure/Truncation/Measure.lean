import Ising.PaperII.Pressure.Truncation.Pressure

/-!
# Stage P2F: the limiting Lee–Yang measure near `λ = 1`

Paper II, section 7.2 and the opening of section 7.3 (`07-yang-lee.tex`, lines 165-211).

`ν_{V,y} = exAH_nuL L K` is the folded empirical measure of the Lee–Yang zeros of the periodic
cube, `ν_y = exAG_nu K` its limit, `y = e^{-4K}` with `K ≥ 0`, `m(y, h) = exAG_mag K h`,
`m_sp(y) = spontaneousMagnetization K`.

* `p2F_log_tail`: the tail of the series of `-½ log(1 - wλ)` integrates to at most
  `½ Σ_{n > N} n^{-3/2} ≤ 1/√N`, for every probability measure on `[0,1]` with the moment bound
  of lem:uniform; `p2F_log_tail_finite` (for `ν_{V,y}`) and `p2F_log_tail_limit` (for `ν_y`);
* `p2F_denominator_le`, `p2F_nu_tail`, `p2F_nu_tail_tanh`: `ν_y([1 - u², 1]) ≤ u(2 - u²)`;
* `p2F_mag_le_of_support`, `p2F_support_reaches_one`: the remarks on the support of `ν_y`;
* `p2F_moment_part_le`, `p2F_moment_part_tendsto`: the part of `m_n` from `[0, 1 - ε]`.
-/

open Polynomial MeasureTheory Filter Topology

set_option autoImplicit false

namespace Ising3D

/-! ### The tail of the logarithmic series -/

/-- **The tail of the series of `-½ log(1 - wλ)`** (`07`, lines 168-174), generic form. Let `ν` be
a probability measure carried by `[0,1]` whose moments satisfy `m_n ≤ 1/√(n+1)`, let
`0 ≤ w ≤ 1` and `N ≥ 1`, and let `T(λ) = -½ log(1 - wλ) - Σ_{n=1}^N (wλ)^n/(2n)`. Then:
`ν({1}) = 0`; for `ν`-almost every `λ`, `T(λ) = Σ_{n > N} (wλ)^n/(2n)` (a convergent series of
nonnegative terms); `T` is integrable; and
`0 ≤ ∫ T dν = ½ Σ_{n > N} (m_n/n) w^n ≤ ½ Σ_{n > N} n^{-3/2} ≤ 1/√N`. -/
theorem p2F_log_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (hm : ∀ n : ℕ, ∫ t, t ^ n ∂ν ≤ 1 / Real.sqrt (n + 1)) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ν {1} = 0 ∧
    (∀ᵐ t ∂ν, HasSum (fun n : ℕ ↦ (w * t) ^ (n + N + 1) / (2 * ((n + N + 1 : ℕ) : ℝ)))
      (-(1 / 2) * Real.log (1 - w * t) -
        ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ)))) ∧
    Integrable (fun t : ℝ ↦ -(1 / 2) * Real.log (1 - w * t) -
      ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ν ∧
    0 ≤ ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
      ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂ν ∧
    ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
        ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂ν =
      1 / 2 * ∑' n : ℕ, (∫ t, t ^ (n + N + 1) ∂ν) / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1) ∧
    ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
        ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂ν ≤
      1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.sqrt N := by
  obtain ⟨hs1, hs2, hc1, hc2, hc3, hc4, -⟩ := p2F_tail_chain (fun n ↦ ∫ t, t ^ n ∂ν)
    (exAB_moment_nonneg ν hν) hm w hw0 hw1 N hN
  have hs : Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / ((n : ℝ) + 1) := by
    refine (summable_nat_add_iff N).1 (hs1.congr fun n ↦ ?_)
    rw [exAB_moment]
    push_cast
    rfl
  have hnull : ν {1} = 0 := exAB_null_one ν hν hs
  have hlt : ∀ᵐ t ∂ν, 0 ≤ w * t ∧ w * t < 1 := by
    have hne : ∀ᵐ t ∂ν, t ≠ 1 := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [exAB_ae_mem ν hν, hne] with t ht ht1
    refine ⟨mul_nonneg hw0 ht.1, ?_⟩
    calc w * t ≤ 1 * t := mul_le_mul_of_nonneg_right hw1 ht.1
      _ < 1 := by
        rw [one_mul]
        exact lt_of_le_of_ne ht.2 ht1
  obtain ⟨hI, hH⟩ := exAB_log_expansion_general ν hν w hw0 hw1
    (exAB_summable_moment_pow_div_of_le ν hν w hw0 hw1 hs)
  have hI' : Integrable (fun t : ℝ ↦ -(1 / 2) * Real.log (1 - w * t)) ν := by
    refine (hI.const_mul (-(1 / 2))).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [mul_comm t w]
  have hpow : ∀ n : ℕ, (fun t : ℝ ↦ (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) =
      fun t : ℝ ↦ w ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1) := fun n ↦ by
    funext t
    rw [mul_pow]
    ring
  have hIn : ∀ n : ℕ, Integrable (fun t : ℝ ↦ (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ν :=
    fun n ↦ by
      rw [hpow]
      exact (exAB_integrable_pow ν hν (n + 1)).const_mul _
  have hIs : Integrable (fun t : ℝ ↦
      ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ν :=
    integrable_finsetSum _ fun n _ ↦ hIn n
  have hval : ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
        ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂ν =
      1 / 2 * ∑' n : ℕ, (∫ t, t ^ (n + N + 1) ∂ν) / ((n + N + 1 : ℕ) : ℝ) *
        w ^ (n + N + 1) := by
    have h1 : HasSum (fun n : ℕ ↦ (∫ t, t ^ (n + N + 1) ∂ν) / ((n + N + 1 : ℕ) : ℝ) *
        w ^ (n + N + 1)) (-∫ t, Real.log (1 - t * w) ∂ν -
          ∑ n ∈ Finset.range N, exAB_moment ν (n + 1) * w ^ (n + 1) / ((n : ℝ) + 1)) := by
      refine ((hasSum_nat_add_iff' N).2 hH).congr_fun fun n ↦ ?_
      rw [exAB_moment]
      push_cast
      ring
    rw [h1.tsum_eq, integral_sub hI' hIs, integral_finsetSum _ fun n _ ↦ hIn n,
      integral_const_mul, mul_sub, Finset.mul_sum]
    simp only [mul_comm w]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      have h2 := hpow n
      simp only [mul_comm w] at h2
      rw [h2, integral_const_mul, exAB_moment]
      push_cast
      field_simp
  refine ⟨hnull, ?_, hI'.sub hIs, ?_, hval, ?_, hc4⟩
  · filter_upwards [hlt] with t ht
    have h1 := Real.hasSum_pow_div_log_of_abs_lt_one
      (show |w * t| < 1 by rw [abs_of_nonneg ht.1]; exact ht.2)
    have h2 := (hasSum_nat_add_iff' N).2 (h1.mul_left (1 / 2))
    have h3 : 1 / 2 * -Real.log (1 - w * t) -
        ∑ n ∈ Finset.range N, 1 / 2 * ((w * t) ^ (n + 1) / ((n : ℝ) + 1)) =
        -(1 / 2) * Real.log (1 - w * t) -
          ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ)) := by
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        push_cast
        field_simp
    rw [h3] at h2
    refine h2.congr_fun fun n ↦ ?_
    push_cast
    field_simp
  · rw [hval]
    exact hc1
  · rw [hval]
    have h1 : w ^ (N + 1) / 2 * ∑' n : ℕ, (∫ t, t ^ (n + N + 1) ∂ν) / ((n + N + 1 : ℕ) : ℝ) ≤
        1 / 2 * ∑' n : ℕ, (∫ t, t ^ (n + N + 1) ∂ν) / ((n + N + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_one₀ hw0 hw1) (by norm_num))
        (tsum_nonneg fun n ↦ div_nonneg (exAB_moment_nonneg ν hν _) (Nat.cast_nonneg _))
    exact (hc2.trans h1).trans hc3

/-- **The tail of the logarithmic series for the finite-volume distribution `ν_{V,y}`** (`07`,
lines 168-174): for every periodic cube, `K ≥ 0` (`0 < y ≤ 1`), `0 ≤ w ≤ 1`, `N ≥ 1`, the tail
`T(λ) = -½ log(1 - wλ) - Σ_{n=1}^N (wλ)^n/(2n)` satisfies
`0 ≤ ∫ T dν_{V,y} = ½ Σ_{n > N} (m_{V,n}(y)/n) w^n ≤ ½ Σ_{n > N} n^{-3/2} ≤ 1/√N`. -/
theorem p2F_log_tail_finite (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    Integrable (fun t : ℝ ↦ -(1 / 2) * Real.log (1 - w * t) -
      ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) (exAH_nuL L K) ∧
    0 ≤ ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
      ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂(exAH_nuL L K) ∧
    ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
        ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂(exAH_nuL L K) =
      1 / 2 * ∑' n : ℕ, p2E_mom L K (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1) ∧
    ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
        ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂(exAH_nuL L K) ≤
      1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.sqrt N := by
  have := exAH_nuL_isProbabilityMeasure L K
  have hm : ∀ n : ℕ, ∫ t, t ^ n ∂(exAH_nuL L K) ≤ 1 / Real.sqrt (n + 1) := fun n ↦ by
    rw [← p2E_mom_eq_integral]
    exact (p2F_lem_uniform L K hK n).2
  obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := p2F_log_tail (exAH_nuL L K) (exAH_nuL_support L K hK) hm w
    hw0 hw1 N hN
  simp only [← p2E_mom_eq_integral] at h3
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The tail of the logarithmic series for the limiting measure `ν_y`** (`07`, lines 165-174):
for `K ≥ 0` (`0 < y ≤ 1`), `0 ≤ w ≤ 1`, `N ≥ 1`: `ν_y({1}) = 0`, and the tail
`T(λ) = -½ log(1 - wλ) - Σ_{n=1}^N (wλ)^n/(2n)` satisfies
`0 ≤ ∫ T dν_y = ½ Σ_{n > N} (m_n(y)/n) w^n ≤ ½ Σ_{n > N} n^{-3/2} ≤ 1/√N`. -/
theorem p2F_log_tail_limit (K : ℝ) (hK : 0 ≤ K) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (N : ℕ)
    (hN : 1 ≤ N) :
    exAG_nu K {1} = 0 ∧
    Integrable (fun t : ℝ ↦ -(1 / 2) * Real.log (1 - w * t) -
      ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) (exAG_nu K) ∧
    0 ≤ ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
      ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂(exAG_nu K) ∧
    ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
        ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂(exAG_nu K) =
      1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) * w ^ (n + N + 1) ∧
    ∫ t, (-(1 / 2) * Real.log (1 - w * t) -
        ∑ n ∈ Finset.range N, (w * t) ^ (n + 1) / (2 * ((n + 1 : ℕ) : ℝ))) ∂(exAG_nu K) ≤
      1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.sqrt N := by
  have hm : ∀ n : ℕ, ∫ t, t ^ n ∂(exAG_nu K) ≤ 1 / Real.sqrt (n + 1) := fun n ↦ by
    rw [exAG_nu_moment K hK]
    exact (p2F_lem_uniform_limit K hK n).2
  obtain ⟨h0, -, h1, h2, h3, h4, h5⟩ := p2F_log_tail (exAG_nu K) (exAG_nu_support K) hm w
    hw0 hw1 N hN
  simp only [exAG_nu_moment K hK] at h3
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-! ### The mass near `λ = 1` -/

/-- **The denominator near `λ = 1`** (`07`, line 197): for `|u| ≤ 1` and `λ ≥ 1 - u²`,
`1 - (1 - u²) λ ≤ 2u² - u⁴`. -/
theorem p2F_denominator_le (u l : ℝ) (hu : |u| ≤ 1) (hl : 1 - u ^ 2 ≤ l) :
    1 - (1 - u ^ 2) * l ≤ 2 * u ^ 2 - u ^ 4 := by
  have h1 : 0 ≤ 1 - u ^ 2 := by
    have := (sq_le_one_iff_abs_le_one u).2 hu
    linarith
  have h2 := mul_le_mul_of_nonneg_left hl h1
  nlinarith

/-- **`ν_y([1 - u², 1]) ≤ u(2 - u²)` with `u = tanh h`, `h > 0`** (`07`, lines 197-199), for
`K ≥ 0`, in the paper's variables. -/
theorem p2F_nu_tail_tanh (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    (exAG_nu K).real (Set.Icc (1 - Real.tanh h ^ 2) 1) ≤
      Real.tanh h * (2 - Real.tanh h ^ 2) := by
  obtain ⟨hint, hmag⟩ := exAG_mag_formula K hK h hh
  have hle := (exAG_mag_bounds K hK h hh).2
  rw [hmag] at hle
  have hu0 : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hh) (Real.cosh_pos h)
  have hu1 : Real.tanh h < 1 := Real.tanh_lt_one h
  generalize Real.tanh h = u at hint hle hu0 hu1 ⊢
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hd : 0 < 2 * u ^ 2 - u ^ 4 := by nlinarith [pow_pos hu0 2]
  have hlow : (exAG_nu K).real (Set.Icc (1 - u ^ 2) 1) / (2 * u ^ 2 - u ^ 4) ≤
      ∫ t, 1 / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K) := by
    have h1 : ∫ t, (Set.Icc (1 - u ^ 2) 1).indicator
        (fun _ : ℝ ↦ 1 / (2 * u ^ 2 - u ^ 4)) t ∂(exAG_nu K) =
        (exAG_nu K).real (Set.Icc (1 - u ^ 2) 1) / (2 * u ^ 2 - u ^ 4) := by
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
      ring
    rw [← h1]
    refine integral_mono_ae ((integrable_const _).indicator measurableSet_Icc) hint ?_
    filter_upwards [exAB_ae_mem (exAG_nu K) (exAG_nu_support K)] with t ht
    have hpos : 0 < 1 - t * (1 - u ^ 2) := by nlinarith [ht.1, ht.2, pow_pos hu0 2]
    by_cases hts : t ∈ Set.Icc (1 - u ^ 2) 1
    · rw [Set.indicator_of_mem hts]
      refine one_div_le_one_div_of_le hpos ?_
      have h2 := p2F_denominator_le u t (abs_le.2 ⟨by linarith, hu1.le⟩) hts.1
      rwa [mul_comm] at h2
    · rw [Set.indicator_of_notMem hts]
      positivity
  have h2 := (mul_le_mul_of_nonneg_left hlow hu0.le).trans hle
  rw [← mul_div_assoc, div_le_one hd] at h2
  have h3 : u * (exAG_nu K).real (Set.Icc (1 - u ^ 2) 1) ≤ u * (u * (2 - u ^ 2)) := by
    refine h2.trans (le_of_eq ?_)
    ring
  exact le_of_mul_le_mul_left h3 hu0

/-- **`ν_y([1 - u², 1]) ≤ u(2 - u²)`** (`07`, lines 197-199), for `K ≥ 0` (`0 < y ≤ 1`) and every
`0 ≤ u ≤ 1` (the paper: `u = tanh h`, `h > 0`; at `u = 0` it says that `1` is not an atom). -/
theorem p2F_nu_tail (K : ℝ) (hK : 0 ≤ K) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (exAG_nu K).real (Set.Icc (1 - u ^ 2) 1) ≤ u * (2 - u ^ 2) := by
  rcases hu0.eq_or_lt with rfl | hu0
  · have h1 : Set.Icc (1 - (0 : ℝ) ^ 2) 1 = {1} := by norm_num
    rw [h1, measureReal_def, exAG_nu_no_atom K hK]
    simp
  rcases hu1.eq_or_lt with rfl | hu1
  · have h1 := measureReal_le_one (μ := exAG_nu K) (s := Set.Icc (1 - (1 : ℝ) ^ 2) 1)
    linarith
  have hth : Real.tanh (Real.artanh u) = u := Real.tanh_artanh ⟨by linarith, hu1⟩
  have h := p2F_nu_tail_tanh K hK (Real.artanh u) (Real.artanh_pos ⟨hu0, hu1⟩)
  rwa [hth] at h

/-- **If the support of `ν_y` lies in `[0, 1 - ε]` then `m(y, h) ≤ u/ε`** (`07`, lines 199-200):
`K ≥ 0`, `ε > 0`, `h > 0`, `u = tanh h`. -/
theorem p2F_mag_le_of_support (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε)
    (hs : (exAG_nu K).support ⊆ Set.Icc 0 (1 - ε)) (h : ℝ) (hh : 0 < h) :
    exAG_mag K h ≤ Real.tanh h / ε := by
  obtain ⟨hint, hmag⟩ := exAG_mag_formula K hK h hh
  have hu0 : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hh) (Real.cosh_pos h)
  have h1 : ∫ t, 1 / (1 - t * (1 - Real.tanh h ^ 2)) ∂(exAG_nu K) ≤
      ∫ _, 1 / ε ∂(exAG_nu K) := by
    refine integral_mono_ae hint (integrable_const _) ?_
    filter_upwards [(Measure.support_mem_ae : (exAG_nu K).support ∈ ae (exAG_nu K))] with t ht
    obtain ⟨h2, h3⟩ := hs ht
    refine one_div_le_one_div_of_le hε ?_
    nlinarith [mul_nonneg h2 (sq_nonneg (Real.tanh h))]
  rw [integral_const, probReal_univ, one_smul] at h1
  rw [hmag, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h1 hu0.le

/-- **"A nonzero spontaneous magnetization requires the support to reach `λ = 1`, even though
there is no atom there"** (`07`, lines 201-202): for `K ≥ 0` with `m_sp(y) ≠ 0`, the point `1`
belongs to the support of `ν_y`, `ν_y({1}) = 0`, the support is not contained in any
`[0, 1 - ε]`, and every interval `(1 - ε, 1)` has positive mass. -/
theorem p2F_support_reaches_one (K : ℝ) (hK : 0 ≤ K) (hm : spontaneousMagnetization K ≠ 0) :
    (1 : ℝ) ∈ (exAG_nu K).support ∧ exAG_nu K {1} = 0 ∧
      ∀ ε : ℝ, 0 < ε → ¬ (exAG_nu K).support ⊆ Set.Icc 0 (1 - ε) ∧
        0 < exAG_nu K (Set.Ioo (1 - ε) 1) := by
  have hnot : ∀ ε : ℝ, 0 < ε → ¬ (exAG_nu K).support ⊆ Set.Icc 0 (1 - ε) := by
    intro ε hε hs
    have h1 : Tendsto (fun h : ℝ ↦ Real.tanh h / ε) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun h : ℝ ↦ Real.tanh h / ε) (𝓝 0) (𝓝 (Real.tanh 0 / ε)) :=
        (p2E_hasDerivAt_tanh 0).continuousAt.tendsto.div_const ε
      rw [Real.tanh_zero, zero_div] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h3 := le_of_tendsto_of_tendsto (exAP_main_J60 K hK).1 h1 (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact p2F_mag_le_of_support K hK ε hε hs h hh)
    exact hm (le_antisymm h3 (spontaneousMagnetization_nonneg K))
  have hpos : ∀ ε : ℝ, 0 < ε → 0 < exAG_nu K (Set.Ioo (1 - ε) 1) := by
    intro ε hε
    rw [pos_iff_ne_zero]
    intro h0
    refine hnot ε hε (Measure.support_subset_of_isClosed isClosed_Icc ?_)
    rw [mem_ae_iff]
    refine measure_mono_null (t := (Set.Icc 0 1)ᶜ ∪ (Set.Ioo (1 - ε) 1 ∪ {1})) ?_
      (measure_union_null (exAG_nu_support K) (measure_union_null h0 (exAG_nu_no_atom K hK)))
    intro t ht
    by_cases h1 : t ∈ Set.Icc (0 : ℝ) 1
    · refine Or.inr ?_
      have h2 : 1 - ε < t := by
        by_contra h3
        exact ht ⟨h1.1, not_lt.1 h3⟩
      rcases h1.2.eq_or_lt with h3 | h3
      · exact Or.inr h3
      · exact Or.inl ⟨h2, h3⟩
    · exact Or.inl h1
  refine ⟨?_, exAG_nu_no_atom K hK, fun ε hε ↦ ⟨hnot ε hε, hpos ε hε⟩⟩
  rw [Metric.nhds_basis_ball.mem_measureSupport]
  intro ε hε
  refine (hpos ε hε).trans_le (measure_mono fun t ht ↦ ?_)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-! ### The part of the moments away from `λ = 1` -/

/-- **(eq:moment-amplitude), first limit**: for `K ≥ 0`, `√n m_n(y) → m_sp(y)/√π`. -/
theorem p2F_sqrt_moment_tendsto (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * exAE_M n K) atTop
      (𝓝 (spontaneousMagnetization K / Real.sqrt Real.pi)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  refine ((exAP_main_J60 K hK).2.div_const (Real.sqrt Real.pi)).congr fun n ↦ ?_
  rw [Real.sqrt_mul Real.pi_pos.le]
  field_simp

/-- **The contribution of `[0, 1 - ε]` to `m_n(y) = ∫ λ^n dν_y`** (`07`, lines 207-209): for
`K ≥ 0` and `0 < ε < 1` it is between `0` and `(1 - ε)^n`; the rest is the contribution of
`(1 - ε, 1]`. -/
theorem p2F_moment_part_le (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    0 ≤ ∫ t in Set.Icc 0 (1 - ε), t ^ n ∂(exAG_nu K) ∧
    ∫ t in Set.Icc 0 (1 - ε), t ^ n ∂(exAG_nu K) ≤ (1 - ε) ^ n ∧
    exAE_M n K = ∫ t in Set.Icc 0 (1 - ε), t ^ n ∂(exAG_nu K) +
      ∫ t in Set.Ioc (1 - ε) 1, t ^ n ∂(exAG_nu K) := by
  have hi := exAB_integrable_pow (exAG_nu K) (exAG_nu_support K) n
  refine ⟨setIntegral_nonneg measurableSet_Icc fun t ht ↦ pow_nonneg ht.1 n, ?_, ?_⟩
  · have h1 : ∫ t in Set.Icc 0 (1 - ε), t ^ n ∂(exAG_nu K) ≤
        ∫ _ in Set.Icc 0 (1 - ε), (1 - ε) ^ n ∂(exAG_nu K) :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const (by finiteness))
        measurableSet_Icc fun t ht ↦ pow_le_pow_left₀ ht.1 ht.2 n
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_of_le_one_left (pow_nonneg (by linarith) n) measureReal_le_one)
  · have hd : Disjoint (Set.Icc 0 (1 - ε)) (Set.Ioc (1 - ε) 1) :=
      Set.disjoint_left.2 fun t h1 h2 ↦ absurd h1.2 (not_le.2 h2.1)
    have hu : Set.Icc 0 (1 - ε) ∪ Set.Ioc (1 - ε) 1 = Set.Icc (0 : ℝ) 1 :=
      Set.Icc_union_Ioc_eq_Icc (by linarith) (by linarith)
    rw [← setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn, hu,
      Measure.restrict_eq_self_of_ae_mem (exAB_ae_mem _ (exAG_nu_support K)),
      exAG_nu_moment K hK]

/-- **"Thus only the distribution near `λ = 1` can contribute to the limit of `√n m_n(y)`"**
(`07`, lines 209-210): for `K ≥ 0` and `0 < ε < 1`, `√n` times the contribution of `[0, 1 - ε]`
to `m_n(y)` tends to `0`, and `√n` times the contribution of `(1 - ε, 1]` tends to
`m_sp(y)/√π`. -/
theorem p2F_moment_part_tendsto (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * ∫ t in Set.Icc 0 (1 - ε), t ^ n ∂(exAG_nu K)) atTop
      (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt n * ∫ t in Set.Ioc (1 - ε) 1, t ^ n ∂(exAG_nu K)) atTop
      (𝓝 (spontaneousMagnetization K / Real.sqrt Real.pi)) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt n *
      ∫ t in Set.Icc 0 (1 - ε), t ^ n ∂(exAG_nu K)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 1 * (1 - ε) ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
        (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _)
        (p2F_moment_part_le K hK ε hε0 hε1 n).1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 1 := by
      rw [pow_one, Real.sqrt_le_left (by linarith)]
      nlinarith
    exact mul_le_mul h3 (p2F_moment_part_le K hK ε hε0 hε1 n).2.1
      (p2F_moment_part_le K hK ε hε0 hε1 n).1 (by positivity)
  refine ⟨h1, ?_⟩
  have h2 := (p2F_sqrt_moment_tendsto K hK).sub h1
  rw [sub_zero] at h2
  refine h2.congr fun n ↦ ?_
  rw [(p2F_moment_part_le K hK ε hε0 hε1 n).2.2]
  ring

end Ising3D
