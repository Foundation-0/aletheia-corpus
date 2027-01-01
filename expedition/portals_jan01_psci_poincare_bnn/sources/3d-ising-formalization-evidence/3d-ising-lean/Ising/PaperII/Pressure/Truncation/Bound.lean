import Ising.PaperII.Pressure.LeeYang.Limit

/-!
# Stage P2F: the uniform bound on the moments and the summable majorant

Paper II, section 5.4 and 5.5 (`05-zero-field.tex`, lines 297-383): lem:uniform,
(eq:moment-bound), (eq:pressure-majorant), the bound on `ξ₀^n B_n(y)`, and the numerical tail
estimate `½ Σ_{n > N} n^{-3/2} ≤ ½ ∫_N^∞ s^{-3/2} ds = 1/√N` of (eq:finiteerror).

Throughout `y = e^{-4K} = exAE_y K`, so `0 < y ≤ 1` is `0 ≤ K`; `ξ₀ = (1 - y)/4`;
`m_{V,n}(y) = p2E_mom L K n` is the finite-volume moment and `m_n(y) = exAE_M n K` the limiting
one. Every finite-volume statement holds for every side `L ≥ 1` (the paper: `L ≥ 3`).

* `p2F_kernel_max`, `p2F_pow_le_kernel`, `p2F_uniform_chain`: the steps of the proof of
  lem:uniform;
* `p2F_lem_uniform`: lem:uniform, `0 ≤ m_{V,n}(y) ≤ 1/√(n+1)`;
* `p2F_lem_uniform_limit`: the same bound for the limiting moments `m_n(y)`;
* `p2F_pressure_majorant`, `p2F_pressure_majorant_limit`, `p2F_majorant_summable`:
  (eq:pressure-majorant);
* `p2F_B_bound`: `0 ≤ ((1-y)/4)^n B_n(y) ≤ 1/(2√(n+1))`;
* `p2F_tail_integral`: `½ Σ_{n > N} n^{-3/2} ≤ ½ ∫_N^∞ s^{-3/2} ds = 1/√N`.
-/

open Polynomial MeasureTheory Filter Topology

set_option autoImplicit false

namespace Ising3D

/-! ### The proof of lem:uniform -/

/-- The derivative in the proof of lem:uniform: with `w_n = n/(n+1)`,
`d/dλ [λ^n (1 - w_n λ)] = n λ^{n-1} (1 - λ)`, for `n ≥ 1`. -/
theorem p2F_kernel_hasDerivAt (n : ℕ) (hn : 1 ≤ n) (l : ℝ) :
    HasDerivAt (fun l : ℝ ↦ l ^ n * (1 - (n : ℝ) / (n + 1) * l))
      (n * l ^ (n - 1) * (1 - l)) l := by
  have h1 : HasDerivAt (fun l : ℝ ↦ l ^ n) (n * l ^ (n - 1)) l := hasDerivAt_pow n l
  have h2 : HasDerivAt (fun l : ℝ ↦ 1 - (n : ℝ) / (n + 1) * l) (-((n : ℝ) / (n + 1) * 1)) l :=
    ((hasDerivAt_id l).const_mul ((n : ℝ) / (n + 1))).const_sub 1
  refine (h1.mul h2).congr_deriv ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]
  field_simp
  ring

/-- For `λ ≥ 0` the function `λ ↦ λ^n (1 - w_n λ)`, `w_n = n/(n+1)`, is at most its value
`1 - w_n = 1/(n+1)` at `λ = 1`; every `n ≥ 0`. -/
theorem p2F_kernel_le (n : ℕ) (l : ℝ) (h0 : 0 ≤ l) :
    l ^ n * (1 - (n : ℝ) / (n + 1) * l) ≤ 1 / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have key : l ^ n * ((n : ℝ) + 1 - n * l) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := ih (by positivity)
      have h3 : 0 ≤ l ^ n := pow_nonneg h0 n
      push_cast
      have h4 : l ^ (n + 1) * ((n : ℝ) + 1 + 1 - (n + 1) * l) =
          l ^ n * ((n : ℝ) + 1 - n * l) - l ^ n * (n + 1) * (1 - l) ^ 2 := by
        rw [pow_succ]
        ring
      rw [h4]
      have h5 : 0 ≤ l ^ n * ((n : ℝ) + 1) * (1 - l) ^ 2 := by positivity
      linarith
  rw [le_div_iff₀ hn]
  have h6 : l ^ n * (1 - (n : ℝ) / (n + 1) * l) * (n + 1) = l ^ n * ((n : ℝ) + 1 - n * l) := by
    field_simp
  rw [h6]
  exact key

/-- **The maximization in the proof of lem:uniform** (`05`, lines 313-319). For `n ≥ 1` and
`w_n = n/(n+1)`: on `[0,1]` the derivative `n λ^{n-1} (1 - λ)` of `λ^n (1 - w_n λ)` is
nonnegative; the maximum is attained at `λ = 1` and equals `1 - w_n = 1/(n+1)`. -/
theorem p2F_kernel_max (n : ℕ) (hn : 1 ≤ n) :
    (∀ l : ℝ, HasDerivAt (fun l : ℝ ↦ l ^ n * (1 - (n : ℝ) / (n + 1) * l))
      (n * l ^ (n - 1) * (1 - l)) l) ∧
    (∀ l ∈ Set.Icc (0 : ℝ) 1, 0 ≤ n * l ^ (n - 1) * (1 - l)) ∧
    IsMaxOn (fun l : ℝ ↦ l ^ n * (1 - (n : ℝ) / (n + 1) * l)) (Set.Icc 0 1) 1 ∧
    (1 : ℝ) ^ n * (1 - (n : ℝ) / (n + 1) * 1) = 1 - (n : ℝ) / (n + 1) ∧
    1 - (n : ℝ) / (n + 1) = 1 / (n + 1) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have h1 : 1 - (n : ℝ) / (n + 1) = 1 / (n + 1) := by
    field_simp
    ring
  refine ⟨p2F_kernel_hasDerivAt n hn, fun l hl ↦ ?_, fun l hl ↦ ?_, by simp, h1⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hl.1 _)) (by linarith [hl.2])
  · change l ^ n * (1 - (n : ℝ) / (n + 1) * l) ≤ 1 ^ n * (1 - (n : ℝ) / (n + 1) * 1)
    rw [one_pow, one_mul, mul_one, h1]
    exact p2F_kernel_le n l hl.1

/-- For `λ ≤ 1` the denominator `1 - w_n λ`, `w_n = n/(n+1)`, is positive. -/
theorem p2F_kernel_denom_pos (n : ℕ) (l : ℝ) (h1 : l ≤ 1) :
    0 < 1 - (n : ℝ) / (n + 1) * l := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have h2 : (n : ℝ) / (n + 1) < 1 := by
    rw [div_lt_one hn0]
    linarith
  have h3 : (n : ℝ) / (n + 1) * l ≤ (n : ℝ) / (n + 1) * 1 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- **The pointwise bound in the proof of lem:uniform** (`05`, lines 319-322): for
`0 ≤ λ ≤ 1` and every `n`, `0 ≤ λ^n ≤ 1/((n+1)(1 - w_n λ))`, `w_n = n/(n+1)`. -/
theorem p2F_pow_le_kernel (n : ℕ) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    0 ≤ l ^ n ∧ l ^ n ≤ 1 / ((n + 1) * (1 - (n : ℝ) / (n + 1) * l)) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have h2 := p2F_kernel_denom_pos n l h1
  refine ⟨pow_nonneg h0 n, ?_⟩
  rw [← div_div, le_div_iff₀ h2]
  exact p2F_kernel_le n l h0

/-- `1/((n+1) √(1 - w_n)) = 1/√(n+1)` for `w_n = n/(n+1)`. -/
theorem p2F_uniform_value (n : ℕ) :
    1 / (((n : ℝ) + 1) * Real.sqrt (1 - (n : ℝ) / (n + 1))) = 1 / Real.sqrt (n + 1) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have h1 : 1 - (n : ℝ) / (n + 1) = 1 / (n + 1) := by
    field_simp
    ring
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hn0
  have hs2 : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = n + 1 :=
    Real.mul_self_sqrt hn0.le
  have h2 : ((n : ℝ) + 1) * Real.sqrt (1 - (n : ℝ) / (n + 1)) = Real.sqrt (n + 1) := by
    rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div, div_eq_iff hs.ne', hs2]
  rw [h2]

/-- **The chain of inequalities in the proof of lem:uniform** (`05`, lines 323-330). For `K ≥ 0`
(`0 < y ≤ 1`), every `L` and every `n`, with `w_n = n/(n+1)`:
`m_{V,n}(y) ≤ (1/(n+1)) ∫ dν_{V,y}(λ)/(1 - w_n λ) ≤ 1/((n+1) √(1 - w_n)) = 1/√(n+1)`. -/
theorem p2F_uniform_chain (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    p2E_mom L K n ≤ 1 / ((n : ℝ) + 1) *
        ∫ t, (1 - (n : ℝ) / (n + 1) * t)⁻¹ ∂(exAH_nuL L K) ∧
      1 / ((n : ℝ) + 1) * ∫ t, (1 - (n : ℝ) / (n + 1) * t)⁻¹ ∂(exAH_nuL L K) ≤
        1 / (((n : ℝ) + 1) * Real.sqrt (1 - (n : ℝ) / (n + 1))) ∧
      1 / (((n : ℝ) + 1) * Real.sqrt (1 - (n : ℝ) / (n + 1))) = 1 / Real.sqrt (n + 1) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hw0 : 0 ≤ (n : ℝ) / (n + 1) := by positivity
  have hw1 : (n : ℝ) / (n + 1) < 1 := by
    rw [div_lt_one hn0]
    linarith
  rw [← p2E_res_eq_integral]
  refine ⟨?_, ?_, p2F_uniform_value n⟩
  · have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := by
      have : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
      positivity
    rw [p2E_mom, p2E_res, ← mul_div_assoc, ← Multiset.sum_map_mul_left]
    refine div_le_div_of_nonneg_right (Multiset.sum_map_le_sum_map _ _ fun ζ hζ ↦ ?_) hL0.le
    obtain ⟨h0, h1⟩ := p2E_fold_mem_Ico L K hK ζ hζ
    refine (p2F_pow_le_kernel n _ h0 h1.le).2.trans (le_of_eq ?_)
    rw [← div_div, div_eq_mul_inv (1 / ((n : ℝ) + 1))]
  · have h1 := p2E_res_le L K hK _ hw0 hw1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))
    refine h2.trans (le_of_eq ?_)
    rw [div_mul_div_comm, one_mul]

/-- **lem:uniform (uniform bound on the moments), (eq:moment-bound).** For every periodic cube
(every side `L ≥ 1`; the paper: `L ≥ 3`), every `0 < y ≤ 1` (`y = e^{-4K}`, `K ≥ 0`) and every
`n` (the paper: `n ≥ 1`): `0 ≤ m_{V,n}(y) ≤ 1/√(n+1)`. -/
theorem p2F_lem_uniform (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ p2E_mom L K n ∧ p2E_mom L K n ≤ 1 / Real.sqrt (n + 1) := by
  obtain ⟨h1, h2, h3⟩ := p2F_uniform_chain L K hK n
  exact ⟨p2E_mom_nonneg L K hK n, (h1.trans h2).trans h3.le⟩

/-- **The uniform bound for the limiting moments**: for `0 < y ≤ 1` (`K ≥ 0`) and every `n`,
`0 ≤ m_n(y) ≤ 1/√(n+1)`, by (eq:bulk-moments) at any `L ≥ 2n`. -/
theorem p2F_lem_uniform_limit (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ exAE_M n K ∧ exAE_M n K ≤ 1 / Real.sqrt (n + 1) := by
  have h := p2F_lem_uniform (2 * n + 1) K hK n
  rwa [p2E_mom_stable (2 * n + 1) K hK n (by omega)] at h

/-! ### The summable majorant -/

/-- The chain `0 ≤ a w^n/(2n) ≤ 1/(2n √(n+1)) ≤ 1/(2 n^{3/2})` for `0 ≤ a ≤ 1/√(n+1)`,
`0 ≤ w ≤ 1` and `n ≥ 1`. -/
theorem p2F_majorant_aux (a w : ℝ) (n : ℕ) (hn : 1 ≤ n) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 / Real.sqrt (n + 1)) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ a / (2 * n) * w ^ n ∧
      a / (2 * n) * w ^ n ≤ 1 / (2 * n * Real.sqrt (n + 1)) ∧
      1 / (2 * (n : ℝ) * Real.sqrt (n + 1)) ≤ 1 / (2 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hs1 : Real.sqrt (n : ℝ) ≤ Real.sqrt (n + 1) := Real.sqrt_le_sqrt (by linarith)
  have hc : 0 ≤ a / (2 * n) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · calc a / (2 * n) * w ^ n ≤ a / (2 * n) := mul_le_of_le_one_right hc (pow_le_one₀ hw0 hw1)
      _ ≤ 1 / Real.sqrt (n + 1) / (2 * n) := div_le_div_of_nonneg_right ha1 (by positivity)
      _ = 1 / (2 * n * Real.sqrt (n + 1)) := by rw [div_div, mul_comm (Real.sqrt _)]
  · have h1 : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [h1, ← mul_assoc]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hs1 (by positivity))

/-- **(eq:pressure-majorant).** For every periodic cube, `0 < y ≤ 1` (`K ≥ 0`), `0 ≤ w ≤ 1` and
`n ≥ 1`: `0 ≤ m_{V,n}(y) w^n/(2n) ≤ 1/(2n √(n+1)) ≤ 1/(2 n^{3/2})`. The bound does not depend
on the volume or the temperature, and it is summable (`p2F_majorant_summable`). -/
theorem p2F_pressure_majorant (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ p2E_mom L K n / (2 * n) * w ^ n ∧
      p2E_mom L K n / (2 * n) * w ^ n ≤ 1 / (2 * n * Real.sqrt (n + 1)) ∧
      1 / (2 * (n : ℝ) * Real.sqrt (n + 1)) ≤ 1 / (2 * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  p2F_majorant_aux _ w n hn (p2F_lem_uniform L K hK n).1 (p2F_lem_uniform L K hK n).2 hw0 hw1

/-- **(eq:pressure-majorant) for the limiting coefficients** ("the bound passes to each limiting
coefficient by stabilization", proof of cor:zero): for `K ≥ 0`, `0 ≤ w ≤ 1`, `n ≥ 1`,
`0 ≤ m_n(y) w^n/(2n) ≤ 1/(2n √(n+1)) ≤ 1/(2 n^{3/2})`. -/
theorem p2F_pressure_majorant_limit (K : ℝ) (hK : 0 ≤ K) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ exAE_M n K / (2 * n) * w ^ n ∧
      exAE_M n K / (2 * n) * w ^ n ≤ 1 / (2 * n * Real.sqrt (n + 1)) ∧
      1 / (2 * (n : ℝ) * Real.sqrt (n + 1)) ≤ 1 / (2 * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  p2F_majorant_aux _ w n hn (p2F_lem_uniform_limit K hK n).1 (p2F_lem_uniform_limit K hK n).2
    hw0 hw1

/-- **The majorant of (eq:pressure-majorant) is summable**: `Σ_{n ≥ 1} 1/(2 n^{3/2}) < ∞`. -/
theorem p2F_majorant_summable :
    Summable fun n : ℕ ↦ 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := (exAB_summable_tail 0).mul_left (1 / 2)
  refine h.congr fun n ↦ ?_
  rw [add_zero, Real.rpow_neg (Nat.cast_nonneg _), one_div, one_div, mul_inv]

/-- **The bound on `ξ₀^n B_n(y)`** (`05`, lines 359-366): for `0 < y ≤ 1` (`K ≥ 0`) and
`n ≥ 1`, `0 ≤ ((1 - y)/4)^n B_n(y) ≤ 1/(2√(n+1))`. -/
theorem p2F_B_bound (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ ((1 - exAE_y K) / 4) ^ n * aeval (exAE_y K) (exAE_B n) ∧
      ((1 - exAE_y K) / 4) ^ n * aeval (exAE_y K) (exAE_B n) ≤ 1 / (2 * Real.sqrt (n + 1)) := by
  obtain ⟨h1, h2⟩ := p2F_lem_uniform_limit K hK n
  rw [exAG_M_eq K n hn, exAE_d] at h1 h2
  have h3 : 1 / (2 * Real.sqrt ((n : ℝ) + 1)) = 1 / Real.sqrt (n + 1) / 2 := by
    rw [div_div, mul_comm]
  rw [h3]
  constructor <;> linarith

/-! ### The numerical tail -/

/-- **The last two steps of (eq:finiteerror)**: for `N ≥ 1`,
`½ Σ_{n > N} n^{-3/2} ≤ ½ ∫_N^∞ s^{-3/2} ds = 1/√N`. -/
theorem p2F_tail_integral (N : ℕ) (hN : 1 ≤ N) :
    1 / 2 * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        1 / 2 * ∫ s in Set.Ioi (N : ℝ), s ^ (-(3 / 2 : ℝ)) ∧
      1 / 2 * ∫ s in Set.Ioi (N : ℝ), s ^ (-(3 / 2 : ℝ)) = 1 / Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : ∫ s in Set.Ioi (N : ℝ), s ^ (-(3 / 2 : ℝ)) = 2 / Real.sqrt N := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hN0,
      show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow]
    field_simp
  rw [h1]
  refine ⟨mul_le_mul_of_nonneg_left (exAB_tail_le N hN) (by norm_num), by ring⟩

end Ising3D
