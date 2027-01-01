import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAB: the Beta integral, the Gamma ratio and the tail of `∑ n^{-3/2}`

Generic real analysis behind the chain (tex 661-668 of `cubic_ising_onsager.tex`)
`2n ∫_0^1 a^{n-1} √(1-a) da = √π Γ(n+1)/Γ(n+3/2) ≤ √(π/n)`, the log-convexity inequality
`Γ(n+1)² ≤ Γ(n+1/2) Γ(n+3/2)` used for its last step, and the remainder estimate
`(1/2) √π ∑_{n>N} n^{-3/2} ≤ √(π/N)` (tex 675). Nothing here refers to a measure or to the
Ising model.
-/

set_option autoImplicit false

namespace Ising3D

/-- The real integral `∫_0^1 a^{n-1} √(1-a) da`, cast to `ℂ`, is Mathlib's Beta integral
`B(n, 3/2)` (for `n ≥ 1`). -/
theorem exAB_gam_beta_cast (n : ℕ) (hn : 1 ≤ n) :
    ((∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) : ℝ) : ℂ) =
      Complex.betaIntegral n (3 / 2) := by
  rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  have h1 : (0 : ℝ) ≤ 1 - x := sub_nonneg.2 hx.2
  have e1 : ((n : ℂ) - 1) = ((n - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  have e2 : ((3 / 2 : ℂ) - 1) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  rw [e1, e2, Complex.cpow_natCast, Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_cpow h1, Complex.ofReal_sub, Complex.ofReal_one]

/-- `Γ(3/2) = √π / 2`. -/
theorem exAB_gam_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

/-- `Γ(n) Γ(3/2) = Γ(n + 3/2) ∫_0^1 a^{n-1} √(1-a) da` for `n ≥ 1` (the Beta-Gamma relation). -/
theorem exAB_gam_beta_gamma (n : ℕ) (hn : 1 ≤ n) :
    Real.Gamma n * Real.Gamma (3 / 2) =
      Real.Gamma (n + 3 / 2) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) := by
  have hs : 0 < ((n : ℂ)).re := by
    rw [Complex.natCast_re]; exact_mod_cast hn
  have ht : 0 < ((3 / 2 : ℂ)).re := by norm_num
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  rw [← exAB_gam_beta_cast n hn] at h
  have e3 : ((3 / 2 : ℂ)) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have e4 : ((n : ℂ)) = ((n : ℝ) : ℂ) := by push_cast; rfl
  rw [e3, e4, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- **Beta integral (tex 664-666).** For `n ≥ 1`,
`2n ∫_0^1 a^{n-1} √(1-a) da = √π Γ(n+1)/Γ(n+3/2)`. (For `n = 0` the left side is `0` and the
right side is `2`, so the hypothesis is needed.) -/
theorem exAB_beta_value (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) =
      Real.sqrt Real.pi * Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hG : 0 < Real.Gamma (n + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h := exAB_gam_beta_gamma n hn
  rw [exAB_gam_three_halves] at h
  rw [eq_div_iff hG.ne', Real.Gamma_add_one hn0.ne']
  linear_combination (-2 * (n : ℝ)) * h

/-- **Log-convexity of Gamma (tex 668).** `Γ(n+1)² ≤ Γ(n+1/2) Γ(n+3/2)` for every natural
`n`. -/
theorem exAB_gamma_logconvex (n : ℕ) :
    Real.Gamma (n + 1) ^ 2 ≤ Real.Gamma (n + 1 / 2) * Real.Gamma (n + 3 / 2) := by
  have hx : (0 : ℝ) < n + 1 / 2 := by positivity
  have hy : (0 : ℝ) < n + 3 / 2 := by positivity
  have hz : (0 : ℝ) < n + 1 := by positivity
  have hGx := Real.Gamma_pos_of_pos hx
  have hGy := Real.Gamma_pos_of_pos hy
  have hGz := Real.Gamma_pos_of_pos hz
  have h := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • ((n : ℝ) + 1 / 2) + (1 / 2 : ℝ) • ((n : ℝ) + 3 / 2) = n + 1 := by
    simp only [smul_eq_mul]; ring
  rw [e] at h
  simp only [Function.comp_apply, smul_eq_mul] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hGx.ne' hGy.ne']
  push_cast
  linarith

/-- **Gamma ratio (tex 666).** For `n ≥ 1`, `√π Γ(n+1)/Γ(n+3/2) ≤ √(π/n)`. -/
theorem exAB_gamma_ratio_le (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt Real.pi * Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2) ≤
      Real.sqrt (Real.pi / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < n + 1 / 2 := by positivity
  have hGx := Real.Gamma_pos_of_pos hx
  have hGy : 0 < Real.Gamma (n + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGz : 0 < Real.Gamma (n + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hlc := exAB_gamma_logconvex n
  have hrec : Real.Gamma (n + 3 / 2) = (n + 1 / 2) * Real.Gamma (n + 1 / 2) := by
    rw [← Real.Gamma_add_one hx.ne']
    congr 1
    ring
  have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  rw [Real.le_sqrt (by positivity) (by positivity), div_pow, mul_pow, hpi,
    div_le_div_iff₀ (by positivity) hn0]
  have h1 : (n : ℝ) * Real.Gamma (n + 1) ^ 2 ≤ Real.Gamma (n + 3 / 2) ^ 2 := by
    calc (n : ℝ) * Real.Gamma (n + 1) ^ 2
        ≤ (n + 1 / 2) * (Real.Gamma (n + 1 / 2) * Real.Gamma (n + 3 / 2)) := by
          apply mul_le_mul _ hlc (by positivity) (by positivity)
          linarith
      _ = Real.Gamma (n + 3 / 2) ^ 2 := by rw [hrec]; ring
  calc Real.pi * Real.Gamma (n + 1) ^ 2 * n = Real.pi * (n * Real.Gamma (n + 1) ^ 2) := by ring
    _ ≤ Real.pi * Real.Gamma (n + 3 / 2) ^ 2 := by
      exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le

/-- The Beta integral is at most `√(π/n)` for `n ≥ 1` (the two previous statements combined). -/
theorem exAB_beta_le (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) ≤
      Real.sqrt (Real.pi / n) := by
  rw [exAB_beta_value n hn]
  exact exAB_gamma_ratio_le n hn

/-- `x^{-3/2} = 1/(x √x)` for real `x > 0`. -/
theorem exAB_gam_rpow_neg (x : ℝ) (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = 1 / (x * Real.sqrt x) := by
  have h : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [Real.rpow_neg hx.le, h, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

/-- `√(π/k)/k = √π k^{-3/2}` for `k ≥ 1`: the bound `M_k ≤ √(π/k)` turns `M_k/k` into the
general term of the series `√π ∑ k^{-3/2}`. -/
theorem exAB_sqrt_pi_div (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt (Real.pi / k) / k = Real.sqrt Real.pi * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  rw [exAB_gam_rpow_neg _ hk0, Real.sqrt_div Real.pi_pos.le]
  field_simp

/-- The tail `∑_{k > N} k^{-3/2}` converges (for every `N`, including `N = 0`). -/
theorem exAB_summable_tail (N : ℕ) :
    Summable fun n : ℕ ↦ ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.2 (by norm_num)
  exact (summable_nat_add_iff (N + 1)).2 h

/-- Telescoping bound: `(x+1)^{-3/2} ≤ 2/√x - 2/√(x+1)` for real `x > 0`. -/
theorem exAB_gam_term_le (x : ℝ) (hx : 0 < x) :
    (x + 1) ^ (-(3 / 2 : ℝ)) ≤ 2 / Real.sqrt x - 2 / Real.sqrt (x + 1) := by
  have hx1 : 0 < x + 1 := by positivity
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have ht : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.2 hx1
  have hst : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have ht2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt hx1.le
  rw [exAB_gam_rpow_neg _ hx1]
  generalize Real.sqrt x = s at *
  generalize Real.sqrt (x + 1) = t at *
  subst hs2
  rw [← ht2, ← sub_nonneg]
  have e : 2 / s - 2 / t - 1 / (t ^ 2 * t) = (t - s) ^ 2 * (2 * t + s) / (s * t ^ 3) := by
    field_simp
    linear_combination s * ht2
  rw [e]
  have : 0 ≤ 2 * t + s := by linarith
  positivity

/-- Partial sums of the tail: `∑_{n<m} (n+N+1)^{-3/2} ≤ 2/√N - 2/√(m+N)` for `N ≥ 1`. -/
theorem exAB_gam_partial_le (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    ∑ n ∈ Finset.range m, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 / Real.sqrt N - 2 / Real.sqrt ((m + N : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) < ((m + N : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le hN (Nat.le_add_left N m)
    have h := exAB_gam_term_le _ hpos
    have e1 : ((m + N + 1 : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) + 1 := by push_cast; ring
    have e2 : ((m + 1 + N : ℕ) : ℝ) = ((m + N : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e1, e2]
    linarith

/-- The tail is at most `2/√N`: `∑_{k > N} k^{-3/2} ≤ 2/√N` for `N ≥ 1` (comparison with
`∫_N^∞ t^{-3/2} dt`, or telescoping `k^{-3/2} ≤ 2(1/√(k-1) - 1/√k)`). -/
theorem exAB_tail_le (N : ℕ) (hN : 1 ≤ N) :
    ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 / Real.sqrt N := by
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun m => ?_
  have h := exAB_gam_partial_le N hN m
  have h2 : 0 ≤ 2 / Real.sqrt ((m + N : ℕ) : ℝ) := by positivity
  linarith

/-- **Remainder estimate (tex 675).** `(1/2) √π ∑_{k > N} k^{-3/2} ≤ √(π/N)` for `N ≥ 1`. -/
theorem exAB_tail_sum_le (N : ℕ) (hN : 1 ≤ N) :
    1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      Real.sqrt (Real.pi / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have h := exAB_tail_le N hN
  have hp : 0 ≤ 1 / 2 * Real.sqrt Real.pi := by positivity
  calc 1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ 1 / 2 * Real.sqrt Real.pi * (2 / Real.sqrt N) := mul_le_mul_of_nonneg_left h hp
    _ = Real.sqrt (Real.pi / N) := by
      rw [Real.sqrt_div Real.pi_pos.le]
      field_simp

end Ising3D
