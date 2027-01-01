import Ising.PaperII.Cubic.AnalyticPressure.Analytic

/-!
# The explicit energy coefficient bound (stage AF, Lemma 8.2)

Paper: Lemma `bulk:coefficient-bound` of `manuscript/cubic_ising_ams.tex` (tex 1737-1761): for
every
`n ≥ 0`, `|h_n| ≤ (n + 1) (log 2) 24^{n+1} < 2^{6n+5}`, where `h_n = [zⁿ] H₃ = (n + 1) [z^{n+1}] F₃`
(`cubAB_h`, `cubAB_h_eq`).

* `cubAF_bd_lt`: the elementary inequality `(n + 1) (log 2) 24^{n+1} < 2^{6n+5}`, from
  `n + 1 ≤ 2ⁿ`, `log 2 < 1` and `24 < 32`;
* `cubAF_abs_h_le`: the first inequality, from the coefficient bound `|[z^k] F₃| ≤ (log 2) 24^k`
  of Theorem 6.4 (`cubAF_abs_coeff_F3_le`).
-/

set_option autoImplicit false

namespace Ising3D

/-- The elementary inequality of the proof of Lemma 8.2 (tex 1752-1760):
`(n + 1) (log 2) 24^{n+1} < 2^{6n+5}` for every `n ≥ 0`, since `n + 1 ≤ 2ⁿ`, `log 2 < 1` and
`24^{n+1} ≤ 32^{n+1}`, and `2ⁿ 32^{n+1} = 2^{6n+5}`. -/
theorem cubAF_bd_lt (n : ℕ) :
    ((n : ℝ) + 1) * Real.log 2 * 24 ^ (n + 1) < 2 ^ (6 * n + 5) := by
  have h1 : ((n : ℝ) + 1) ≤ 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    exact_mod_cast this
  have hlog : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h24 : (24 : ℝ) ^ (n + 1) ≤ 32 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) * 24 ^ (n + 1) := by positivity
  have h32 : (2 : ℝ) ^ (6 * n + 5) = 2 ^ n * 32 ^ (n + 1) := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add]
    ring_nf
  calc ((n : ℝ) + 1) * Real.log 2 * 24 ^ (n + 1)
      = Real.log 2 * (((n : ℝ) + 1) * 24 ^ (n + 1)) := by ring
    _ < 1 * (((n : ℝ) + 1) * 24 ^ (n + 1)) := mul_lt_mul_of_pos_right hlog hpos
    _ = ((n : ℝ) + 1) * 24 ^ (n + 1) := one_mul _
    _ ≤ 2 ^ n * 32 ^ (n + 1) :=
        mul_le_mul h1 h24 (by positivity) (by positivity)
    _ = 2 ^ (6 * n + 5) := h32.symm

/-- The first inequality of Lemma 8.2 (tex 1745-1750): `|h_n| ≤ (n + 1) (log 2) 24^{n+1}`, since
`h_n = (n + 1) [z^{n+1}] F₃` and `|[z^k] F₃| ≤ (log 2) 24^k` (eq. 6.6). -/
theorem cubAF_abs_h_le (n : ℕ) :
    |((cubAB_h n : ℚ) : ℝ)| ≤ ((n : ℝ) + 1) * Real.log 2 * 24 ^ (n + 1) := by
  rw [cubAB_h_eq, Rat.cast_mul, abs_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
    abs_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (cubAF_abs_coeff_F3_le (n + 1)) (by positivity)

end Ising3D
