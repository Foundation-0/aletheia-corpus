import Ising.Shared.DifferentialEquations.Chudnovsky.Definitions

/-!
# Chudnovsky's theorem over `ℚ`: G-bounds for the derivatives of a G-series

`chud_gvec_of_gseries`: if `P` is a G-series, the vector `(P, P', …, P^{(n-1)})` satisfies the
G-bounds `ChudGVec`.
-/

open Polynomial

namespace Ising3D

/-- Coefficients of iterated derivatives:
`coeff_k P^{(i)} = (k+i)(k+i-1)⋯(k+1) · coeff_{k+i} P`. -/
theorem chud_coeff_iterate_derivative (P : PowerSeries ℚ) (i k : ℕ) :
    PowerSeries.coeff k ((fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) =
      ((k + i).descFactorial i : ℚ) * PowerSeries.coeff (k + i) P := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [chud_iterate_derivative_succ, PowerSeries.coeff_derivative, ih (k + 1),
      show k + (i + 1) = k + 1 + i by ring, Nat.descFactorial_succ,
      show k + 1 + i - i = k + 1 by omega]
    push_cast
    ring

/-- **G-bounds for derivatives (A0 (iii)).** If `P` is a G-series then the vector
`(P, P', …, P^{(n-1)})` satisfies the G-bounds `ChudGVec` for some constant.
Proof: let `C ≥ 1` be the constant of `P` (`1 ≤ D ≤ C^1` forces `C ≥ 1`) and
`C₁ := n! (2C)^(n+1)`. Then `coeff_k P^{(i)} = (k+i)⋯(k+1) a_{k+i} = i! C(k+i,i) a_{k+i}`, so
`|coeff_k P^{(i)}| ≤ n! 2^(k+i) C^(k+i+1) ≤ C₁^(k+1)` for `i < n`; and the denominator `D_{K+n}`
of `a_0, …, a_{K+n}` works for all `i < n`, `k ≤ K`, with `D_{K+n} ≤ C^(K+n+1) ≤ C₁^(K+1)`. -/
theorem chud_gvec_of_gseries (P : PowerSeries ℚ) (hP : AckGSeries P) (n : ℕ) :
    ∃ C : ℝ, ChudGVec
      (fun i : Fin n ↦ (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[(i : ℕ)] P) C := by
  obtain ⟨C, hC⟩ := hP
  have hC1 : 1 ≤ C := by
    obtain ⟨-, D, hD0, hDC, -⟩ := hC 0
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD0
    simpa using this.trans hDC
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hC1
  have h2C : (1 : ℝ) ≤ 2 * C := by linarith
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  -- the multiplier is at most `n! 2^(k+i)`
  have hmult : ∀ (i : Fin n) (k : ℕ),
      (((k + (i : ℕ)).descFactorial (i : ℕ) : ℕ) : ℝ) ≤ n.factorial * 2 ^ (k + (i : ℕ)) := by
    intro i k
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have h1 : (i : ℕ).factorial ≤ n.factorial := Nat.factorial_le i.isLt.le
    have h2 : (k + (i : ℕ)).choose (i : ℕ) ≤ 2 ^ (k + (i : ℕ)) := Nat.choose_le_two_pow _ _
    exact_mod_cast Nat.mul_le_mul h1 h2
  have hpow : ∀ m : ℕ, (n.factorial : ℝ) * (2 * C) ^ ((n + 1) * (m + 1)) ≤
      (n.factorial * (2 * C) ^ (n + 1)) ^ (m + 1) := by
    intro m
    rw [mul_pow (n.factorial : ℝ) ((2 * C) ^ (n + 1)) (m + 1), ← pow_mul]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hfac (Nat.succ_ne_zero m)) (by positivity)
  refine ⟨n.factorial * (2 * C) ^ (n + 1), ?_, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hfac (one_le_pow₀ h2C)
  · intro i k
    rw [chud_coeff_iterate_derivative, Rat.cast_mul, Rat.cast_natCast, abs_mul, Nat.abs_cast]
    have hi := i.isLt
    have hexp : k + (i : ℕ) + 1 ≤ (n + 1) * (k + 1) := by nlinarith
    calc (((k + (i : ℕ)).descFactorial (i : ℕ) : ℕ) : ℝ) *
          |((PowerSeries.coeff (k + (i : ℕ)) P : ℚ) : ℝ)|
        ≤ (n.factorial * 2 ^ (k + (i : ℕ))) * C ^ (k + (i : ℕ) + 1) :=
          mul_le_mul (hmult i k) (hC (k + i)).1 (abs_nonneg _) (by positivity)
      _ ≤ n.factorial * (2 * C) ^ (k + (i : ℕ) + 1) := by
          rw [mul_pow, pow_succ (2 : ℝ)]
          have : (0 : ℝ) ≤ n.factorial * 2 ^ (k + (i : ℕ)) * C ^ (k + (i : ℕ) + 1) := by positivity
          nlinarith
      _ ≤ n.factorial * (2 * C) ^ ((n + 1) * (k + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2C hexp) (by positivity)
      _ ≤ (n.factorial * (2 * C) ^ (n + 1)) ^ (k + 1) := hpow k
  · intro K
    obtain ⟨-, D, hD0, hDC, hD⟩ := hC (K + n)
    refine ⟨D, hD0, ?_, fun i k hk ↦ ?_⟩
    · have hexp : K + n + 1 ≤ (n + 1) * (K + 1) := by nlinarith
      calc (D : ℝ) ≤ C ^ (K + n + 1) := hDC
        _ ≤ (2 * C) ^ (K + n + 1) := pow_le_pow_left₀ hC0 (by linarith) _
        _ ≤ (2 * C) ^ ((n + 1) * (K + 1)) := pow_le_pow_right₀ h2C hexp
        _ ≤ n.factorial * (2 * C) ^ ((n + 1) * (K + 1)) :=
            le_mul_of_one_le_left (by positivity) hfac
        _ ≤ (n.factorial * (2 * C) ^ (n + 1)) ^ (K + 1) := hpow K
    · obtain ⟨z, hz⟩ := hD (k + i) (by have := i.isLt; omega)
      refine ⟨((k + (i : ℕ)).descFactorial (i : ℕ) : ℤ) * z, ?_⟩
      rw [chud_coeff_iterate_derivative]
      push_cast
      rw [← hz]
      ring

end Ising3D
