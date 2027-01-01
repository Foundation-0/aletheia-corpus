import Ising.Shared.Foundations.Prelude

/-!
# The exponential formula: reduction to a recursion

Formal power series part of Mayer's theorem (`blockEq_exp_formula` in `BlockEqExpFormula.lean`).

* `blockEq_expf_ode_unique`: a solution of the formal linear differential equation `y' = D y`
  over `ℝ⟦X⟧` is determined by its constant coefficient.
* `blockEq_expf_mul_of_rec`: if `A n = Σ_{k ≤ n} (n choose k) B k · W (n-k)` for all `n`, then
  `Σ_n A n Xⁿ/n! = (Σ_n B n Xⁿ/n!) (Σ_n W n Xⁿ/n!)`.
* `blockEq_expf_of_rec`: if `W 0 = 1`, `C 0 = 0` and
  `W (n+1) = Σ_{k ≤ n} (n choose k) C (k+1) W (n-k)` for all `n`, then
  `Σ_n W n Xⁿ/n! = exp(Σ_n C n Xⁿ/n!)`; both sides solve `y' = (Σ_n C n Xⁿ/n!)' y` with
  constant coefficient `1`.
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- Uniqueness for the formal linear differential equation `y' = D y`: two solutions with the same
constant coefficient coincide. -/
theorem blockEq_expf_ode_unique {y z D : ℝ⟦X⟧}
    (hy : PowerSeries.derivative y = D * y) (hz : PowerSeries.derivative z = D * z)
    (h0 : PowerSeries.constantCoeff y = PowerSeries.constantCoeff z) : y = z := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa using h0
    · have e1 := congrArg (PowerSeries.coeff n) hy
      have e2 := congrArg (PowerSeries.coeff n) hz
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e1 e2
      have hsum : ∑ k ∈ Finset.range n.succ, PowerSeries.coeff k D * PowerSeries.coeff (n - k) y =
          ∑ k ∈ Finset.range n.succ, PowerSeries.coeff k D * PowerSeries.coeff (n - k) z := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ih (n - k) (by omega)]
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hne (by rw [e1, e2, hsum])

/-- Reduction of the exponential formula to a recursion: if `W 0 = 1`, `C 0 = 0` and
`W (n+1) = Σ_{k ≤ n} (n choose k) C (k+1) W (n-k)`, then
`Σ_n W n Xⁿ/n! = exp(Σ_n C n Xⁿ/n!)`. -/
theorem blockEq_expf_of_rec (W C : ℕ → ℝ) (hW : W 0 = 1) (hC : C 0 = 0)
    (hrec : ∀ n, W (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (C (k + 1) * W (n - k))) :
    PowerSeries.mk (fun n ↦ W n / n.factorial) =
      (PowerSeries.exp ℝ).subst (PowerSeries.mk fun n ↦ C n / n.factorial) := by
  set Cs : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ C n / n.factorial with hCs
  have hCs0 : PowerSeries.constantCoeff Cs = 0 := by
    simp [hCs, hC]
  have hsub : PowerSeries.HasSubst Cs := PowerSeries.HasSubst.of_constantCoeff_zero' hCs0
  have hz : PowerSeries.derivative ((PowerSeries.exp ℝ).subst Cs : ℝ⟦X⟧) =
      PowerSeries.derivative Cs * ((PowerSeries.exp ℝ).subst Cs : ℝ⟦X⟧) := by
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, mul_comm]
  have hy : PowerSeries.derivative (PowerSeries.mk (fun n ↦ W n / n.factorial) : ℝ⟦X⟧) =
      PowerSeries.derivative Cs * (PowerSeries.mk (fun n ↦ W n / n.factorial) : ℝ⟦X⟧) := by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hrec n]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_eq_mul_div,
      mul_comm ((n : ℝ) + 1) (n.factorial : ℝ), mul_div_mul_right _ _ hn1, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_derivative, hCs, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hch : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h4 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
    rw [← hch]
    field_simp
  have h0 : PowerSeries.constantCoeff (PowerSeries.mk (fun n ↦ W n / n.factorial) : ℝ⟦X⟧) =
      PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst Cs : ℝ⟦X⟧) := by
    have h1 : PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst Cs : ℝ⟦X⟧) = 1 := by
      have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (R := ℝ) (S := ℝ)
        (a := Cs) hCs0 (PowerSeries.exp ℝ)
      simp only [PowerSeries.constantCoeff_exp, map_one] at this
      exact this
    rw [h1]
    simp [hW]
  exact blockEq_expf_ode_unique hy hz h0

/-- Product of exponential generating series: if
`A n = Σ_{k ≤ n} (n choose k) B k · W (n-k)` for all `n`, then
`Σ_n A n Xⁿ/n! = (Σ_n B n Xⁿ/n!) (Σ_n W n Xⁿ/n!)`. -/
theorem blockEq_expf_mul_of_rec (A B W : ℕ → ℝ)
    (hrec : ∀ n, A n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (B k * W (n - k))) :
    PowerSeries.mk (fun n ↦ A n / n.factorial) =
      PowerSeries.mk (fun n ↦ B n / n.factorial) *
        PowerSeries.mk (fun n ↦ W n / n.factorial) := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hrec n, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hch : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  rw [← hch]
  field_simp

end

end Ising3D
