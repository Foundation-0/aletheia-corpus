import Ising.Shared.DifferentialEquations.Chudnovsky.PadeIter

/-!
# Chudnovsky's theorem over `ℚ`: the theta-calculus

`Ψ_{a,k}(U) / k!` has integer coefficients whenever `T` and `U` do (`T ≠ 0`):
`chud_psi_div_factorial_mem`. The proof goes through the theta-Leibniz rule
`Ψ_{a,k}(V) / k! = Σ_{i+m=k} V^{[i]} T^i τ_m` with `τ_m := Ψ_{a,m}(1) / m!` (`chud_psi_leibniz`,
`chud_psi_leibniz_normalized`), the vanishing `Ψ_{a,k}(T^a) = 0` for `k ≥ 1`
(`chud_psi_pow_self`), the divisibility `(T^a)^{[i]} T^i ∈ T^a ℤ[X]` (`chud_hasseDeriv_pow_mul`)
and the integrality of the `τ_m` (`chud_psi_one_mem`).
-/

open Polynomial

namespace Ising3D

/-- **Theta-Leibniz rule** (unnormalised):
`Ψ_{a,k}(V) = Σ_{i+m=k} C(k,i) V^{(i)} T^i Ψ_{a,m}(1)`. -/
theorem chud_psi_leibniz (T : ℚ[X]) (a k : ℕ) (V : ℚ[X]) :
    chudPsi T a k V = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      (k.choose x.1 : ℚ[X]) * ((⇑derivative)^[x.1] V * T ^ x.1 * chudPsi T a x.2 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [chudPsi_succ, ih, Finset.sum_antidiagonal_choose_succ_mul
      (fun i m ↦ (⇑derivative)^[i] V * T ^ i * chudPsi T a m 1) k, derivative_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hsymm : k.choose x.2 = k.choose x.1 := by
      rw [← hx']
      exact (Nat.choose_symm_add).symm
    have hk : ((a + k : ℕ) : ℚ[X]) = (a : ℚ[X]) + (x.1 : ℚ[X]) + (x.2 : ℚ[X]) := by
      rw [← hx']
      push_cast
      ring
    have hpsi := chudPsi_succ T a x.2 1
    have hpow := chud_mul_derivative_pow T x.1
    rw [Function.iterate_succ_apply', hsymm, hpsi, hk, derivative_mul, derivative_mul,
      derivative_mul, derivative_natCast, pow_succ]
    push_cast
    linear_combination ((k.choose x.1 : ℚ[X]) * (⇑derivative)^[x.1] V * chudPsi T a x.2 1) * hpow

/-- **Theta-Leibniz rule**, normalised:
`Ψ_{a,k}(V) / k! = Σ_{i+m=k} V^{[i]} T^i (Ψ_{a,m}(1) / m!)`. -/
theorem chud_psi_leibniz_normalized (T : ℚ[X]) (a k : ℕ) (V : ℚ[X]) :
    ((k.factorial : ℚ))⁻¹ • chudPsi T a k V = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      hasseDeriv x.1 V * T ^ x.1 * (((x.2.factorial : ℚ))⁻¹ • chudPsi T a x.2 1) := by
  rw [chud_psi_leibniz, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e1 : (k.choose x.1 : ℚ) * x.1.factorial * x.2.factorial = k.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show x.1 ≤ k by omega)
    rw [show k - x.1 = x.2 by omega] at this
    exact_mod_cast this
  have h1 : (x.1.factorial : ℚ) ≠ 0 := by exact_mod_cast x.1.factorial_ne_zero
  have h2 : (x.2.factorial : ℚ) ≠ 0 := by exact_mod_cast x.2.factorial_ne_zero
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hc : (k.choose x.1 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show x.1 ≤ k by omega)).ne'
  have hr : (k.factorial : ℚ)⁻¹ * (k.choose x.1 : ℚ) * x.1.factorial = (x.2.factorial : ℚ)⁻¹ := by
    rw [← e1]
    field_simp
  have hD : (⇑derivative)^[x.1] V = C (x.1.factorial : ℚ) * hasseDeriv x.1 V := by
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_eq_C_mul]
  rw [hD, smul_eq_C_mul, smul_eq_C_mul, ← hr, ← C_eq_natCast]
  simp only [C_mul]
  ring

/-- `Ψ_{a,k}(T^a) = 0` for `k ≥ 1`. -/
theorem chud_psi_pow_self (T : ℚ[X]) (a k : ℕ) : chudPsi T a (k + 1) (T ^ a) = 0 := by
  induction k with
  | zero =>
    rw [chudPsi_succ, chudPsi_zero, chud_mul_derivative_pow]
    push_cast
    ring
  | succ k ih => rw [chudPsi_succ, ih, derivative_zero, mul_zero, mul_zero, sub_zero]

/-- For integral `T`: `(T^a)^{[i]} T^i = T^a ρ` with `ρ` integral. -/
theorem chud_hasseDeriv_pow_mul (T : ℚ[X]) (hT : T ∈ chudIntPoly) (a : ℕ) :
    ∀ i, ∃ ρ ∈ chudIntPoly, hasseDeriv i (T ^ a) * T ^ i = T ^ a * ρ := by
  induction a with
  | zero =>
    intro i
    exact ⟨hasseDeriv i 1 * T ^ i, Subring.mul_mem _
      (chudIntPoly_hasseDeriv_mem i (Subring.one_mem _)) (Subring.pow_mem _ hT i), by simp⟩
  | succ a ih =>
    intro i
    choose ρ hρmem hρ using ih
    have hσ : ∀ q, ∃ σ ∈ chudIntPoly, hasseDeriv q T * T ^ q = T * σ := by
      intro q
      cases q with
      | zero => exact ⟨1, Subring.one_mem _, by simp⟩
      | succ q =>
        exact ⟨hasseDeriv (q + 1) T * T ^ q, Subring.mul_mem _
          (chudIntPoly_hasseDeriv_mem _ hT) (Subring.pow_mem _ hT q), by ring⟩
    choose σ hσmem hσ using hσ
    refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ρ x.1 * σ x.2,
      Subring.sum_mem _ fun x _ ↦ Subring.mul_mem _ (hρmem _) (hσmem _), ?_⟩
    rw [pow_succ, hasseDeriv_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [← hx', pow_add]
    linear_combination (hasseDeriv x.2 T * T ^ x.2) * hρ x.1 + (T ^ a * ρ x.1) * hσ x.2

/-- `τ_k = Ψ_{a,k}(1) / k!` is integral. -/
theorem chud_psi_one_mem (T : ℚ[X]) (hT : T ∈ chudIntPoly) (hT0 : T ≠ 0) (a k : ℕ) :
    ((k.factorial : ℚ))⁻¹ • chudPsi T a k 1 ∈ chudIntPoly := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, chudPsi_zero]
      exact Subring.one_mem _
    | succ k =>
      choose ρ hρmem hρ using chud_hasseDeriv_pow_mul T hT a
      have h0 : (((k + 1).factorial : ℚ))⁻¹ • chudPsi T a (k + 1) (T ^ a) = 0 := by
        rw [chud_psi_pow_self, smul_zero]
      rw [chud_psi_leibniz_normalized, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ'] at h0
      simp only [hasseDeriv_zero, LinearMap.id_coe, id_eq, pow_zero, mul_one, Nat.sub_zero]
        at h0
      have h1 : T ^ a * ((((k + 1).factorial : ℚ))⁻¹ • chudPsi T a (k + 1) 1 +
          ∑ i ∈ Finset.range (k + 1), ρ (i + 1) *
            ((((k + 1 - (i + 1)).factorial : ℚ))⁻¹ • chudPsi T a (k + 1 - (i + 1)) 1)) = 0 := by
        rw [mul_add, Finset.mul_sum, ← h0, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← hρ (i + 1)]
      have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero a hT0)
      rw [eq_neg_of_add_eq_zero_left h2]
      exact Subring.neg_mem _ (Subring.sum_mem _ fun i hi ↦ Subring.mul_mem _ (hρmem (i + 1))
        (ih (k + 1 - (i + 1)) (by omega)))

/-- **Integrality of `Ψ_{a,k}(U) / k!` (A3).** If `T ≠ 0` and `U` are integral then so is
`Ψ_{a,k}(U) / k!`.
Proof: by the normalised theta-Leibniz rule, `Ψ_{a,k}(U) / k! = Σ_{i+m=k} U^{[i]} T^i τ_m` with
`τ_m = Ψ_{a,m}(1) / m!`, and the `τ_m` are integral: applying the rule to `V = T^a`, for which
`Ψ_{a,k}(T^a) = 0` (`k ≥ 1`), and writing `(T^a)^{[i]} T^i = T^a ρ_i` with `ρ_i` integral gives
`T^a (τ_k + Σ_{i ≥ 1} ρ_i τ_{k-i}) = 0`; cancel `T^a` and use strong induction. -/
theorem chud_psi_div_factorial_mem (T : ℚ[X]) (hT : T ∈ chudIntPoly) (hT0 : T ≠ 0) (a k : ℕ)
    (U : ℚ[X]) (hU : U ∈ chudIntPoly) :
    ((k.factorial : ℚ))⁻¹ • chudPsi T a k U ∈ chudIntPoly := by
  rw [chud_psi_leibniz_normalized]
  exact Subring.sum_mem _ fun x _ ↦ Subring.mul_mem _ (Subring.mul_mem _
    (chudIntPoly_hasseDeriv_mem _ hU) (Subring.pow_mem _ hT _)) (chud_psi_one_mem T hT hT0 a _)

end Ising3D
