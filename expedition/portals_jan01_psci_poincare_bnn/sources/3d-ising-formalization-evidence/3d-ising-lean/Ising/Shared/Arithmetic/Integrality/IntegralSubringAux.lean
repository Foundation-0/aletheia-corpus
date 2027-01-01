import Ising.Shared.Foundations.PressureSeries

/-!
# Subrings of `ℂ` consisting of algebraic integers: auxiliary facts
-/

namespace Ising3D

/-- A nonzero algebraic integer in a subring `A` divides a nonzero rational integer in `A`. -/
theorem exists_mul_eq_intCast_of_isIntegral (A : Subring ℂ) {x : ℂ} (hx : x ∈ A)
    (hint : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    ∃ y ∈ A, ∃ k : ℤ, k ≠ 0 ∧ x * y = (k : ℂ) := by
  have hcoeff : (minpoly ℤ x).coeff 0 ≠ 0 := by
    have hQ : IsIntegral ℚ x := hint.tower_top
    have h1 := minpoly.coeff_zero_ne_zero hQ hx0
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, Polynomial.coeff_map] at h1
    intro h
    exact h1 (by rw [h, map_zero])
  have hmem : Polynomial.aeval x (minpoly ℤ x).divX ∈ A := by
    have := Polynomial.aeval_mem_adjoin_singleton ℤ (x := x) (p := (minpoly ℤ x).divX)
    exact (Algebra.adjoin_le (S := subalgebraOfSubring A) (by simpa using hx)) this
  refine ⟨-Polynomial.aeval x (minpoly ℤ x).divX, A.neg_mem hmem, (minpoly ℤ x).coeff 0,
    hcoeff, ?_⟩
  have h := minpoly.aeval ℤ x
  rw [← Polynomial.divX_mul_X_add (minpoly ℤ x)] at h
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast,
    map_intCast] at h
  linear_combination -h

/-- In a subring of algebraic integers every rational prime lies in a maximal ideal. -/
theorem exists_isMaximal_natCast_mem (A : Subring ℂ) (hA : ∀ x ∈ A, IsIntegral ℤ x) (ℓ : ℕ)
    (hℓ : ℓ.Prime) : ∃ 𝔪 : Ideal A, 𝔪.IsMaximal ∧ (ℓ : A) ∈ 𝔪 := by
  have hne : Ideal.span {(ℓ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have hz : ((u⁻¹ : Aˣ) : A) * (ℓ : A) = 1 := by rw [← hu]; exact u.inv_mul
    have hzC : ((((u⁻¹ : Aˣ) : A) : ℂ)) = algebraMap ℚ ℂ ((ℓ : ℚ)⁻¹) := by
      have h1 := congrArg (fun a : A ↦ (a : ℂ)) hz
      simp only [Subring.coe_mul, Subring.coe_natCast, Subring.coe_one] at h1
      rw [map_inv₀, map_natCast]
      exact eq_inv_of_mul_eq_one_left h1
    have hint : IsIntegral ℤ ((ℓ : ℚ)⁻¹) := by
      have := hA _ (((u⁻¹ : Aˣ) : A)).2
      rw [hzC] at this
      exact isIntegral_algebraMap_iff.mp this
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    have hmul : (ℓ : ℤ) * m = 1 := by
      have : (ℓ : ℚ) * (m : ℚ) = 1 := by
        rw [show ((m : ℚ)) = algebraMap ℤ ℚ m from rfl, hm, mul_inv_cancel₀ hℓ0]
      exact_mod_cast this
    have h2 := hℓ.two_le
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h | h <;> omega
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨𝔪, h𝔪, hle (Ideal.subset_span rfl)⟩

/-- A proper ideal containing the prime `ℓ` contains no integer prime to `ℓ`. -/
theorem intCast_notMem_of_not_dvd (A : Subring ℂ) (𝔪 : Ideal A) (h𝔪 : 𝔪 ≠ ⊤) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓ𝔪 : (ℓ : A) ∈ 𝔪) (k : ℤ) (hk : ¬ (ℓ : ℤ) ∣ k) : (k : A) ∉ 𝔪 := by
  intro hk𝔪
  obtain ⟨u, v, huv⟩ : IsCoprime (ℓ : ℤ) k :=
    (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hℓ)).mpr hk
  apply h𝔪
  rw [Ideal.eq_top_iff_one]
  have h1 : ((u : A) * (ℓ : A) + (v : A) * (k : A)) = 1 := by
    have := congrArg (fun z : ℤ ↦ (z : A)) huv
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using this
  rw [← h1]
  exact 𝔪.add_mem (𝔪.mul_mem_left _ hℓ𝔪) (𝔪.mul_mem_left _ hk𝔪)

end Ising3D
