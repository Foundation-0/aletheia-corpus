import Ising.Shared.Arithmetic.Integrality.GaussCongruence
import Ising.Shared.Analysis.PowerSeries.LogDerivative

/-!
# Every rational annihilator of a nonzero Euler-integral logarithm kills the constants (IP-0)
-/

open scoped Polynomial

namespace Ising3D

/-- A rational power series lies in the image of `ℤ⟦X⟧` iff all its coefficients are integers. -/
theorem mem_range_map_intCast_iff (S : PowerSeries ℚ) :
    S ∈ (PowerSeries.map (Int.castRingHom ℚ)).range ↔
      ∀ n : ℕ, PowerSeries.coeff n S ∈ (Int.castRingHom ℚ).range := by
  constructor
  · rintro ⟨R, rfl⟩ n
    exact ⟨PowerSeries.coeff n R, by simp⟩
  · intro hS
    choose f hf using hS
    exact ⟨PowerSeries.mk f, by ext n; simp [hf]⟩

/-- If `T ∈ ℤ⟦X⟧` has constant term `c` and `T · S` has integer coefficients, then `c ^ m · S_n`
is an integer whenever `n < m`. -/
theorem pow_mul_coeff_mem_of_mul_mem (S : PowerSeries ℚ) (T : PowerSeries ℤ)
    (hTS : PowerSeries.map (Int.castRingHom ℚ) T * S ∈
      (PowerSeries.map (Int.castRingHom ℚ)).range)
    (n m : ℕ) (hnm : n < m) :
    ((PowerSeries.constantCoeff T : ℤ) : ℚ) ^ m * PowerSeries.coeff n S ∈
      (Int.castRingHom ℚ).range := by
  rw [mem_range_map_intCast_iff] at hTS
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hc := hTS n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at hc
    simp only [PowerSeries.coeff_map, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      eq_intCast] at hc
    set c : ℚ := ((PowerSeries.constantCoeff T : ℤ) : ℚ)
    have key : c ^ (m + 1) * PowerSeries.coeff n S =
        c ^ m * (∑ x ∈ Finset.range n, ((PowerSeries.coeff (x + 1) T : ℤ) : ℚ) *
          PowerSeries.coeff (n - (x + 1)) S + c * PowerSeries.coeff n S) -
        ∑ x ∈ Finset.range n, c ^ m * (((PowerSeries.coeff (x + 1) T : ℤ) : ℚ) *
          PowerSeries.coeff (n - (x + 1)) S) := by
      rw [mul_add, Finset.mul_sum]
      ring
    rw [key]
    have hcZ : c ∈ (Int.castRingHom ℚ).range := ⟨_, rfl⟩
    refine sub_mem (mul_mem (pow_mem hcZ _) hc) (Subring.sum_mem _ fun x hx ↦ ?_)
    rw [Finset.mem_range] at hx
    rw [mul_left_comm]
    exact mul_mem ⟨_, rfl⟩ (ih _ (by omega) _ (by omega))

/-- Let `P ∈ t ℚ⟦t⟧` with `exp P ∈ 1 + t ℤ⟦t⟧`. If there is a nonzero integer `c` such that every
coefficient of `P` becomes an integer after multiplication by some power of `c`, then `P = 0`. -/
theorem eq_zero_of_pow_mul_coeff_mem (P : PowerSeries ℚ) (hP0 : PowerSeries.constantCoeff P = 0)
    (E : PowerSeries ℤ) (hE : PowerSeries.constantCoeff E = 1)
    (h : (PowerSeries.exp ℚ).subst P = PowerSeries.map (Int.castRingHom ℚ) E) (c : ℤ)
    (hc : c ≠ 0) (hint : ∀ n : ℕ, ∃ m : ℕ, ∃ z : ℤ, (c : ℚ) ^ m * PowerSeries.coeff n P = z) :
    P = 0 := by
  obtain ⟨a, haE, hXa⟩ := exists_logDerivative P hP0 E hE h
  have hcoeff : ∀ n : ℕ,
      (n : ℚ) * PowerSeries.coeff n P = ((PowerSeries.coeff n a : ℤ) : ℚ) := by
    intro n
    rw [← coeff_X_mul_derivative, hXa, PowerSeries.coeff_map, eq_intCast]
  have ha : ∀ n : ℕ, PowerSeries.coeff n a = 0 := by
    intro n
    obtain ⟨p, hp_ge, hp⟩ :=
      Nat.exists_infinite_primes (c.natAbs + (PowerSeries.coeff n a).natAbs + 1)
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨m, z, hz⟩ := hint (n * p)
    have h1 : c ^ m * PowerSeries.coeff (n * p) a = (n * p : ℕ) * z := by
      have h2 : (c : ℚ) ^ m * ((PowerSeries.coeff (n * p) a : ℤ) : ℚ) =
          ((n * p : ℕ) : ℚ) * z := by
        rw [← hcoeff, ← hz]
        ring
      exact_mod_cast h2
    have h2 : (p : ℤ) ∣ PowerSeries.coeff (n * p) a := by
      have h3 : (p : ℤ) ∣ c ^ m * PowerSeries.coeff (n * p) a := by
        rw [h1]
        exact Dvd.dvd.mul_right (by push_cast; exact dvd_mul_left _ _) _
      rcases hpz.dvd_or_dvd h3 with h4 | h4
      · exact absurd (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hpz.dvd_of_dvd_pow h4)
          (by simp; omega)) hc
      · exact h4
    have h3 := dvd_sub h2 (gauss_congruence E a hE haE p hp n)
    rw [sub_sub_cancel] at h3
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by simp; omega)
  ext n
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hP0
  · have h1 := hcoeff n
    rw [ha, Int.cast_zero, mul_eq_zero] at h1
    simpa [hn.ne'] using h1

/-- **IP-0 over `ℚ`.** Let `0 ≠ P ∈ t ℚ⟦t⟧` with `exp P ∈ 1 + t ℤ⟦t⟧`. If a linear differential
operator `Σ_i q_i(t) (d/dt)^i` with polynomial coefficients annihilates `P`, then `q_0 = 0`. -/
theorem annihilator_coeff_zero_rat (P : PowerSeries ℚ) (hP0 : PowerSeries.constantCoeff P = 0)
    (hP : P ≠ 0) (E : PowerSeries ℤ) (hE : PowerSeries.constantCoeff E = 1)
    (h : (PowerSeries.exp ℚ).subst P = PowerSeries.map (Int.castRingHom ℚ) E)
    (q : ℕ →₀ ℚ[X])
    (hq : (q.sum fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) = 0) :
    q 0 = 0 := by
  classical
  by_contra hq0
  obtain ⟨a, -, hXa⟩ := exists_logDerivative P hP0 E hE h
  -- every derivative of `P` of positive order has integer coefficients
  have hD : ∀ i : ℕ, i ≠ 0 → (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P ∈
      (PowerSeries.map (Int.castRingHom ℚ)).range := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_succ_apply, mem_range_map_intCast_iff]
    intro k
    rw [PowerSeries.coeff_iterate_derivative, ← PowerSeries.coeff_succ_X_mul, hXa,
      PowerSeries.coeff_map]
    exact ⟨((k + 1).ascFactorial j : ℤ) * PowerSeries.coeff (k + j + 1) a, by simp⟩
  -- clear the denominators of all the coefficients `q i`
  obtain ⟨⟨N, hN⟩, hNq⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ℤ) (q.support.biUnion fun i ↦ (q i).coeffs)
  have hNqA : ∀ i : ℕ, (N : PowerSeries ℚ) * (q i : PowerSeries ℚ) ∈
      (PowerSeries.map (Int.castRingHom ℚ)).range := by
    intro i
    rw [mem_range_map_intCast_iff]
    intro j
    rw [PowerSeries.coeff_intCast_mul, Polynomial.coeff_coe]
    by_cases hj : (q i).coeff j = 0
    · exact ⟨0, by simp [hj]⟩
    · have hi : i ∈ q.support := by
        rw [Finsupp.mem_support_iff]
        rintro h0
        simp [h0] at hj
      obtain ⟨z, hz⟩ := hNq _
        (Finset.mem_biUnion.mpr ⟨i, hi, Polynomial.coeff_mem_coeffs hj⟩)
      exact ⟨z, by simpa using hz⟩
  have hsmul : ∀ (c : ℚ[X]) (S : PowerSeries ℚ), c • S = (c : PowerSeries ℚ) * S := by
    intro c S
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply']
    simp
  have hsum : (N : PowerSeries ℚ) * (q 0 : PowerSeries ℚ) * P =
      -∑ i ∈ q.support.erase 0, (N : PowerSeries ℚ) * (q i : PowerSeries ℚ) *
        (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P := by
    rw [Finsupp.sum, ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.mpr hq0)] at hq
    simp only [hsmul, Function.iterate_zero, id] at hq
    have h1 := congrArg ((N : PowerSeries ℚ) * ·) hq
    simp only [mul_add, Finset.mul_sum, mul_zero, ← mul_assoc] at h1
    rw [eq_neg_iff_add_eq_zero]
    exact h1
  have hQ0 : (N : PowerSeries ℚ) * (q 0 : PowerSeries ℚ) * P ∈
      (PowerSeries.map (Int.castRingHom ℚ)).range := by
    rw [hsum]
    exact neg_mem (Subring.sum_mem _ fun i hi ↦
      mul_mem (hNqA i) (hD i (Finset.ne_of_mem_erase hi)))
  obtain ⟨Q, hQ⟩ := hNqA 0
  have hQne : Q ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero, Polynomial.coe_eq_zero_iff] at hQ
    exact hQ.elim (fun h0 ↦ nonZeroDivisors.ne_zero hN
      (by simpa using congrArg PowerSeries.constantCoeff h0)) hq0
  -- factor `Q = X ^ k * T` with `T (0) ≠ 0`; then `T · P` has integer coefficients
  have hT : PowerSeries.constantCoeff (PowerSeries.divXPowOrder Q) ≠ 0 :=
    PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hQne
  have hTP : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.divXPowOrder Q) * P ∈
      (PowerSeries.map (Int.castRingHom ℚ)).range := by
    rw [← hQ, ← PowerSeries.X_pow_order_mul_divXPowOrder (f := Q), map_mul, map_pow,
      PowerSeries.map_X, mul_assoc] at hQ0
    rw [mem_range_map_intCast_iff] at hQ0 ⊢
    intro n
    have h1 := hQ0 (n + Q.order.toNat)
    rwa [PowerSeries.coeff_X_pow_mul] at h1
  refine hP (eq_zero_of_pow_mul_coeff_mem P hP0 E hE h _ hT fun n ↦ ?_)
  obtain ⟨z, hz⟩ := pow_mul_coeff_mem_of_mul_mem P _ hTP n (n + 1) n.lt_succ_self
  exact ⟨n + 1, z, hz.symm⟩

end Ising3D
