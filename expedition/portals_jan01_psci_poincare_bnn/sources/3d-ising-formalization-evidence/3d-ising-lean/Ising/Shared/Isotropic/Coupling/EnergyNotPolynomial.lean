import Ising.Shared.Isotropic.Coupling.KFormalDefs
import Ising.Shared.Arithmetic.Integrality.GaussSeq

/-!
# `(1 - x²)^M E₀` is never a polynomial
-/

open scoped Polynomial

namespace Ising3D

/-- Iterated forward differences at `y` only depend on the values from `y` onward. -/
theorem fwdDiff_iter_congr_of_ge {G : Type*} [AddCommGroup G] (f g : ℕ → G) (K : ℕ)
    (h : ∀ z : ℕ, K ≤ z → f z = g z) (n y : ℕ) (hy : K ≤ y) :
    (fwdDiff 1)^[n] f y = (fwdDiff 1)^[n] g y := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h _ (hy.trans (Nat.le_add_right _ _))]

/-- Iterated forward differences of an eventually vanishing sequence eventually vanish. -/
theorem fwdDiff_iter_eq_zero_of_ge {G : Type*} [AddCommGroup G] (f : ℕ → G) (K : ℕ)
    (h : ∀ z : ℕ, K ≤ z → f z = 0) (n y : ℕ) (hy : K ≤ y) :
    (fwdDiff 1)^[n] f y = 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [h _ (hy.trans (Nat.le_add_right _ _)), smul_zero]

/-- Iterated forward differences commute with `u ↦ 2 * (u : ℚ)`. -/
theorem fwdDiff_iter_two_mul_cast (u : ℕ → ℤ) (n y : ℕ) :
    (fwdDiff 1)^[n] (fun k ↦ 2 * (u k : ℚ)) y = 2 * (((fwdDiff 1)^[n] u y : ℤ) : ℚ) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hd : fwdDiff 1 (fun k ↦ 2 * (u k : ℚ)) = fun k ↦ 2 * ((fwdDiff 1 u k : ℤ) : ℚ) := by
      funext k
      simp only [fwdDiff]
      push_cast
      ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hd, ih]

/-- If the `m`-th forward difference of `f` vanishes from `K` on and `ℓ ≥ m` is prime, then
`f` is `ℓ`-periodic modulo `ℓ` from `K` on. -/
theorem dvd_sub_of_fwdDiff_iter_eq_zero (f : ℕ → ℤ) (m K : ℕ)
    (hf : ∀ z : ℕ, K ≤ z → (fwdDiff 1)^[m] f z = 0) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hmℓ : m ≤ ℓ) (y : ℕ) (hy : K ≤ y) (t : ℕ) : (ℓ : ℤ) ∣ f (y + t * ℓ) - f y := by
  have hper : ∀ x : ℕ, K ≤ x → (ℓ : ℤ) ∣ f (x + ℓ) - f x := by
    intro x hx
    have key := shift_eq_sum_fwdDiff_iter (1 : ℕ) f ℓ x
    rw [smul_eq_mul, mul_one] at key
    rw [key, Finset.sum_range_succ', Function.iterate_zero_apply, Nat.choose_zero_right,
      one_smul, add_sub_cancel_right]
    refine Finset.dvd_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [nsmul_eq_mul]
    rcases Nat.lt_or_ge (k + 1) ℓ with hlt | hge
    · exact (Int.natCast_dvd_natCast.mpr (hℓ.dvd_choose_self k.succ_ne_zero hlt)).mul_right _
    · have hk1 : k + 1 = (k + 1 - m) + m := by omega
      rw [hk1, Function.iterate_add_apply,
        fwdDiff_iter_eq_zero_of_ge _ K hf _ x hx, mul_zero]
      exact dvd_zero _
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show y + (t + 1) * ℓ = y + t * ℓ + ℓ by ring,
      ← sub_add_sub_cancel _ (f (y + t * ℓ))]
    exact dvd_add (hper _ (hy.trans (Nat.le_add_right _ _))) ih

/-- A Gauss-congruence sequence with `c 1 = 0` whose iterated forward difference eventually
vanishes is eventually zero. -/
theorem eq_zero_of_gauss_of_fwdDiff_iter (c : ℕ → ℤ)
    (hG : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ c (n * p) - c n) (h1 : c 1 = 0)
    (m K : ℕ) (hK : 1 ≤ K) (hc : ∀ z : ℕ, K ≤ z → (fwdDiff 1)^[m] c z = 0) (N : ℕ)
    (hN : K ≤ N) : c N = 0 := by
  obtain ⟨ℓ, hℓle, hℓ⟩ := Nat.exists_infinite_primes (m + K + (c N).natAbs + 1)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (ℓ : ℤ))
  · have e1 := hG ℓ hℓ N
    have e2 := hG ℓ hℓ 1
    have e3 := dvd_sub_of_fwdDiff_iter_eq_zero c m K hc ℓ hℓ (by omega) ℓ (by omega) (N - 1)
    rw [one_mul, h1, sub_zero] at e2
    have hNl : ℓ + (N - 1) * ℓ = N * ℓ := by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [hNl] at e3
    have := dvd_sub (dvd_add e3 e2) e1
    convert this using 1
    ring
  · rw [Int.natAbs_natCast]
    omega

/-- Odd coefficients of `(1 - X²)^M * P` are iterated forward differences of those of `P`. -/
theorem coeff_one_sub_X_sq_pow_mul (P : PowerSeries ℚ) (M k : ℕ) :
    PowerSeries.coeff (2 * (k + M) + 1) ((1 - PowerSeries.X ^ 2) ^ M * P) =
      (fwdDiff 1)^[M] (fun j ↦ PowerSeries.coeff (2 * j + 1) P) k := by
  induction M generalizing k with
  | zero => simp
  | succ M ih =>
    have e1 : PowerSeries.coeff (2 * (k + (M + 1)) + 1) ((1 - PowerSeries.X ^ 2) ^ M * P) =
        (fwdDiff 1)^[M] (fun j ↦ PowerSeries.coeff (2 * j + 1) P) (k + 1) := by
      rw [← ih (k + 1)]
      congr 2
      ring
    have e2 : PowerSeries.coeff (2 * (k + (M + 1)) + 1)
        (PowerSeries.X ^ 2 * ((1 - PowerSeries.X ^ 2) ^ M * P)) =
        (fwdDiff 1)^[M] (fun j ↦ PowerSeries.coeff (2 * j + 1) P) k := by
      rw [show 2 * (k + (M + 1)) + 1 = 2 * (k + M) + 1 + 2 by ring,
        PowerSeries.coeff_X_pow_mul, ih k]
    rw [pow_succ', mul_assoc, sub_mul, one_mul, map_sub, e1, e2,
      Function.iterate_succ_apply']
    rfl

/-- No power of `1 - x²` times the energy series is a polynomial. -/
theorem energySeriesX_mul_ne_polynomial (M : ℕ) (H : ℚ[X]) :
    (1 - PowerSeries.X ^ 2) ^ M * energySeriesX ≠ (H : PowerSeries ℚ) := by
  intro hEq
  obtain ⟨c, hc, -, hc1, hG, hinf⟩ := exists_gauss_seq
  have hvan : ∀ z : ℕ, H.natDegree + 1 ≤ z → (fwdDiff 1)^[M + 1] c z = 0 := by
    intro z hz
    have h0 := coeff_one_sub_X_sq_pow_mul energySeriesX M z
    rw [hEq, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      fwdDiff_iter_congr_of_ge _ (fun k ↦ 2 * ((fwdDiff 1 c k : ℤ) : ℚ)) 1 _ _ _ (by omega),
      fwdDiff_iter_two_mul_cast] at h0
    · rw [Function.iterate_succ_apply]
      exact_mod_cast ((mul_eq_zero.mp h0.symm).resolve_left two_ne_zero)
    · intro k hk
      rw [(coeff_energySeriesX c hc k).1, ite_eq_right (by omega), zero_add]
      simp only [fwdDiff]
      push_cast
      rfl
  obtain ⟨N, hN, hcN⟩ := hinf (H.natDegree + 1)
  exact hcN (eq_zero_of_gauss_of_fwdDiff_iter c hG hc1 (M + 1) (H.natDegree + 1) (by omega)
    hvan N hN)

end Ising3D
