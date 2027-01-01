import Ising.Shared.Foundations.Prelude

/-!
# Ramanujan's differential system: formal uniqueness of solutions

Let `θ = X d/dX` on `ℚ⟦X⟧`. For `d ≥ 1` and a power series `ω` with constant coefficient `1`
consider the (scaled, reparametrised) Ramanujan system

`θY₂ = ω (d/12) (Y₂² - Y₄)`, `θY₄ = ω (d/3) (Y₂Y₄ - Y₆)`, `θY₆ = ω (d/2) (Y₂Y₆ - Y₄²)`.

This file proves that a solution with constant coefficients `(1, 1, 1)` is determined by the
coefficient of `X^d` of its first component (`ramSys_unique_aux`).

The proof compares coefficients. The difference `Δ = Y - Z` of two solutions satisfies a linear
system `θΔ = M Δ` with a matrix `M` of power series whose constant term is `d N`,
`N = [[1/6, -1/12, 0], [1/3, 1/3, -1/3], [1/2, -1, 1/2]]`. If `Δ` vanishes below order `n`, the
coefficient of `Xⁿ` gives `(n - d N) δ = 0`; as `det (n - d N) = n² (n - d)`, this forces `δ = 0`
for `n ∉ {0, d}`, and for `n = d` the kernel is spanned by `(1, -10, 21)`, so `δ₂ = 0` forces
`δ = 0` as well.

Also: the operator `θ` multiplies the coefficient of `Xⁿ` by `n` (`ramSys_coeff_theta`), and
commutes with `q ↦ q^d` up to the factor `d` (`ramSys_theta_expand_aux`).
-/

open PowerSeries

namespace Ising3D

/-- The operator `θ = X d/dX` multiplies the coefficient of `Xⁿ` by `n`. -/
theorem ramSys_coeff_theta {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    coeff n (X * derivative f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- If the coefficients of `B` vanish below order `n`, then the coefficient of `Xⁿ` in `A * B`
is `A₀ Bₙ`. -/
theorem ramSys_coeff_mul_of_lt {R : Type*} [CommSemiring R] (A B : PowerSeries R) (n : ℕ)
    (hB : ∀ m < n, coeff m B = 0) :
    coeff n (A * B) = constantCoeff A * coeff n B := by
  rw [coeff_mul, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hj : j < n := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact absurd (by simp_all) hne
      · omega
    rw [hB j hj, mul_zero]
  · intro h
    exact absurd (by simp [Finset.HasAntidiagonal.mem_antidiagonal]) h

/-- Scaling `q ↦ q^d`: `θ (f(q^d)) = d · (θ f)(q^d)` (auxiliary form over any commutative
ring). -/
theorem ramSys_theta_expand_aux {R : Type*} [CommRing R] (d : ℕ) (hd : d ≠ 0)
    (f : PowerSeries R) :
    X * derivative (PowerSeries.expand d hd f) =
      C (d : R) * PowerSeries.expand d hd (X * derivative f) := by
  ext n
  rw [ramSys_coeff_theta, coeff_C_mul, coeff_expand, coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [ramSys_coeff_theta, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
    push_cast
    ring
  · simp

/-- The linear algebra behind uniqueness: for `n ≥ 1` and `d ≥ 1`, a vector `(a, b, c)` with
`(n - d N)(a, b, c)ᵗ = 0` vanishes as soon as `n ≠ d` or `a = 0`. -/
theorem ramSys_kernel (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (a b c : ℚ)
    (h2 : (n : ℚ) * a = (d : ℚ) / 12 * (2 * a - b))
    (h4 : (n : ℚ) * b = (d : ℚ) / 3 * (a + b - c))
    (h6 : (n : ℚ) * c = (d : ℚ) / 2 * (a + c - 2 * b))
    (h : n ≠ d ∨ a = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  have ha : a = 0 := by
    rcases h with h | h
    · have hnd : (n : ℚ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      have hdet : (n : ℚ) ^ 2 * ((n : ℚ) - d) * a = 0 := by
        linear_combination ((n : ℚ) ^ 2 - 5 * d / 6 * n - (d : ℚ) ^ 2 / 6) * h2
          - (d : ℚ) / 12 * (n - d / 2) * h4 + (d : ℚ) ^ 2 / 36 * h6
      simpa [hn0, hnd] using hdet
    · exact h
  have hb : b = 0 := by
    have : (d : ℚ) / 12 * b = 0 := by rw [ha] at h2; linear_combination h2
    simpa [hd0] using this
  have hc : c = 0 := by
    have : (d : ℚ) / 3 * c = 0 := by rw [ha, hb] at h4; linear_combination h4
    simpa [hd0] using this
  exact ⟨ha, hb, hc⟩

/-- Coefficientwise form of uniqueness: the differences of two solutions of the scaled system
with constant coefficients `(1, 1, 1)` and equal `X^d`-coefficients of the first components
have vanishing coefficients. -/
theorem ramSys_unique_coeff (d : ℕ) (hd : 1 ≤ d) (ω : PowerSeries ℚ)
    (hω : constantCoeff ω = 1) (Y2 Y4 Y6 Z2 Z4 Z6 : PowerSeries ℚ)
    (hY0 : constantCoeff Y2 = 1 ∧ constantCoeff Y4 = 1 ∧ constantCoeff Y6 = 1)
    (hZ0 : constantCoeff Z2 = 1 ∧ constantCoeff Z4 = 1 ∧ constantCoeff Z6 = 1)
    (hY2 : X * derivative Y2 = ω * C ((d : ℚ) / 12) * (Y2 ^ 2 - Y4))
    (hY4 : X * derivative Y4 = ω * C ((d : ℚ) / 3) * (Y2 * Y4 - Y6))
    (hY6 : X * derivative Y6 = ω * C ((d : ℚ) / 2) * (Y2 * Y6 - Y4 ^ 2))
    (hZ2 : X * derivative Z2 = ω * C ((d : ℚ) / 12) * (Z2 ^ 2 - Z4))
    (hZ4 : X * derivative Z4 = ω * C ((d : ℚ) / 3) * (Z2 * Z4 - Z6))
    (hZ6 : X * derivative Z6 = ω * C ((d : ℚ) / 2) * (Z2 * Z6 - Z4 ^ 2))
    (hd2 : coeff d Y2 = coeff d Z2) (n : ℕ) :
    coeff n (Y2 - Z2) = 0 ∧ coeff n (Y4 - Z4) = 0 ∧ coeff n (Y6 - Z6) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hY0, hZ0]
    have e2 : X * derivative (Y2 - Z2) =
        ω * C ((d : ℚ) / 12) * (Y2 + Z2) * (Y2 - Z2) + -(ω * C ((d : ℚ) / 12)) * (Y4 - Z4) := by
      rw [map_sub, mul_sub, hY2, hZ2]
      ring
    have e4 : X * derivative (Y4 - Z4) =
        ω * C ((d : ℚ) / 3) * Z4 * (Y2 - Z2) + ω * C ((d : ℚ) / 3) * Y2 * (Y4 - Z4)
          + -(ω * C ((d : ℚ) / 3)) * (Y6 - Z6) := by
      rw [map_sub, mul_sub, hY4, hZ4]
      ring
    have e6 : X * derivative (Y6 - Z6) =
        ω * C ((d : ℚ) / 2) * Z6 * (Y2 - Z2) + -(ω * C ((d : ℚ) / 2) * (Y4 + Z4)) * (Y4 - Z4)
          + ω * C ((d : ℚ) / 2) * Y2 * (Y6 - Z6) := by
      rw [map_sub, mul_sub, hY6, hZ6]
      ring
    have v2 : ∀ m < n, coeff m (Y2 - Z2) = 0 := fun m hm ↦ (ih m hm).1
    have v4 : ∀ m < n, coeff m (Y4 - Z4) = 0 := fun m hm ↦ (ih m hm).2.1
    have v6 : ∀ m < n, coeff m (Y6 - Z6) = 0 := fun m hm ↦ (ih m hm).2.2
    have c2 := congrArg (coeff n) e2
    have c4 := congrArg (coeff n) e4
    have c6 := congrArg (coeff n) e6
    rw [ramSys_coeff_theta, map_add, ramSys_coeff_mul_of_lt _ _ n v2,
      ramSys_coeff_mul_of_lt _ _ n v4] at c2
    rw [ramSys_coeff_theta, map_add, map_add, ramSys_coeff_mul_of_lt _ _ n v2,
      ramSys_coeff_mul_of_lt _ _ n v4, ramSys_coeff_mul_of_lt _ _ n v6] at c4 c6
    simp only [map_mul, map_add, map_neg, hω, hY0.1, hY0.2.1, hZ0.1, hZ0.2.1, hZ0.2.2,
      constantCoeff_C] at c2 c4 c6
    refine ramSys_kernel n d hn hd _ _ _ ?_ ?_ ?_ ?_
    · linear_combination c2
    · linear_combination c4
    · linear_combination c6
    · by_cases hnd : n = d
      · right
        rw [hnd, map_sub, hd2, sub_self]
      · exact Or.inl hnd

/-- Uniqueness for the scaled Ramanujan system (auxiliary name; the headline statement is
`ramSys_unique`): two solutions with constant coefficients `(1, 1, 1)` and the same coefficient
of `X^d` in the first component coincide. -/
theorem ramSys_unique_aux (d : ℕ) (hd : 1 ≤ d) (ω : PowerSeries ℚ) (hω : constantCoeff ω = 1)
    (Y2 Y4 Y6 Z2 Z4 Z6 : PowerSeries ℚ)
    (hY0 : constantCoeff Y2 = 1 ∧ constantCoeff Y4 = 1 ∧ constantCoeff Y6 = 1)
    (hZ0 : constantCoeff Z2 = 1 ∧ constantCoeff Z4 = 1 ∧ constantCoeff Z6 = 1)
    (hY2 : X * derivative Y2 = ω * C ((d : ℚ) / 12) * (Y2 ^ 2 - Y4))
    (hY4 : X * derivative Y4 = ω * C ((d : ℚ) / 3) * (Y2 * Y4 - Y6))
    (hY6 : X * derivative Y6 = ω * C ((d : ℚ) / 2) * (Y2 * Y6 - Y4 ^ 2))
    (hZ2 : X * derivative Z2 = ω * C ((d : ℚ) / 12) * (Z2 ^ 2 - Z4))
    (hZ4 : X * derivative Z4 = ω * C ((d : ℚ) / 3) * (Z2 * Z4 - Z6))
    (hZ6 : X * derivative Z6 = ω * C ((d : ℚ) / 2) * (Z2 * Z6 - Z4 ^ 2))
    (hd2 : coeff d Y2 = coeff d Z2) : Y2 = Z2 ∧ Y4 = Z4 ∧ Y6 = Z6 := by
  have h := ramSys_unique_coeff d hd ω hω Y2 Y4 Y6 Z2 Z4 Z6 hY0 hZ0 hY2 hY4 hY6 hZ2 hZ4 hZ6 hd2
  refine ⟨?_, ?_, ?_⟩
  · ext n
    exact sub_eq_zero.mp (by simpa using (h n).1)
  · ext n
    exact sub_eq_zero.mp (by simpa using (h n).2.1)
  · ext n
    exact sub_eq_zero.mp (by simpa using (h n).2.2)

end Ising3D
