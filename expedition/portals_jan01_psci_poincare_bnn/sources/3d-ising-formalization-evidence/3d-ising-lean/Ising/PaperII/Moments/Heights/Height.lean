import Ising.PaperII.Moments.Heights.BoxDvd
import Ising.PaperII.Moments.Transforms.Dvd

/-!
# Stage ExAE: the polynomial-height theorem, clauses (a) and (b)

Theorem ons:height of `cubic_ising_onsager.tex` (tex 563-570, inventory entry J36, clauses (a)
and (b)): for every `n ≥ 1`, `(1 - y)^n` divides `C_n(y)` in `ℤ[y]`; consequently
`B_n = C_n / (1 - y)^n ∈ ℤ[y]` and `deg B_n ≤ 2n` (ons:Bn-def). The coefficient bounds and the
recovery (clauses (c)-(e)) belong to stage ExAF.

Proof (free-boundary boxes instead of the paper's tori; the statement is the paper's). For every
cube `Λ = [0, L]³` the finite-volume polynomial `C_{Λ,n}(w)`, `w = e^{-2K}`, is divisible by
`(1 - w)^n` (`exAE_boxC_dvd`) and has degree at most `6n`; for every real `K` its value at
`e^{-2K}` tends to `C_n(e^{-4K})` (`exAE_boxC_tendsto`). Hence `(1 - w)^n ∣ C_n(w²)` in `ℚ[w]`
(a limit of polynomials of bounded degree, `exAA_dvd_of_tendsto_rat`), then `(1 - y)^n ∣ C_n(y)`
in `ℚ[y]` (`exAA_dvd_of_comp_sq_rat`) and in `ℤ[y]` (`exAA_one_sub_dvd_of_map_dvd`: the leading
coefficient of `(1 - y)^n` is a unit, tex 3916).

* `exAE_C_dvd`: `(1 - y)^n ∣ C_n` in `ℤ[y]`, `n ≥ 1`;
* `exAE_height_divisibility`: `C_n = (1 - y)^n B_n` and `deg B_n ≤ 2n`, `n ≥ 1`;
* `exAE_B_unique`: `B_n` is the only polynomial with `C_n = (1 - y)^n B_n`;
* `exAE_C_eval`: `C_n(y) = (1 - y)^n B_n(y)` at real `y`.
-/

open Polynomial Filter Topology

set_option autoImplicit false

namespace Ising3D

/-- `(1 - w)^n` divides `C_n(w²)` in `ℚ[w]` for `n ≥ 1`: the limit over cubes of the
finite-volume divisibility. -/
theorem exAE_C_comp_sq_dvd (n : ℕ) (hn : 1 ≤ n) :
    (1 - X : ℚ[X]) ^ n ∣ ((exAE_C n).map (Int.castRingHom ℚ)).comp (X ^ 2) := by
  refine exAA_dvd_of_tendsto_rat atTop n (6 * n)
    (fun L : ℕ ↦ exAE_boxC (box fun _ : Fin 3 ↦ L + 1) n) _
    (fun L ↦ exAE_boxC_natDegree_le _ n)
    (fun L ↦ exAE_boxC_dvd _ (exAE_cube_nonempty L) n hn) ?_
  intro w hw
  obtain ⟨K, rfl⟩ : ∃ K : ℝ, w = Real.exp (-2 * K) :=
    ⟨-Real.log w / 2, by
      rw [show -2 * (-Real.log w / 2) = Real.log w by ring, Real.exp_log hw.1]⟩
  have hsq : Real.exp (-2 * K) ^ 2 = Real.exp (-4 * K) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hval : aeval (Real.exp (-2 * K)) (((exAE_C n).map (Int.castRingHom ℚ)).comp (X ^ 2)) =
      aeval (Real.exp (-4 * K)) (exAE_C n) := by
    rw [aeval_comp, map_pow, aeval_X, hsq, ← algebraMap_int_eq, aeval_map_algebraMap]
  rw [hval]
  exact exAE_boxC_tendsto K n

/-- **Theorem ons:height (a).** For every `n ≥ 1`, `(1 - y)^n` divides `C_n(y)` in `ℤ[y]`. -/
theorem exAE_C_dvd (n : ℕ) (hn : 1 ≤ n) : (1 - X : ℤ[X]) ^ n ∣ exAE_C n :=
  exAA_one_sub_dvd_of_map_dvd n _ (exAA_dvd_of_comp_sq_rat n _ (exAE_C_comp_sq_dvd n hn))

/-- **Theorem ons:height (a), (b)** (tex 563-568, (ons:Bn-def)). For every `n ≥ 1`,
`C_n = (1 - y)^n B_n` in `ℤ[y]` (the division defining `B_n` is exact) and `deg B_n ≤ 2n`. -/
theorem exAE_height_divisibility (n : ℕ) (hn : 1 ≤ n) :
    exAE_C n = (1 - X) ^ n * exAE_B n ∧ (exAE_B n).natDegree ≤ 2 * n := by
  have hmonic : ((X - 1 : ℤ[X]) ^ n).Monic := by
    have h := (monic_X_sub_C (1 : ℤ)).pow n
    rwa [C_1] at h
  have hpow : (1 - X : ℤ[X]) ^ n * (-1) ^ n = (X - 1) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have hdvd : (X - 1 : ℤ[X]) ^ n ∣ exAE_C n := by
    rw [← hpow]
    obtain ⟨c, hc⟩ := exAE_C_dvd n hn
    refine ⟨(-1) ^ n * c, ?_⟩
    have h1 : ((-1 : ℤ[X]) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_pow]
      simp
    rw [hc]
    linear_combination (-(1 - X) ^ n * c) * h1
  have hmod := (modByMonic_eq_zero_iff_dvd hmonic).2 hdvd
  have hdiv := modByMonic_add_div (exAE_C n) ((X - 1 : ℤ[X]) ^ n)
  rw [hmod, zero_add] at hdiv
  have heq : exAE_C n = (1 - X) ^ n * exAE_B n := by
    rw [exAE_B, ← mul_assoc, hpow, hdiv]
  refine ⟨heq, ?_⟩
  by_cases hB : exAE_B n = 0
  · rw [hB, natDegree_zero]
    exact Nat.zero_le _
  · have h1X : (1 - X : ℤ[X]) = -(X - C 1) := by
      rw [C_1]
      ring
    have hd1 : (1 - X : ℤ[X]).natDegree = 1 := by
      rw [h1X, natDegree_neg, natDegree_X_sub_C]
    have hne : (1 - X : ℤ[X]) ≠ 0 := fun h ↦ by
      rw [h, natDegree_zero] at hd1
      exact zero_ne_one hd1
    have hdeg := exAE_C_natDegree_le n
    rw [heq, natDegree_mul (pow_ne_zero n hne) hB, natDegree_pow, hd1] at hdeg
    omega

/-- `B_n` is the only polynomial with `C_n = (1 - y)^n B_n`. -/
theorem exAE_B_unique (n : ℕ) (hn : 1 ≤ n) (P : ℤ[X]) (hP : exAE_C n = (1 - X) ^ n * P) :
    P = exAE_B n := by
  have h1X : (1 - X : ℤ[X]) = -(X - C 1) := by
    rw [C_1]
    ring
  have hne : (1 - X : ℤ[X]) ≠ 0 := by
    rw [h1X, neg_ne_zero]
    exact X_sub_C_ne_zero 1
  have h := (exAE_height_divisibility n hn).1
  rw [hP] at h
  exact mul_left_cancel₀ (pow_ne_zero n hne) h

/-- `C_n(y) = (1 - y)^n B_n(y)` for every real `y`, `n ≥ 1`. -/
theorem exAE_C_eval (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    aeval y (exAE_C n) = (1 - y) ^ n * aeval y (exAE_B n) := by
  conv_lhs => rw [(exAE_height_divisibility n hn).1]
  rw [map_mul, map_pow, map_sub, map_one, aeval_X]

end Ising3D
