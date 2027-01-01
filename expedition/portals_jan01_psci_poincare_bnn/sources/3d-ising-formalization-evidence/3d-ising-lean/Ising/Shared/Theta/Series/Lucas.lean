import Ising.Shared.Theta.Series.Definitions
import Ising.Shared.Theta.Series.LucasRep

/-!
# Stage A6: Lucas extraction

Stage A6 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`): for `j < d = 2ⁿ`
the series `q^j ∂^{[j]}Θ` is the combination `Σ_r binom(e_r, j) θ_{n,r}` of the thetas of level
`n` (`thetaTower_lucas`), and conversely `θ_{n,r} = Σ_{j < d} binom(j, e_r mod d) q^j ∂^{[j]}Θ`
(`thetaTower_lucas_inv`), where `e_r = (r² - 1)/8`.

Both identities are compared coefficientwise. The coefficient of `q^e` in `q^j ∂^{[j]}Θ` is
`binom(e, j)` times that of `Θ` (`thetaTowerLucas_coeff`), which is `1` iff `8e + 1 = m²`; then
`e = e_m`. The ingredients are

* Lucas' theorem modulo two in the form `binom(a + 2ⁿ, j) ≡ binom(a, j)` for `j < 2ⁿ`
  (`thetaTowerLucas_choose_add`, by Vandermonde's identity), so that `binom(a, j)` modulo two
  depends only on `a mod 2ⁿ` (`thetaTowerLucas_choose_mod`);
* the residue lemma `m ≡ ±r (mod 4d) ⟺ e_m ≡ e_r (mod d)` and the uniqueness of the
  representative of `±m` in `R_n` (`ThetaTowerLucasRep.lean`);
* the Pascal matrix is an involution modulo two:
  `Σ_j binom(j, i) binom(a, j) ≡ [i = a]` (`thetaTowerLucas_pascal`, the coefficient of `Xⁱ` in
  `(1 + (1 + X))^a = X^a`).
-/

open PowerSeries

namespace Ising3D

/-- The coefficient of `q^e` in `q^j ∂^{[j]}Θ` is `binom(e, j)` times the coefficient of `q^e`
in `Θ`. -/
theorem thetaTowerLucas_coeff (j e : ℕ) :
    coeff e (X ^ j * hasseObsDeriv j thetaTowerJacobi) =
      ((e.choose j : ℕ) : ZMod 2) * coeff e thetaTowerJacobi := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [hasseObs_coeff_deriv, Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- **Lucas' theorem modulo two**, one step: `binom(a + 2ⁿ, j) ≡ binom(a, j) (mod 2)` for
`j < 2ⁿ` (Vandermonde's identity; `binom(2ⁿ, k)` is even for `0 < k < 2ⁿ`). -/
theorem thetaTowerLucas_choose_add (n a j : ℕ) (hj : j < 2 ^ n) :
    (((a + 2 ^ n).choose j : ℕ) : ZMod 2) = ((a.choose j : ℕ) : ZMod 2) := by
  rw [Nat.add_choose_eq, Nat.cast_sum, Finset.sum_eq_single (j, 0)]
  · rw [Nat.choose_zero_right, mul_one]
  · rintro ⟨i, k⟩ hik hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hik
    have hk : k ≠ 0 := by
      rintro rfl
      exact hne (by rw [show i = j from hik])
    have h2 : 2 ∣ (2 ^ n).choose k :=
      Nat.prime_two.dvd_choose_pow hk (by have : i + k = j := hik; omega)
    rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ 2).mpr h2, mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero j)) h

/-- **Lucas' theorem modulo two**: for `j < 2ⁿ`, `binom(a, j)` modulo two depends only on
`a mod 2ⁿ`. -/
theorem thetaTowerLucas_choose_mod (n a j : ℕ) (hj : j < 2 ^ n) :
    ((a.choose j : ℕ) : ZMod 2) = (((a % 2 ^ n).choose j : ℕ) : ZMod 2) := by
  have key : ∀ k b : ℕ,
      (((b + k * 2 ^ n).choose j : ℕ) : ZMod 2) = ((b.choose j : ℕ) : ZMod 2) := by
    intro k
    induction k with
    | zero =>
      intro b
      rw [zero_mul, add_zero]
    | succ k ih =>
      intro b
      rw [add_mul, one_mul, ← add_assoc, thetaTowerLucas_choose_add n _ j hj, ih]
  conv_lhs => rw [← Nat.mod_add_div a (2 ^ n), mul_comm (2 ^ n)]
  exact key _ _

/-- **The Pascal matrix is an involution modulo two**: for `a < d`,
`Σ_{j < d} binom(j, i) binom(a, j) ≡ [i = a] (mod 2)`; the sum is the coefficient of `Xⁱ` in
`(1 + (1 + X))^a = X^a` over `F₂`. -/
theorem thetaTowerLucas_pascal (d a i : ℕ) (ha : a < d) :
    ∑ j ∈ Finset.range d, ((j.choose i : ℕ) : ZMod 2) * ((a.choose j : ℕ) : ZMod 2) =
      if i = a then 1 else 0 := by
  have h1 : ∑ j ∈ Finset.range (a + 1),
        ((j.choose i : ℕ) : ZMod 2) * ((a.choose j : ℕ) : ZMod 2) =
      ∑ j ∈ Finset.range d, ((j.choose i : ℕ) : ZMod 2) * ((a.choose j : ℕ) : ZMod 2) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (show a < j by omega), Nat.cast_zero, mul_zero]
  have hX : (Polynomial.X : Polynomial (ZMod 2)) = (1 + Polynomial.X) + 1 := by
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero
    linear_combination -h2
  have h3 : ((Polynomial.X : Polynomial (ZMod 2)) ^ a).coeff i =
      ∑ j ∈ Finset.range (a + 1),
        ((j.choose i : ℕ) : ZMod 2) * ((a.choose j : ℕ) : ZMod 2) := by
    conv_lhs => rw [hX, add_pow]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_one_add_X_pow]
  rw [← h1, ← h3, Polynomial.coeff_X_pow]

open Classical in
/-- The coefficients of `θ_{n,r}`, with the residue condition as a divisibility in `ℤ`. -/
theorem thetaTowerLucas_levelTheta_coeff (n r e : ℕ) :
    coeff e (thetaTowerLevelTheta n r) =
      if ∃ m : ℕ, m ^ 2 = 8 * e + 1 ∧
          (((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) - r ∨ ((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) + r)
        then 1 else 0 := by
  rw [thetaTowerLevelTheta, thetaTowerTheta, coeff_mk]
  simp only [thetaTowerLucas_zmod_iff]

/-- A natural number is determined by its square: the `m` with `m² = 8e + 1` is unique. -/
theorem thetaTowerLucas_exists_iff {m e : ℕ} (hm : m ^ 2 = 8 * e + 1) (P : ℕ → Prop) :
    (∃ m' : ℕ, m' ^ 2 = 8 * e + 1 ∧ P m') ↔ P m := by
  constructor
  · rintro ⟨m', hm', hP⟩
    have h : m' = m := Nat.pow_left_injective two_ne_zero (hm'.trans hm.symm)
    rwa [h] at hP
  · exact fun hP ↦ ⟨m, hm, hP⟩

/-- (Q5) **Lucas extraction**: for `j < d`,
`q^j ∂^{[j]}Θ = Σ_r binom((r²-1)/8, j) θ_{n,r}`. -/
theorem thetaTower_lucas (n j : ℕ) (hj : j < 2 ^ n) :
    X ^ j * hasseObsDeriv j thetaTowerJacobi =
      ∑ r ∈ thetaTowerOdd n, ((((r ^ 2 - 1) / 8).choose j : ℕ) : ZMod 2) •
        thetaTowerLevelTheta n r := by
  classical
  ext e
  rw [thetaTowerLucas_coeff, map_sum]
  simp only [coeff_smul, smul_eq_mul, thetaTowerLucas_levelTheta_coeff]
  rw [thetaTowerJacobi, coeff_mk]
  by_cases h : ∃ m : ℕ, m ^ 2 = 8 * e + 1
  · obtain ⟨m, hm⟩ := h
    have hmo : Odd m := thetaTowerLucas_odd_of_sq hm
    have hex : (∃ m : ℕ, m ^ 2 = 8 * e + 1) := ⟨m, hm⟩
    simp only [hex, ↓reduceIte, mul_one]
    rw [Finset.sum_congr rfl (g := fun r ↦
      if r = thetaTowerRep n m then ((e.choose j : ℕ) : ZMod 2) else 0)]
    · rw [Finset.sum_ite_eq']
      simp only [thetaTowerLucas_rep_mem n m hmo, ↓reduceIte]
    · intro r hr
      have hiff := (thetaTowerLucas_exists_iff hm fun m' ↦
        (((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m' : ℤ) - r ∨ ((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m' : ℤ) + r)).trans
        (thetaTowerLucas_rep_iff n m r hr)
      by_cases hrr : r = thetaTowerRep n m
      · have hres := (thetaTowerLucas_residue n m r e (thetaTowerLucas_odd_of_mem hr) hm).mp
          ((thetaTowerLucas_rep_iff n m r hr).mpr hrr)
        subst hrr
        simp only [hiff.mpr rfl, ↓reduceIte, mul_one]
        rw [thetaTowerLucas_choose_mod n _ j hj, ← hres, ← thetaTowerLucas_choose_mod n _ j hj]
      · simp only [mt hiff.mp hrr, hrr, ↓reduceIte, mul_zero]
  · have hne : ∀ r : ℕ, ¬ ∃ m : ℕ, m ^ 2 = 8 * e + 1 ∧
        (((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) - r ∨ ((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) + r) :=
      fun r ⟨m, hm, _⟩ ↦ h ⟨m, hm⟩
    simp only [h, hne, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- (Q5') **Inversion** (the Pascal matrix is an involution modulo two):
`θ_{n,r} = Σ_{j < d} binom(j, e_r mod d) q^j ∂^{[j]}Θ`, `e_r = (r²-1)/8`. -/
theorem thetaTower_lucas_inv (n r : ℕ) (hr : r ∈ thetaTowerOdd n) :
    thetaTowerLevelTheta n r =
      ∑ j ∈ Finset.range (2 ^ n), ((j.choose (((r ^ 2 - 1) / 8) % 2 ^ n) : ℕ) : ZMod 2) •
        (X ^ j * hasseObsDeriv j thetaTowerJacobi) := by
  classical
  ext e
  rw [map_sum, thetaTowerLucas_levelTheta_coeff]
  simp only [coeff_smul, smul_eq_mul, thetaTowerLucas_coeff]
  rw [thetaTowerJacobi]
  simp only [coeff_mk]
  by_cases h : ∃ m : ℕ, m ^ 2 = 8 * e + 1
  · obtain ⟨m, hm⟩ := h
    have hex : (∃ m : ℕ, m ^ 2 = 8 * e + 1) := ⟨m, hm⟩
    simp only [hex, ↓reduceIte, mul_one]
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [thetaTowerLucas_choose_mod n e j (Finset.mem_range.mp hj)],
      thetaTowerLucas_pascal _ _ _ (Nat.mod_lt _ (by positivity))]
    refine if_congr ?_ rfl rfl
    rw [thetaTowerLucas_exists_iff hm fun m' ↦
      (((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m' : ℤ) - r ∨ ((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m' : ℤ) + r),
      thetaTowerLucas_residue n m r e (thetaTowerLucas_odd_of_mem hr) hm, eq_comm]
  · have hne : ¬ ∃ m : ℕ, m ^ 2 = 8 * e + 1 ∧
        (((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) - r ∨ ((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) + r) :=
      fun ⟨m, hm, _⟩ ↦ h ⟨m, hm⟩
    simp only [h, hne, ↓reduceIte, mul_zero, Finset.sum_const_zero]

end Ising3D
