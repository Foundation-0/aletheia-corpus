import Ising.Shared.Theta.Series.EtaLattice

/-!
# Stages A2-A3: Jacobi's identity and the level-three eta identity modulo two

Stages A2 and A3 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`), over `F₂`.

* `modTwo_jacobi` (A2): `E(q)³ = Θ(q)`. The triple product `thetaTower_jtp` with
  `(b, c) = (2, 1)` gives `Θ = E⁴ ∏_{m odd} (1 - q^m)` (`modTwoJacobi_theta_eq`), and
  `E = E² ∏_{m odd} (1 - q^m)` (`modTwoJacobi_eta_split`).
* `modTwoJacobi_eta_coeff`: the pentagonal number theorem modulo two, in the form "the
  coefficient of `q^M` in `E` is `1` iff `24M + 1` is a square" (the triple product with
  `(b, c) = (3, 1)` is `E(q²) = E(q)²`).
* `modTwoJacobi_dissection`: the three-dissection `E(q)³ = E(q³) + q E(q⁹)³`, by comparing
  coefficients: the `n` with `n² = 8N + 1` prime to `3` give `E(q³)`, the others `q Θ(q⁹)`.
* `modTwo_eta_identity` (A3): `E(q)³ E(q³)³ = E(q)¹² + q E(q³)¹²`. With `a = E(q)`,
  `b = E(q³)`, `c = E(q⁹)` the dissection `a³ = b + q c³` and Frobenius give
  `a³b³ + a¹² + q b¹² = q (b³c³ + b¹² + q³ c¹²)`, that is, the defect
  `F(q) = a³b³ + a¹² + q b¹²` satisfies `F(q) = q F(q³)`, which forces `F = 0`
  (`modTwoJacobi_eq_zero_of_fixed`). This replaces the involution on pairs of odd numbers of the
  source by a contraction argument.
-/

open PowerSeries

namespace Ising3D

/-- `E(q)^{2^j} = ∏_n (1 - q^{2^j n})` over `F₂`. -/
theorem modTwoJacobi_eta_pow (j : ℕ) :
    modTwoEta ^ 2 ^ j = thetaTowerProd (fun m ↦ if m % 2 ^ j = 0 then 1 else 0) := by
  rw [modTwoEta, thetaTowerLattice_frobenius_pow]

/-- `E(q)` is not zero. -/
theorem modTwoJacobi_eta_ne_zero : modTwoEta ≠ 0 := by
  intro h
  have h1 := thetaTowerProd_constantCoeff (R := ZMod 2) (fun _ ↦ 1)
  rw [← modTwoEta, h, map_zero] at h1
  exact zero_ne_one h1

open Classical in
/-- The coefficients of `Θ`. -/
theorem modTwoJacobi_theta_coeff (e : ℕ) :
    coeff e thetaTowerJacobi = if ∃ n : ℕ, n ^ 2 = 8 * e + 1 then 1 else 0 := by
  rw [thetaTowerJacobi, coeff_mk]

/-- `Θ = E⁴ ∏_{m odd} (1 - q^m)`: the triple product with `(b, c) = (2, 1)`. -/
theorem modTwoJacobi_theta_eq : thetaTowerJacobi =
    modTwoEta ^ 4 * thetaTowerProd (fun m ↦ if m % 2 = 1 then 1 else 0) := by
  have h := thetaTowerLattice_jtp 1 2 1 one_pos one_pos (by norm_num)
  have h4 : modTwoEta ^ 4 =
      thetaTowerProd (fun m ↦ if m % (2 * (1 * 2)) = 0 then 1 else 0) :=
    modTwoJacobi_eta_pow 2
  have hf : (fun m : ℕ ↦ (if m % (2 * (1 * 2)) = 1 * 2 + 1 * 1 then 1 else 0) +
      (if m % (2 * (1 * 2)) = 1 * 2 - 1 * 1 then 1 else 0)) =
      fun m ↦ if m % 2 = 1 then 1 else 0 := by
    funext m
    split_ifs <;> omega
  rw [hf, ← h4] at h
  rw [← h]
  ext e
  rw [modTwoJacobi_theta_coeff, coeff_mk]
  refine thetaTowerLattice_ite_congr _ _ ?_
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, by omega, ?_⟩
    obtain ⟨s, rfl⟩ := thetaTowerLattice_odd_of_sq hm
    rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inl ⟨t, by push_cast; ring⟩
    · exact Or.inr ⟨t + 1, by push_cast; ring⟩
  · rintro ⟨m, hm, -⟩
    exact ⟨m, by omega⟩

/-- `E = E² ∏_{m odd} (1 - q^m)`. -/
theorem modTwoJacobi_eta_split :
    thetaTowerProd (fun m ↦ if m % 2 = 1 then 1 else 0) * modTwoEta ^ 2 = modTwoEta := by
  have h2 : modTwoEta ^ 2 = thetaTowerProd (fun m ↦ if m % 2 = 0 then 1 else 0) := by
    have := (thetaTowerProd_frobenius (fun _ ↦ 1)).symm
    exact this
  rw [h2, thetaTowerProd_mul, modTwoEta]
  congr 1
  funext m
  simp only [Pi.add_apply]
  split_ifs <;> omega

/-- (Q1) **Jacobi's identity modulo two**: `E(q)³ = Θ(q)`. -/
theorem modTwo_jacobi : modTwoEta ^ 3 = thetaTowerJacobi := by
  have h2 : modTwoEta ^ 2 ≠ 0 := pow_ne_zero 2 modTwoJacobi_eta_ne_zero
  refine mul_right_cancel₀ h2 ?_
  rw [modTwoJacobi_theta_eq, mul_assoc, modTwoJacobi_eta_split]
  ring

open Classical in
/-- **Pentagonal number theorem modulo two**: the coefficient of `q^M` in `E(q)` is `1` iff
`24M + 1` is a square (the triple product with `(b, c) = (3, 1)` is `E(q²) = E(q)²`). -/
theorem modTwoJacobi_eta_coeff (M : ℕ) :
    coeff M modTwoEta = if ∃ m : ℕ, m ^ 2 = 24 * M + 1 then 1 else 0 := by
  have h := thetaTowerLattice_jtp 1 3 1 one_pos one_pos (by norm_num)
  have h2 : modTwoEta ^ 2 = thetaTowerProd (fun m ↦ if m % 2 = 0 then 1 else 0) := by
    have := (thetaTowerProd_frobenius (fun _ ↦ 1)).symm
    exact this
  have hf : (fun m : ℕ ↦ if m % (2 * (1 * 3)) = 0 then 1 else 0) +
      (fun m : ℕ ↦ (if m % (2 * (1 * 3)) = 1 * 3 + 1 * 1 then 1 else 0) +
        (if m % (2 * (1 * 3)) = 1 * 3 - 1 * 1 then 1 else 0)) =
      fun m ↦ if m % 2 = 0 then 1 else 0 := by
    funext m
    simp only [Pi.add_apply]
    split_ifs <;> omega
  rw [thetaTowerProd_mul, hf, ← h2] at h
  rw [← bulkModTwo_coeff_two_mul_sq, ← h, coeff_mk]
  refine thetaTowerLattice_ite_congr _ _ ?_
  constructor
  · rintro ⟨m, hm, -⟩
    exact ⟨m, by omega⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, by omega, ?_⟩
    have h3 : m % 3 ≠ 0 := by
      intro h3
      obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
      have : (3 * t) ^ 2 = 9 * t ^ 2 := by ring
      omega
    have h2 : m % 2 = 1 := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have : (t + t) ^ 2 = 4 * t ^ 2 := by ring
        omega
      · omega
    have h6 : m % 6 = 1 ∨ m % 6 = 5 := by omega
    rcases h6 with h6 | h6
    · exact Or.inl ⟨(m / 6 : ℕ), by push_cast; omega⟩
    · exact Or.inr ⟨(m / 6 : ℕ) + 1, by push_cast; omega⟩

open Classical in
/-- The coefficient of `q^N` in `q Θ(q⁹)` is `1` iff `8N + 1` is nine times a square. -/
theorem modTwoJacobi_shift_coeff (N : ℕ) :
    coeff N (X * expand 3 three_ne_zero (expand 3 three_ne_zero thetaTowerJacobi)) =
      if ∃ n : ℕ, 9 * n ^ 2 = 8 * N + 1 then 1 else 0 := by
  cases N with
  | zero =>
    have h0 : ¬ ∃ n : ℕ, 9 * n ^ 2 = 8 * 0 + 1 := by
      rintro ⟨n, hn⟩
      omega
    rw [coeff_zero_X_mul]
    simp only [h0, ↓reduceIte]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_expand, coeff_expand, modTwoJacobi_theta_coeff]
    by_cases hQ : ∃ n : ℕ, 9 * n ^ 2 = 8 * (k + 1) + 1
    · obtain ⟨n, hn⟩ := hQ
      have h1 : 3 ∣ k := by omega
      have h2 : 3 ∣ k / 3 := by omega
      have h3 : ∃ n : ℕ, n ^ 2 = 8 * (k / 3 / 3) + 1 := ⟨n, by omega⟩
      have h4 : ∃ n : ℕ, 9 * n ^ 2 = 8 * (k + 1) + 1 := ⟨n, hn⟩
      simp only [h1, h2, h3, h4, ↓reduceIte]
    · have h3 : ¬ (3 ∣ k ∧ 3 ∣ k / 3 ∧ ∃ n : ℕ, n ^ 2 = 8 * (k / 3 / 3) + 1) := by
        rintro ⟨h1, h2, n, hn⟩
        exact hQ ⟨n, by omega⟩
      simp only [hQ, ↓reduceIte]
      split_ifs with h1 h2 h4
      · exact absurd ⟨h1, h2, h4⟩ h3
      · rfl
      · rfl
      · rfl

/-- **Three-dissection of `Θ = E³` modulo two**: `E(q)³ = E(q³) + q E(q⁹)³`
(the odd `n` prime to `3` give `E(q³)` by the pentagonal number theorem, those divisible by `3`
give `q Θ(q⁹)`). -/
theorem modTwoJacobi_dissection :
    modTwoEta ^ 3 = expand 3 three_ne_zero modTwoEta +
      X * (expand 3 three_ne_zero (expand 3 three_ne_zero modTwoEta)) ^ 3 := by
  rw [← map_pow, ← map_pow, modTwo_jacobi]
  ext N
  rw [map_add, modTwoJacobi_shift_coeff, modTwoJacobi_theta_coeff, coeff_expand,
    modTwoJacobi_eta_coeff]
  by_cases hP : ∃ n : ℕ, n ^ 2 = 8 * N + 1
  · obtain ⟨n, hn⟩ := hP
    have hP' : ∃ n : ℕ, n ^ 2 = 8 * N + 1 := ⟨n, hn⟩
    by_cases h3 : n % 3 = 0
    · obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
      have ht : (3 * t) ^ 2 = 9 * t ^ 2 := by ring
      have hB : ∃ n : ℕ, 9 * n ^ 2 = 8 * N + 1 := ⟨t, by omega⟩
      have hA : ¬ 3 ∣ N := by omega
      simp only [hP', hB, hA, ↓reduceIte, zero_add]
    · have hsq : n ^ 2 % 3 = 1 := by
        have h12 : n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases h12 with h | h <;> simp [Nat.pow_mod, h]
      have hA : 3 ∣ N := by omega
      have hA' : ∃ m : ℕ, m ^ 2 = 24 * (N / 3) + 1 := ⟨n, by omega⟩
      have hB : ¬ ∃ n : ℕ, 9 * n ^ 2 = 8 * N + 1 := by
        rintro ⟨t, ht⟩
        omega
      simp only [hP', hA, hA', hB, ↓reduceIte, add_zero]
  · have hB : ¬ ∃ n : ℕ, 9 * n ^ 2 = 8 * N + 1 := by
      rintro ⟨t, ht⟩
      exact hP ⟨3 * t, by rw [mul_pow]; omega⟩
    have hA : ¬ (3 ∣ N ∧ ∃ m : ℕ, m ^ 2 = 24 * (N / 3) + 1) := by
      rintro ⟨h3, m, hm⟩
      exact hP ⟨m, by omega⟩
    simp only [hP, hB, ↓reduceIte, add_zero]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hA
    · rfl
    · rfl

/-- A power series `F` with `F(q) = q F(q³)` vanishes. -/
theorem modTwoJacobi_eq_zero_of_fixed (F : (ZMod 2)⟦X⟧)
    (h : F = X * expand 3 three_ne_zero F) : F = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h]
    cases n with
    | zero => rw [coeff_zero_X_mul]
    | succ m =>
      rw [coeff_succ_X_mul, coeff_expand]
      split_ifs with h3
      · exact ih (m / 3) (by omega)
      · rfl

/-- (Q2) **The level-three eta identity modulo two**:
`E(q)³ E(q³)³ = E(q)¹² + q E(q³)¹²`. By the three-dissection `E(q)³ = E(q³) + q E(q⁹)³` the
defect `F` of the identity satisfies `F(q) = q F(q³)`, hence vanishes. -/
theorem modTwo_eta_identity :
    modTwoEta ^ 3 * (expand 3 three_ne_zero modTwoEta) ^ 3 =
      modTwoEta ^ 12 + X * (expand 3 three_ne_zero modTwoEta) ^ 12 := by
  have hchar : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := CharTwo.two_eq_zero
  have hd := modTwoJacobi_dissection
  generalize modTwoEta = a at hd ⊢
  generalize hb : expand 3 three_ne_zero a = b at hd ⊢
  generalize hc : expand 3 three_ne_zero b = c at hd
  have h12 : a ^ 12 = b ^ 4 + X ^ 4 * c ^ 12 := by
    rw [show a ^ 12 = (a ^ 3) ^ 4 by ring, hd]
    linear_combination
      (2 * b ^ 3 * X * c ^ 3 + 3 * b ^ 2 * X ^ 2 * c ^ 6 + 2 * b * X ^ 3 * c ^ 9) * h2
  have hF : a ^ 3 * b ^ 3 + a ^ 12 + X * b ^ 12 =
      X * expand 3 three_ne_zero (a ^ 3 * b ^ 3 + a ^ 12 + X * b ^ 12) := by
    simp only [map_add, map_mul, map_pow, expand_X, hb, hc]
    rw [h12, hd]
    linear_combination b ^ 4 * h2
  have h0 := modTwoJacobi_eq_zero_of_fixed _ hF
  rw [add_assoc] at h0
  exact CharTwo.add_eq_zero.mp h0

end Ising3D
