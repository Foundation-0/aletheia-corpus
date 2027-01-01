import Ising.Shared.Theta.Series.Prod
import Ising.Shared.Theta.Series.LucasRep

/-!
# Stage A7: exponent arithmetic and the residue-class decomposition

Stage A7 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`): the closed forms
of the exponents `A_d`, `S_d`, `μ_d` (`thetaTower_exponents`), and the decomposition
`D⁷ ∏_r K_r^{r²} T_d^{8d} = 1` of the Euler-type product `D` over `F₂` (`thetaTower_decomp`).

## Exponent arithmetic

The sums over the odd representatives `r = 2k + 1`, `k < d = 2ⁿ`
(`thetaTowerDecomp_sum_odd`), are evaluated by the polynomial identities
`3 Σ_{k<N} (2k+1)² + N = 4N³` (`thetaTowerDecomp_sum_sq`) and
`30 Σ_{k<N} (2k+1)² (M-1-k)(M-k) = 10M²N(4N²-1) - 30MN²(2N²-1) + 6N(N²-1)(4N²-1)`
(`thetaTowerDecomp_sum_weight`; at `M = N` this is `2N(N²-1)(2N²-3)`), which give
`Σ_r r² = S_d` and `Σ_r r² ((2d-r)²-1)/8 = A_d` together with the exactness of the two
divisions. The number `μ_d` satisfies `μ_1 = 1`, `μ_{2d} = 16 μ_d + 16 d² + 21`
(`thetaTowerDecomp_mu`), hence is an odd integer.

## The decomposition

By the product calculus of `ThetaTowerProd.lean` the left-hand side is the product
`∏ (1 - q^m)^{a(m)}` with `a(m) = 7m² + Σ_r r² [m ≡ ±r (mod 4d)] + 8d · t(m)`. For odd `m`
exactly one `r ∈ R_n` contributes, namely `ρ(m)`, and `ρ(m)² + 8d (m² - ρ(m)²)/(8d) = m²`;
for even `m` nothing is added (`thetaTowerDecomp_exponent`). Finally
`D⁷ ∏_{m odd} (1 - q^m)^{m²} = 1`, because the even factors of `D` give `D(q²)⁴ = D⁸`
(`thetaTowerDecomp_odd_part`).
-/

open PowerSeries

namespace Ising3D

/-! ### Exponent arithmetic -/

/-- Sums over the odd representatives `r ∈ R_n` are sums over `r = 2k + 1`, `k < 2ⁿ`. -/
theorem thetaTowerDecomp_sum_odd {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ r ∈ thetaTowerOdd n, f r = ∑ k ∈ Finset.range (2 ^ n), f (2 * k + 1) := by
  have hD : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  refine Finset.sum_nbij' (fun r ↦ r / 2) (fun k ↦ 2 * k + 1) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [thetaTowerOdd, Finset.mem_filter, Finset.mem_range, Nat.odd_iff]
  · intro r hr
    omega
  · intro k hk
    omega
  · intro r hr
    omega
  · intro k hk
    omega
  · intro r hr
    rw [show 2 * (r / 2) + 1 = r by omega]

/-- `3 Σ_{k<N} (2k+1)² + N = 4N³`, that is, `Σ_{k<N} (2k+1)² = N(4N²-1)/3`. -/
theorem thetaTowerDecomp_sum_sq (N : ℕ) :
    3 * ∑ k ∈ Finset.range N, (2 * k + 1) ^ 2 + N = 4 * N ^ 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, show 4 * (N + 1) ^ 3 = 4 * N ^ 3 + 3 * (2 * N + 1) ^ 2 + 1 by ring,
      ← ih]
    ring

/-- `30 Σ_{k<N} (2k+1)² (M-1-k)(M-k) = 10M²N(4N²-1) - 30MN²(2N²-1) + 6N(N²-1)(4N²-1)` for every
integer `M`. -/
theorem thetaTowerDecomp_sum_weight (N : ℕ) (M : ℤ) :
    30 * ∑ k ∈ Finset.range N, ((2 * (k : ℤ) + 1) ^ 2 * ((M - 1 - k) * (M - k))) =
      10 * M ^ 2 * N * (4 * (N : ℤ) ^ 2 - 1) - 30 * M * (N : ℤ) ^ 2 * (2 * (N : ℤ) ^ 2 - 1) +
        6 * N * ((N : ℤ) ^ 2 - 1) * (4 * (N : ℤ) ^ 2 - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `30 Σ_{r ∈ R_n} r² ((2d-r)²-1)/8 = d(d²-1)(2d²-3)` in `ℤ`, `d = 2ⁿ`. -/
theorem thetaTowerDecomp_sum_A_int (n : ℕ) :
    (30 : ℤ) * ((∑ r ∈ thetaTowerOdd n, r ^ 2 * (((2 ^ (n + 1) - r) ^ 2 - 1) / 8) : ℕ) : ℤ) =
      (2 : ℤ) ^ n * (((2 : ℤ) ^ n) ^ 2 - 1) * (2 * ((2 : ℤ) ^ n) ^ 2 - 3) := by
  have hD : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      ((2 * ((2 * k + 1) ^ 2 * (((2 ^ (n + 1) - (2 * k + 1)) ^ 2 - 1) / 8)) : ℕ) : ℤ) =
        (2 * (k : ℤ) + 1) ^ 2 * ((((2 ^ n : ℕ) : ℤ) - 1 - k) * (((2 ^ n : ℕ) : ℤ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ n = k + 1 + j := ⟨2 ^ n - k - 1, by omega⟩
    have h1 : 2 ^ (n + 1) - (2 * k + 1) = 2 * j + 1 := by omega
    have h2 := thetaTowerLucas_sq_odd (2 * j + 1) (odd_two_mul_add_one j)
    rw [h1, hj]
    generalize ((2 * j + 1) ^ 2 - 1) / 8 = c at h2 ⊢
    have h3 : (j : ℤ) * (j + 1) = 2 * c := by
      have h4 := congrArg (Nat.cast : ℕ → ℤ) h2
      push_cast at h4
      linarith
    push_cast
    linear_combination -(2 * (k : ℤ) + 1) ^ 2 * h3
  have h5 : (2 : ℤ) * ((∑ r ∈ thetaTowerOdd n,
      r ^ 2 * (((2 ^ (n + 1) - r) ^ 2 - 1) / 8) : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (2 ^ n),
        ((2 * (k : ℤ) + 1) ^ 2 * ((((2 ^ n : ℕ) : ℤ) - 1 - k) * (((2 ^ n : ℕ) : ℤ) - k))) := by
    rw [thetaTowerDecomp_sum_odd, ← Finset.sum_congr rfl hterm, ← Nat.cast_sum,
      ← Finset.mul_sum]
    push_cast
    ring
  have h6 := thetaTowerDecomp_sum_weight (2 ^ n) ((2 ^ n : ℕ) : ℤ)
  rw [← h5] at h6
  generalize ((∑ r ∈ thetaTowerOdd n, r ^ 2 * (((2 ^ (n + 1) - r) ^ 2 - 1) / 8) : ℕ) : ℤ) = a
    at h6 ⊢
  push_cast at h6
  have h7 : (2 : ℤ) * (30 * a) =
      2 * ((2 : ℤ) ^ n * (((2 : ℤ) ^ n) ^ 2 - 1) * (2 * ((2 : ℤ) ^ n) ^ 2 - 3)) := by
    linear_combination h6
  exact mul_left_cancel₀ two_ne_zero h7

/-- `μ_d` is an odd integer: `56·16ⁿ = 20·4ⁿ + 21 + 15 m` with `m` odd (`m = μ_d`; from
`μ_1 = 1` and `μ_{2d} = 16 μ_d + 16 d² + 21`). -/
theorem thetaTowerDecomp_mu (n : ℕ) :
    ∃ m : ℕ, 56 * 16 ^ n = 20 * 4 ^ n + 21 + 15 * m ∧ Odd m := by
  induction n with
  | zero => exact ⟨1, by norm_num, odd_one⟩
  | succ n ih =>
    obtain ⟨m, hm, hodd⟩ := ih
    refine ⟨16 * m + 16 * 4 ^ n + 21, ?_, ?_⟩
    · rw [pow_succ, pow_succ]
      omega
    · rw [Nat.odd_iff] at hodd ⊢
      omega

/-- Exponent arithmetic: the closed forms are exact and `μ_d` is odd. -/
theorem thetaTower_exponents (n : ℕ) :
    30 * thetaTowerA n = 2 ^ n * (4 ^ n - 1) * (2 * 4 ^ n - 3) ∧
      3 * thetaTowerS n = 2 ^ n * (4 * 4 ^ n - 1) ∧
      15 * thetaTowerMu n = 56 * 16 ^ n - 20 * 4 ^ n - 21 ∧ Odd (thetaTowerMu n) ∧
      ∑ r ∈ thetaTowerOdd n, r ^ 2 = thetaTowerS n ∧
      ∑ r ∈ thetaTowerOdd n, r ^ 2 * (((2 ^ (n + 1) - r) ^ 2 - 1) / 8) = thetaTowerA n ∧
      2 ^ n * thetaTowerMu n + 24 * thetaTowerA n = (4 * 4 ^ n - 3) * thetaTowerS n := by
  have h4 : 4 ^ n = (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h16 : 16 ^ n = (2 ^ n) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hpos : 0 < 2 ^ n := by positivity
  -- the sum of squares
  have hS0 := thetaTowerDecomp_sum_sq (2 ^ n)
  rw [← thetaTowerDecomp_sum_odd n (fun r ↦ r ^ 2)] at hS0
  have hS1 : 2 ^ n * (4 * 4 ^ n - 1) = 3 * ∑ r ∈ thetaTowerOdd n, r ^ 2 := by
    rw [Nat.mul_sub, mul_one, h4, show 2 ^ n * (4 * (2 ^ n) ^ 2) = 4 * (2 ^ n) ^ 3 by ring,
      ← hS0]
    omega
  have hS : thetaTowerS n = ∑ r ∈ thetaTowerOdd n, r ^ 2 := by
    rw [thetaTowerS, hS1, Nat.mul_div_cancel_left _ (by norm_num)]
  -- the weighted sum
  have hA0 := thetaTowerDecomp_sum_A_int n
  have hA1 : 2 ^ n * (4 ^ n - 1) * (2 * 4 ^ n - 3) =
      30 * ∑ r ∈ thetaTowerOdd n, r ^ 2 * (((2 ^ (n + 1) - r) ^ 2 - 1) / 8) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (30 : ℤ) * ((∑ r ∈ thetaTowerOdd 0,
          r ^ 2 * (((2 ^ (0 + 1) - r) ^ 2 - 1) / 8) : ℕ) : ℤ) = 0 := by
        rw [hA0]
        norm_num
      have h1 : 30 * ∑ r ∈ thetaTowerOdd 0, r ^ 2 * (((2 ^ (0 + 1) - r) ^ 2 - 1) / 8) = 0 := by
        exact_mod_cast h0
      rw [h1]
      norm_num
    · have h2 : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      have h3 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ hpos
      have h5 : 3 ≤ 2 * (2 ^ n) ^ 2 := by nlinarith
      rw [h4]
      have h6 : ((2 ^ n * ((2 ^ n) ^ 2 - 1) * (2 * (2 ^ n) ^ 2 - 3) : ℕ) : ℤ) =
          ((30 * ∑ r ∈ thetaTowerOdd n, r ^ 2 * (((2 ^ (n + 1) - r) ^ 2 - 1) / 8) : ℕ) : ℤ) := by
        rw [Nat.cast_mul 30, Nat.cast_ofNat, hA0]
        push_cast [Nat.cast_sub h3, Nat.cast_sub h5]
        ring
      exact_mod_cast h6
  have hA : thetaTowerA n =
      ∑ r ∈ thetaTowerOdd n, r ^ 2 * (((2 ^ (n + 1) - r) ^ 2 - 1) / 8) := by
    rw [thetaTowerA, hA1, Nat.mul_div_cancel_left _ (by norm_num)]
  -- the number `μ_d`
  obtain ⟨m, hm, hodd⟩ := thetaTowerDecomp_mu n
  have hM1 : 56 * 16 ^ n - 20 * 4 ^ n - 21 = 15 * m := by omega
  have hM : thetaTowerMu n = m := by
    rw [thetaTowerMu, hM1, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨by rw [hA, hA1], by rw [hS, hS1], by rw [hM, hM1], by rw [hM]; exact hodd, hS.symm,
    hA.symm, ?_⟩
  -- the relation between the three exponents
  rw [hM, hA, hS]
  have h7 : 3 ≤ 4 * 4 ^ n := by
    have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  generalize (∑ r ∈ thetaTowerOdd n, r ^ 2 * (((2 ^ (n + 1) - r) ^ 2 - 1) / 8)) = a at hA0 ⊢
  generalize (∑ r ∈ thetaTowerOdd n, r ^ 2) = s at hS0 ⊢
  rw [h16, h4] at hm
  rw [h4] at h7 ⊢
  zify [h7]
  zify at hm hS0
  generalize (2 : ℤ) ^ n = d at hA0 hm hS0 ⊢
  have h30 : (30 : ℤ) * (d * m + 24 * a) = 30 * ((4 * d ^ 2 - 3) * s) := by
    linear_combination (-2 * d) * hm + 24 * hA0 + (-10 * (4 * d ^ 2 - 3)) * hS0
  exact mul_left_cancel₀ (by norm_num : (30 : ℤ) ≠ 0) h30

/-! ### The residue-class decomposition -/

/-- The exponent of `1 - q^m` in `∏_r K_r^{r²} T_d^{8d}` is `m²` for odd `m` and `0` for even
`m`: `Σ_r r² [m ≡ ±r (mod 4d)] + 8d (m² - ρ(m)²)/(8d) = ρ(m)² + (m² - ρ(m)²) = m²`. -/
theorem thetaTowerDecomp_exponent (n m : ℕ) :
    (∑ r ∈ thetaTowerOdd n, r ^ 2 *
        (if (m : ZMod (2 ^ (n + 2))) = ((r : ℤ) : ZMod (2 ^ (n + 2))) ∨
          (m : ZMod (2 ^ (n + 2))) = -((r : ℤ) : ZMod (2 ^ (n + 2))) then 1 else 0)) +
      8 * 2 ^ n * (if m % 2 = 1 then (m ^ 2 - thetaTowerRep n m ^ 2) / (8 * 2 ^ n) else 0) =
      if m % 2 = 1 then m ^ 2 else 0 := by
  have hsum : (∑ r ∈ thetaTowerOdd n, r ^ 2 *
      (if (m : ZMod (2 ^ (n + 2))) = ((r : ℤ) : ZMod (2 ^ (n + 2))) ∨
        (m : ZMod (2 ^ (n + 2))) = -((r : ℤ) : ZMod (2 ^ (n + 2))) then 1 else 0)) =
      if thetaTowerRep n m ∈ thetaTowerOdd n then thetaTowerRep n m ^ 2 else 0 := by
    rw [← Finset.sum_ite_eq' (thetaTowerOdd n) (thetaTowerRep n m) (fun r ↦ r ^ 2)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hiff := (thetaTowerLucas_zmod_iff (2 ^ (n + 2)) m r).trans
      (thetaTowerLucas_rep_iff n m r hr)
    by_cases h : r = thetaTowerRep n m
    · simp only [hiff.mpr h, ↓reduceIte, mul_one]
      simp only [h, ↓reduceIte]
    · simp only [mt hiff.mp h, h, ↓reduceIte, mul_zero]
  rw [hsum]
  by_cases hm : m % 2 = 1
  · have hmo : Odd m := Nat.odd_iff.mpr hm
    simp only [hm, thetaTowerLucas_rep_mem n m hmo, ↓reduceIte]
    rw [Nat.mul_div_cancel' (thetaTowerLucas_rep_sq_dvd n m hmo)]
    have := Nat.pow_le_pow_left (thetaTowerLucas_rep_le n m) 2
    omega
  · have hnot : thetaTowerRep n m ∉ thetaTowerOdd n := fun h ↦
      hm ((thetaTowerLucas_rep_mem_iff n m).mp h)
    simp only [hm, hnot, ↓reduceIte, mul_zero, add_zero]

/-- `D ≠ 0`. -/
theorem thetaTowerDecomp_D_ne_zero : modTwoD ≠ 0 := by
  intro h
  have h1 := thetaTowerProd_constantCoeff (R := ZMod 2) (fun n ↦ n ^ 2)
  rw [← modTwoD, h, map_zero] at h1
  exact zero_ne_one h1

/-- `D⁷ ∏_{m odd} (1 - q^m)^{m²} = 1`: the factors of `D` of even index give
`D(q²)⁴ = D⁸` by Frobenius. -/
theorem thetaTowerDecomp_odd_part :
    modTwoD ^ 7 * thetaTowerProd (fun m ↦ if m % 2 = 1 then m ^ 2 else 0) = 1 := by
  have hD8 : modTwoD ^ 8 = thetaTowerProd (fun m ↦ if m % 2 = 0 then m ^ 2 else 0) := by
    have h := thetaTowerProd_frobenius (fun m ↦ 4 * m ^ 2)
    have h4 : (thetaTowerProd (fun m ↦ 4 * m ^ 2) : (ZMod 2)⟦X⟧) = modTwoD ^ 4 := by
      rw [modTwoD, thetaTowerProd_pow]
      congr 1
    rw [h4, ← pow_mul] at h
    rw [show 8 = 4 * 2 by norm_num, ← h]
    congr 1
    funext m
    split_ifs with hm
    · obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
      rw [Nat.mul_div_cancel_left _ two_pos]
      ring
    · rfl
  refine mul_left_cancel₀ thetaTowerDecomp_D_ne_zero ?_
  rw [← mul_assoc, ← pow_succ', hD8, thetaTowerProd_mul, mul_one, modTwoD]
  congr 1
  funext m
  simp only [Pi.add_apply]
  split_ifs <;> omega

/-- (Q6) **Residue-class decomposition**: `D⁷ ∏_r K_r^{r²} T_d^{8d} = 1`. -/
theorem thetaTower_decomp (n : ℕ) :
    modTwoD ^ 7 * (∏ r ∈ thetaTowerOdd n, thetaTowerK n r ^ (r ^ 2)) *
      thetaTowerT n ^ (8 * 2 ^ n) = 1 := by
  rw [← thetaTowerDecomp_odd_part, mul_assoc]
  congr 1
  simp only [thetaTowerK, thetaTowerT, thetaTowerProd_pow]
  rw [thetaTowerProd_finset_prod, thetaTowerProd_mul]
  congr 1
  funext m
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact thetaTowerDecomp_exponent n m

end Ising3D
