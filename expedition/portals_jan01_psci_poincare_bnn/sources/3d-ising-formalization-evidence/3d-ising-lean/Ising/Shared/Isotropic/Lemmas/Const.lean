import Ising.Shared.Theta.Series.Decomp

/-!
# The constants of the exact finite-level product identity (Lemma `lem:gauge`)

Lemma `lem:gauge` of `ising_obstructions_combined.tex` and equation `eq:Ugauge` use the
constants, for `d = 2ⁿ` and the odd representatives `r = 1, 3, …, 2d - 1` (`thetaTowerOdd n`),

* `B_d = Σ_r r² = d(4d² - 1)/3`, `Σ_r r³ = d²(2d² - 1)`, `Σ_r r⁴ = d(48d⁴ - 40d² + 7)/15`
  (`combI_gauge_sums`);
* `8A_d = Σ_r r²((2d - r)² - 1) = (4d² - 1)B_d - 4d Σ r³ + Σ r⁴ = 4d(d² - 1)(2d² - 3)/15`
  (`combI_gauge_A`);
* `λ_d = 8A_d/d - (4d² - 3)B_d/(3d) = -(56d⁴ - 20d² - 21)/45`, a `2`-adic unit
  (`combI_gauge_lambda`);
* `c_d = 30λ_d - 7 = (21 + 40d² - 112d⁴)/3`, an odd integer, and `-7 + 9λ_d ∈ ℤ`
  (`combI_gauge_cd`).

The library states the identity with the integer `μ_d = (56d⁴ - 20d² - 21)/15`
(`thetaTowerMu`) instead of the `2`-adic exponent `λ_d`, the constants `A_d = thetaTowerA n`,
`B_d = thetaTowerS n`, and the factors `Y^{7 + 10μ_d}` and `(1 + z)^{7 + 3μ_d}`
(`thetaTower_actual_gauge`, `artTowerC4_gauge`). The dictionary proved here is
`μ_d = -3λ_d`, `c_d = -(7 + 10μ_d)`, `-7 + 9λ_d = -(7 + 3μ_d)`; since `Y = Θ(s) = E(s)³ = ψ⁻¹`
and `1 + z = (1 + y)⁻¹`, this makes the library's factors exactly the manuscript's
`ψ(b)^{c_d}` and `(1 + y)^{-7 + 9λ_d}`. The manuscript's `2`-adic power `ψ^{λ_d}` with
`ψ = E⁻³` is `E^{μ_d}`: it is the unique formal unit whose cube is `ψ^{3λ_d} = E^{3μ_d}`
(`combI_cube_unique`, cube roots of formal units over `F₂` are unique), which is how
`D⁷ = ψ^{λ_d} V_d W_d^{8d}` reads as the library's definition `V_d = D⁷ E^{-μ_d} T_d^{8d}`,
`W_d = T_d⁻¹` (`combI_gauge_identity`).
-/

open PowerSeries

namespace Ising3D

/-- The exponent `λ_d = -(56d⁴ - 20d² - 21)/45` of Lemma `lem:gauge`. -/
def combI_lam (d : ℚ) : ℚ := -(56 * d ^ 4 - 20 * d ^ 2 - 21) / 45

/-- The exponent `c_d = 30λ_d - 7` of equation `eq:Ugauge`. -/
def combI_cd (d : ℚ) : ℚ := 30 * combI_lam d - 7

/-- Closed forms of `Σ_{k<N} (2k+1)^e` for `e = 2, 3, 4`. -/
theorem combI_sum_odd_pow (N : ℕ) :
    ∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℚ) ^ 2 = N * (4 * N ^ 2 - 1) / 3 ∧
    ∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℚ) ^ 3 = N ^ 2 * (2 * N ^ 2 - 1) ∧
    ∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℚ) ^ 4 =
      N * (48 * N ^ 4 - 40 * N ^ 2 + 7) / 15 := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, h2]; push_cast; ring
    · rw [Finset.sum_range_succ, h3]; push_cast; ring
    · rw [Finset.sum_range_succ, h4]; push_cast; ring

/-- **The power sums of `lem:gauge`.** With `d = 2ⁿ` and `r` over the odd representatives
`1, 3, …, 2d - 1`: `Σ r² = d(4d² - 1)/3`, `Σ r³ = d²(2d² - 1)`, `Σ r⁴ = d(48d⁴ - 40d² + 7)/15`. -/
theorem combI_gauge_sums (n : ℕ) (d : ℚ) (hd : d = 2 ^ n) :
    ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 2 = d * (4 * d ^ 2 - 1) / 3 ∧
    ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 3 = d ^ 2 * (2 * d ^ 2 - 1) ∧
    ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 4 = d * (48 * d ^ 4 - 40 * d ^ 2 + 7) / 15 := by
  obtain ⟨h2, h3, h4⟩ := combI_sum_odd_pow (2 ^ n)
  have hN : ((2 ^ n : ℕ) : ℚ) = d := by rw [hd]; push_cast; ring
  rw [hN] at h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaTowerDecomp_sum_odd n (fun r ↦ (r : ℚ) ^ 2)]; exact h2
  · rw [thetaTowerDecomp_sum_odd n (fun r ↦ (r : ℚ) ^ 3)]; exact h3
  · rw [thetaTowerDecomp_sum_odd n (fun r ↦ (r : ℚ) ^ 4)]; exact h4

/-- **The constants `A_d`, `B_d` of `lem:gauge`.** With `d = 2ⁿ`:
`8A_d = Σ_r r²((2d - r)² - 1) = (4d² - 1)B_d - 4d Σ_r r³ + Σ_r r⁴ = 4d(d² - 1)(2d² - 3)/15` and
`B_d = Σ_r r² = d(4d² - 1)/3`, for the library's `A_d = thetaTowerA n`, `B_d = thetaTowerS n`. -/
theorem combI_gauge_A (n : ℕ) (d : ℚ) (hd : d = 2 ^ n) :
    ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 2 * ((2 * d - r) ^ 2 - 1) = 8 * (thetaTowerA n : ℚ) ∧
    ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 2 * ((2 * d - r) ^ 2 - 1) =
      (4 * d ^ 2 - 1) * thetaTowerS n - 4 * d * ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 3 +
        ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 4 ∧
    8 * (thetaTowerA n : ℚ) = 4 * d * (d ^ 2 - 1) * (2 * d ^ 2 - 3) / 15 ∧
    (thetaTowerS n : ℚ) = ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 2 ∧
    (thetaTowerS n : ℚ) = d * (4 * d ^ 2 - 1) / 3 := by
  obtain ⟨hA, hS, -, -, hSsum, -, -⟩ := thetaTower_exponents n
  obtain ⟨h2, h3, h4⟩ := combI_gauge_sums n d hd
  have h4n : ((4 ^ n : ℕ) : ℚ) = d ^ 2 := by rw [hd]; push_cast; rw [← pow_mul, pow_mul']; norm_num
  have hdn : ((2 ^ n : ℕ) : ℚ) = d := by rw [hd]; push_cast; ring
  -- `B_d`
  have hSq : (thetaTowerS n : ℚ) = d * (4 * d ^ 2 - 1) / 3 := by
    have h1 : 1 ≤ 4 * 4 ^ n := by have := Nat.one_le_pow n 4 (by norm_num); omega
    have hc := congrArg (fun m : ℕ ↦ (m : ℚ)) hS
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_ofNat, Nat.cast_one, h4n, hdn] at hc
    linarith
  -- the weighted sum, expanded
  have hexp : ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 2 * ((2 * d - r) ^ 2 - 1) =
      (4 * d ^ 2 - 1) * ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 2 -
        4 * d * ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 3 + ∑ r ∈ thetaTowerOdd n, (r : ℚ) ^ 4 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  -- `A_d`
  have hAq : 8 * (thetaTowerA n : ℚ) = 4 * d * (d ^ 2 - 1) * (2 * d ^ 2 - 3) / 15 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : thetaTowerA 0 = 0 := by simpa using hA
      rw [this, hd]; norm_num
    · have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
      have h3 : 3 ≤ 2 * 4 ^ n := by
        have : 4 ≤ 4 ^ n := by
          calc 4 = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
      have hc := congrArg (fun m : ℕ ↦ (m : ℚ)) hA
      simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h3, Nat.cast_ofNat, Nat.cast_one,
        h4n, hdn] at hc
      linarith
  refine ⟨?_, ?_, hAq, ?_, hSq⟩
  · rw [hexp, h2, h3, h4, hAq]; ring
  · rw [hexp, hSq, h2]
  · rw [hSq, h2]

/-- `15 μ_d = 56d⁴ - 20d² - 21` in `ℚ`, `d = 2ⁿ`, for the library's `μ_d = thetaTowerMu n`. -/
theorem combI_mu_cast (n : ℕ) (d : ℚ) (hd : d = 2 ^ n) :
    15 * (thetaTowerMu n : ℚ) = 56 * d ^ 4 - 20 * d ^ 2 - 21 := by
  obtain ⟨-, -, hmu, -, -, -, -⟩ := thetaTower_exponents n
  obtain ⟨m, hm, -⟩ := thetaTowerDecomp_mu n
  have hmm : thetaTowerMu n = m := by omega
  rw [hmm] at hmu
  have hc := congrArg (fun k : ℕ ↦ (k : ℚ)) hm
  have h4n : ((4 ^ n : ℕ) : ℚ) = d ^ 2 := by rw [hd]; push_cast; rw [← pow_mul, pow_mul']; norm_num
  have h16 : ((16 ^ n : ℕ) : ℚ) = d ^ 4 := by
    rw [hd]; push_cast; rw [← pow_mul, pow_mul']; norm_num
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, h4n, h16] at hc
  rw [hmm]
  linarith

/-- **The exponent `λ_d`.** With `d = 2ⁿ`: `λ_d = 8A_d/d - (4d² - 3)B_d/(3d)` equals
`-(56d⁴ - 20d² - 21)/45`; it is `-μ_d/3` for the library's integer `μ_d`, and it is a `2`-adic
unit (`|λ_d|₂ = 1`, the numerator `56d⁴ - 20d² - 21` being odd). -/
theorem combI_gauge_lambda (n : ℕ) (d : ℚ) (hd : d = 2 ^ n) :
    8 * (thetaTowerA n : ℚ) / d - (4 * d ^ 2 - 3) * thetaTowerS n / (3 * d) = combI_lam d ∧
    (thetaTowerMu n : ℚ) = -3 * combI_lam d ∧
    padicNorm 2 (combI_lam d) = 1 := by
  obtain ⟨-, -, hA, -, hS⟩ := combI_gauge_A n d hd
  have hd0 : d ≠ 0 := by rw [hd]; positivity
  have hmu := combI_mu_cast n d hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, hS, combI_lam]
    field_simp
    ring
  · rw [combI_lam]; linarith
  · obtain ⟨-, -, -, hodd, -, -, -⟩ := thetaTower_exponents n
    have hl : combI_lam d = -((thetaTowerMu n : ℤ) : ℚ) / ((3 : ℤ) : ℚ) := by
      rw [combI_lam]; push_cast; linarith [hmu]
    rw [hl, padicNorm.div, padicNorm.neg]
    have h1 : padicNorm 2 ((thetaTowerMu n : ℤ) : ℚ) = 1 := by
      rw [padicNorm.int_eq_one_iff]
      intro h
      obtain ⟨k, hk⟩ := hodd
      have : (2 : ℤ) ∣ 2 * k + 1 := by exact_mod_cast hk ▸ h
      omega
    have h3 : padicNorm 2 ((3 : ℤ) : ℚ) = 1 := by
      rw [padicNorm.int_eq_one_iff]; decide
    rw [h1, h3, div_one]

/-- **The exponent `c_d` and the dictionary with the library.** With `d = 2ⁿ`:
`c_d = 30λ_d - 7 = (21 + 40d² - 112d⁴)/3`; `c_d` is an odd integer, `-7 + 9λ_d` is an integer,
and in terms of the library's `μ_d`, `c_d = -(7 + 10μ_d)` and `-7 + 9λ_d = -(7 + 3μ_d)`. -/
theorem combI_gauge_cd (n : ℕ) (d : ℚ) (hd : d = 2 ^ n) :
    combI_cd d = (21 + 40 * d ^ 2 - 112 * d ^ 4) / 3 ∧
    ∃ c e : ℤ, Odd c ∧ (c : ℚ) = combI_cd d ∧ (e : ℚ) = -7 + 9 * combI_lam d ∧
      c = -(7 + 10 * (thetaTowerMu n : ℤ)) ∧ e = -(7 + 3 * (thetaTowerMu n : ℤ)) := by
  obtain ⟨-, hmu, -⟩ := combI_gauge_lambda n d hd
  obtain ⟨-, -, -, hodd, -, -, -⟩ := thetaTower_exponents n
  refine ⟨by rw [combI_cd, combI_lam]; ring, -(7 + 10 * (thetaTowerMu n : ℤ)),
    -(7 + 3 * (thetaTowerMu n : ℤ)), ?_, ?_, ?_, rfl, rfl⟩
  · obtain ⟨k, hk⟩ := hodd
    exact ⟨-(10 * (k : ℤ)) - 9, by push_cast [hk]; ring⟩
  · rw [combI_cd]; push_cast; linarith
  · push_cast; linarith

/-- The case `d = 1` of `eq:Ugauge`: `λ_1 = -1/3`, `c_1 = -17`, `-7 + 9λ_1 = -10`, so that
`U = (1 + y)^{-10} ψ(b)^{-17} Ξ_1⁸`. -/
theorem combI_gauge_one :
    combI_lam 1 = -1 / 3 ∧ combI_cd 1 = -17 ∧ -7 + 9 * combI_lam 1 = -10 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [combI_cd, combI_lam]

/-- **Uniqueness of cube roots of formal units over `F₂`.** If `P³ = Q³` and both have constant
coefficient `1`, then `P = Q` (`u = P/Q` satisfies `(u - 1)(u² + u + 1) = 0` and `u² + u + 1`
has constant coefficient `1`). This pins down the manuscript's `ψ^{λ_d}` as `E^{μ_d}`. -/
theorem combI_cube_unique {P Q : (ZMod 2)⟦X⟧} (hP : constantCoeff P = 1)
    (hQ : constantCoeff Q = 1) (h : P ^ 3 = Q ^ 3) : P = Q := by
  have hfac : (P - Q) * (P ^ 2 + P * Q + Q ^ 2) = 0 := by linear_combination h
  have hne : P ^ 2 + P * Q + Q ^ 2 ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    simp only [map_add, map_mul, map_pow, hP, hQ, map_zero] at this
    exact absurd this (by decide)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)

/-- **The identity `eq:Dgauge` in the library's normalisation.** With `E = modTwoEta`,
`ψ = E⁻³`, `W_d = T_d⁻¹` and `V_d = thetaTowerV n`: `E^{μ_d}` is the unique formal unit whose
cube is `ψ^{-μ_d} = ψ^{3λ_d}` (so it is the manuscript's `ψ^{λ_d}`), and
`D⁷ = E^{μ_d} V_d W_d^{8d}` in `F₂[[q]]`. -/
theorem combI_gauge_identity (n : ℕ) :
    (∀ P : (ZMod 2)⟦X⟧, constantCoeff P = 1 →
      (P ^ 3 * (modTwoEta⁻¹ ^ 3) ^ thetaTowerMu n = 1 ↔ P = modTwoEta ^ thetaTowerMu n)) ∧
    modTwoD ^ 7 = modTwoEta ^ thetaTowerMu n * thetaTowerV n *
      (thetaTowerT n)⁻¹ ^ (8 * 2 ^ n) := by
  have hE : constantCoeff modTwoEta = 1 := thetaTowerProd_constantCoeff _
  have hT : constantCoeff (thetaTowerT n) = 1 := thetaTowerProd_constantCoeff _
  have hEi : modTwoEta * modTwoEta⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hE]; simp)
  have hTi : thetaTowerT n * (thetaTowerT n)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hT]; simp)
  refine ⟨fun P hP ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ?_⟩
  · apply combI_cube_unique hP (by simp [hE])
    calc P ^ 3 = P ^ 3 * ((modTwoEta⁻¹ ^ 3) ^ thetaTowerMu n *
          (modTwoEta ^ 3) ^ thetaTowerMu n) := by
          rw [← mul_pow, ← mul_pow, mul_comm (modTwoEta⁻¹), hEi, one_pow, one_pow, mul_one]
      _ = (modTwoEta ^ thetaTowerMu n) ^ 3 := by
          rw [← mul_assoc, h, one_mul, ← pow_mul, ← pow_mul, mul_comm]
  · rw [h, ← pow_mul, ← pow_mul, mul_comm (thetaTowerMu n) 3, ← mul_pow, hEi, one_pow]
  · rw [thetaTowerV]
    calc modTwoD ^ 7 = modTwoD ^ 7 * (modTwoEta * modTwoEta⁻¹) ^ thetaTowerMu n *
          (thetaTowerT n * (thetaTowerT n)⁻¹) ^ (8 * 2 ^ n) := by rw [hEi, hTi]; simp
      _ = _ := by ring

end Ising3D
