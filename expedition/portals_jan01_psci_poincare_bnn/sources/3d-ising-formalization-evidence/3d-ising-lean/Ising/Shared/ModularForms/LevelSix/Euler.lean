import Ising.Shared.ModularForms.LevelSix.Calculus

/-!
# The level-six bridge: Euler products and their logarithmic derivatives

The Euler products `bridgeEulerProd R e = ∏_{k ≥ 1} (1 - X^k)^{e k}` over a commutative ring `R`
are defined coefficientwise by finite products. This file proves:

* `bridge_eulerProd_coeff`, `bridge_eulerProd_coeff_of_le`: the coefficient of `Xⁿ` is that of
  the finite product `∏_{k = 1}^{N} (1 - X^k)^{e k}` for every `N ≥ n`;
* `bridge_eulerProd_constantCoeff`, `bridge_eulerProd_map`: the constant coefficient is `1`,
  and the construction commutes with a change of coefficients (in particular the products over
  `ℚ` are the images of the products over `ℤ`);
* `bridge_eulerProd_theta`: `θ ∏ (1 - X^k)^{e k} = -(∑ₙ (∑_{k ∣ n} k e(k)) Xⁿ) ∏ (1 - X^k)^{e k}`;
* `bridge_eta_theta`, `bridge_Dq_theta`: `24 θE = (E₂ - 1) E` for `E = ∏ (1 - qⁿ)` and
  `240 θD = (1 - E₄) D` for `D = ∏ (1 - qⁿ)^{n²}`;
* `bridge_Wq_theta`, `bridge_RHSq_theta`: the logarithmic derivatives of the eta quotient
  `w̃ = (E(q) E(q⁶) / (E(q²) E(q³)))⁶` and of `R̃ = D(q²)⁸ D(q⁶)²⁴ / (D(q)⁴ D(q³)¹²)`.
-/

open PowerSeries

namespace Ising3D

/-! ### Stabilisation of the finite products -/

/-- Multiplying by a power of `1 - X^m` does not change the coefficients below order `m`. -/
theorem bridge_eulerProd_coeff_mul_pow {R : Type*} [CommRing R] (F : R⟦X⟧) {n m : ℕ}
    (h : n < m) (a : ℕ) : coeff n (F * ((1 : R⟦X⟧) - X ^ m) ^ a) = coeff n F := by
  induction a with
  | zero => rw [pow_zero, mul_one]
  | succ a ih =>
    have h1 : F * ((1 : R⟦X⟧) - X ^ m) ^ (a + 1) =
        F * ((1 : R⟦X⟧) - X ^ m) ^ a - F * ((1 : R⟦X⟧) - X ^ m) ^ a * X ^ m := by
      ring
    rw [h1, map_sub, coeff_mul_X_pow', ih]
    simp [not_le.2 h]

/-- The coefficient of `Xⁿ` in the Euler product is that of the `n`-th finite product
`∏_{k = 1}^{n} (1 - X^k)^{e k}`. -/
theorem bridge_eulerProd_coeff {R : Type*} [CommRing R] (e : ℕ → ℕ) (n : ℕ) :
    coeff n (bridgeEulerProd R e) =
      coeff n (∏ k ∈ Finset.range n, ((1 : R⟦X⟧) - X ^ (k + 1)) ^ e (k + 1)) :=
  coeff_mk n _

/-- **Stabilisation**: the coefficient of `Xⁿ` in the Euler product is that of the finite
product `∏_{k = 1}^{N} (1 - X^k)^{e k}` for every `N ≥ n`. -/
theorem bridge_eulerProd_coeff_of_le {R : Type*} [CommRing R] (e : ℕ → ℕ) {n N : ℕ}
    (h : n ≤ N) :
    coeff n (bridgeEulerProd R e) =
      coeff n (∏ k ∈ Finset.range N, ((1 : R⟦X⟧) - X ^ (k + 1)) ^ e (k + 1)) := by
  rw [bridge_eulerProd_coeff]
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_range_succ, bridge_eulerProd_coeff_mul_pow _ (Nat.lt_succ_of_le hN), ih]

/-- An Euler product has constant coefficient `1`. -/
theorem bridge_eulerProd_constantCoeff {R : Type*} [CommRing R] (e : ℕ → ℕ) :
    constantCoeff (bridgeEulerProd R e) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, bridge_eulerProd_coeff, Finset.range_zero,
    Finset.prod_empty, coeff_zero_eq_constantCoeff_apply, map_one]

/-- Euler products commute with a change of coefficients: the image of
`∏ (1 - X^k)^{e k} ∈ R⟦X⟧` under a ring homomorphism `R → S` is the same product in `S⟦X⟧`. -/
theorem bridge_eulerProd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e : ℕ → ℕ) : PowerSeries.map f (bridgeEulerProd R e) = bridgeEulerProd S e := by
  ext n
  rw [coeff_map, bridge_eulerProd_coeff, bridge_eulerProd_coeff, ← coeff_map, map_prod]
  simp only [map_pow, map_sub, map_one, map_X]

/-- Euler's product `∏ (1 - qⁿ)` has constant coefficient `1`. -/
theorem bridge_eta_constantCoeff (R : Type*) [CommRing R] : constantCoeff (bridgeEta R) = 1 :=
  bridge_eulerProd_constantCoeff _

/-- The product `∏ (1 - qⁿ)^{n²}` has constant coefficient `1`. -/
theorem bridge_Dq_constantCoeff (R : Type*) [CommRing R] : constantCoeff (bridgeDq R) = 1 :=
  bridge_eulerProd_constantCoeff _

/-- Euler's product `∏ (1 - qⁿ)` commutes with a change of coefficients. -/
theorem bridge_eta_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (bridgeEta R) = bridgeEta S :=
  bridge_eulerProd_map f _

/-- The product `∏ (1 - qⁿ)^{n²}` commutes with a change of coefficients. -/
theorem bridge_Dq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (bridgeDq R) = bridgeDq S :=
  bridge_eulerProd_map f _

/-! ### The logarithmic derivative of an Euler product -/

/-- The logarithmic derivative of one factor: `θ (1 - X^m) = -(m ∑_{j ≥ 1} X^{m j}) (1 - X^m)`
for `m ≥ 1`. -/
theorem bridge_eulerProd_logD_factor {m : ℕ} (hm : m ≠ 0) :
    bridgeLogD ((1 : ℚ⟦X⟧) - X ^ m)
      (-(PowerSeries.mk fun n ↦ if m ∣ n ∧ n ≠ 0 then (m : ℚ) else 0)) := by
  rw [bridgeLogD]
  ext n
  rw [bridge_coeff_theta, neg_mul, map_neg, mul_sub, mul_one, map_sub, map_sub, coeff_mul_X_pow',
    coeff_one, coeff_X_pow, coeff_mk]
  by_cases hnm : n = m
  · subst hnm
    simp [hm]
  · by_cases hle : m ≤ n
    · have h1 : n ≠ 0 := by omega
      have h2 : n - m ≠ 0 := by omega
      have h3 : m ∣ n - m ↔ m ∣ n :=
        Nat.dvd_sub_self_right.trans ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩
      simp only [hnm, hle, ↓reduceIte, coeff_mk, h1, h2, h3, ne_eq, not_false_eq_true, and_true,
        sub_self, mul_zero, neg_zero]
    · have h2 : ¬ (m ∣ n ∧ n ≠ 0) := fun ⟨hd, h0⟩ ↦
        hle (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd)
      simp only [hnm, hle, h2, ↓reduceIte, sub_zero, neg_zero]
      split_ifs with h0 <;> simp [h0]

/-- The logarithmic derivative of a finite Euler product:
`θ ∏_{k = 1}^{N} (1 - X^k)^{e k} = -(∑_{k = 1}^{N} e(k) k ∑_{j ≥ 1} X^{k j}) ∏ …`. -/
theorem bridge_eulerProd_logD_finite (e : ℕ → ℕ) (N : ℕ) :
    bridgeLogD (∏ k ∈ Finset.range N, ((1 : ℚ⟦X⟧) - X ^ (k + 1)) ^ e (k + 1))
      (-∑ k ∈ Finset.range N, (e (k + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n ↦ if (k + 1) ∣ n ∧ n ≠ 0 then ((k + 1 : ℕ) : ℚ) else 0) := by
  induction N with
  | zero => simpa using bridge_logD_one
  | succ N ih =>
    have h := bridge_logD_mul ih
      (bridge_logD_pow (bridge_eulerProd_logD_factor (show N + 1 ≠ 0 by omega)) (e (N + 1)))
    rw [bridgeLogD] at h ⊢
    rw [Finset.prod_range_succ, h, Finset.sum_range_succ]
    ring

/-- The coefficients of the logarithmic derivative of a finite Euler product: for `i ≤ N` the
coefficient of `Xⁱ` in `∑_{k = 1}^{N} e(k) k ∑_{j ≥ 1} X^{k j}` is `∑_{k ∣ i} k e(k)`. -/
theorem bridge_eulerProd_coeff_logD (e : ℕ → ℕ) {i N : ℕ} (h : i ≤ N) :
    coeff i (∑ k ∈ Finset.range N, (e (k + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n ↦ if (k + 1) ∣ n ∧ n ≠ 0 then ((k + 1 : ℕ) : ℚ) else 0) =
      ∑ k ∈ i.divisors, (k : ℚ) * e k := by
  have h1 : ∀ k : ℕ, coeff i ((e (k + 1) : ℚ⟦X⟧) *
      PowerSeries.mk fun n ↦ if (k + 1) ∣ n ∧ n ≠ 0 then ((k + 1 : ℕ) : ℚ) else 0) =
      if (k + 1) ∣ i ∧ i ≠ 0 then ((k + 1 : ℕ) : ℚ) * e (k + 1) else 0 := by
    intro k
    rw [← map_natCast (PowerSeries.C (R := ℚ)) (e (k + 1)), coeff_C_mul, coeff_mk]
    split_ifs <;> ring
  rw [map_sum, Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun m : ℕ ↦ if m ∣ i ∧ i ≠ 0 then (m : ℚ) * e m else 0) 0 N 1,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  rw [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨-, hd⟩
    exact hd
  · rintro ⟨hd, h0⟩
    have hm : m ≤ i := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
    have hpos : 0 < m := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0)
    exact ⟨⟨by omega, by omega⟩, hd, h0⟩

/-- **The logarithmic derivative of an Euler product**:
`θ ∏ (1 - X^k)^{e k} = -(∑ₙ (∑_{k ∣ n} k e(k)) Xⁿ) ∏ (1 - X^k)^{e k}`. -/
theorem bridge_eulerProd_theta (e : ℕ → ℕ) :
    bridgeTheta (bridgeEulerProd ℚ e) =
      -(PowerSeries.mk fun n ↦ ∑ k ∈ n.divisors, (k : ℚ) * e k) * bridgeEulerProd ℚ e := by
  ext n
  have hfin := bridge_eulerProd_logD_finite e n
  rw [bridgeLogD] at hfin
  have h := congrArg (coeff n) hfin
  rw [bridge_coeff_theta, coeff_mul] at h
  rw [bridge_coeff_theta, coeff_mul, bridge_eulerProd_coeff, h]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [map_neg, map_neg, bridge_eulerProd_coeff_logD e (show p.1 ≤ n by omega), coeff_mk,
    bridge_eulerProd_coeff_of_le e (show p.2 ≤ n by omega)]

/-! ### Euler's product and the product `D` -/

/-- `E₂ - 1 = -24 ∑ₙ σ₁(n) qⁿ`, with `σ₁(n) = ∑_{k ∣ n} k`. -/
theorem bridge_sigma_one :
    ramSysE2 - 1 =
      PowerSeries.C (-24 : ℚ) *
        PowerSeries.mk fun n ↦ ∑ k ∈ n.divisors, (k : ℚ) * ((fun _ ↦ 1 : ℕ → ℕ) k) := by
  ext n
  rw [map_sub, coeff_C_mul, coeff_mk, ramSysE2, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne', ArithmeticFunction.sigma_apply]

/-- `1 - E₄ = -240 ∑ₙ σ₃(n) qⁿ`, with `σ₃(n) = ∑_{k ∣ n} k · k²`. -/
theorem bridge_sigma_three :
    1 - ramSysE4 =
      PowerSeries.C (-240 : ℚ) *
        PowerSeries.mk fun n ↦ ∑ k ∈ n.divisors, (k : ℚ) * ((fun k ↦ k ^ 2 : ℕ → ℕ) k) := by
  ext n
  rw [map_sub, coeff_C_mul, coeff_mk, ramSysE4, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [hn.ne', ↓reduceIte, ArithmeticFunction.sigma_apply, zero_sub]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- **The logarithmic derivative of Euler's product** `E = ∏ (1 - qⁿ)`: `24 θE = (E₂ - 1) E`. -/
theorem bridge_eta_theta : 24 * bridgeTheta (bridgeEta ℚ) = (ramSysE2 - 1) * bridgeEta ℚ := by
  rw [bridgeEta, bridge_eulerProd_theta, bridge_sigma_one, map_neg, map_ofNat]
  ring

/-- **The logarithmic derivative of** `D = ∏ (1 - qⁿ)^{n²}`: `240 θD = (1 - E₄) D`. -/
theorem bridge_Dq_theta : 240 * bridgeTheta (bridgeDq ℚ) = (1 - ramSysE4) * bridgeDq ℚ := by
  rw [bridgeDq, bridge_eulerProd_theta, bridge_sigma_three, map_neg, map_ofNat]
  ring

/-- The constant `1/24` in `ℚ⟦X⟧` is inverse to `24`. -/
theorem bridge_eta_C_mul : (PowerSeries.C (1 / 24 : ℚ) : ℚ⟦X⟧) * 24 = 1 := by
  rw [← map_ofNat (PowerSeries.C (R := ℚ)) 24, ← map_mul]
  norm_num

/-- The constant `1/240` in `ℚ⟦X⟧` is inverse to `240`. -/
theorem bridge_Dq_C_mul : (PowerSeries.C (1 / 240 : ℚ) : ℚ⟦X⟧) * 240 = 1 := by
  rw [← map_ofNat (PowerSeries.C (R := ℚ)) 240, ← map_mul]
  norm_num

/-- Euler's product has logarithmic derivative `(E₂ - 1)/24`: `θE = ((E₂ - 1)/24) E`. -/
theorem bridge_eta_logD :
    bridgeLogD (bridgeEta ℚ) (PowerSeries.C (1 / 24 : ℚ) * (ramSysE2 - 1)) := by
  rw [bridgeLogD]
  linear_combination PowerSeries.C (1 / 24 : ℚ) * bridge_eta_theta -
    bridgeTheta (bridgeEta ℚ) * bridge_eta_C_mul

/-- The product `D` has logarithmic derivative `(1 - E₄)/240`: `θD = ((1 - E₄)/240) D`. -/
theorem bridge_Dq_logD :
    bridgeLogD (bridgeDq ℚ) (PowerSeries.C (1 / 240 : ℚ) * (1 - ramSysE4)) := by
  rw [bridgeLogD]
  linear_combination PowerSeries.C (1 / 240 : ℚ) * bridge_Dq_theta -
    bridgeTheta (bridgeDq ℚ) * bridge_Dq_C_mul

/-! ### The eta quotient `w̃` and the quotient `R̃` -/

/-- `E(q^d)` has constant coefficient `1`. -/
theorem bridge_eta_expand_constantCoeff (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    constantCoeff (bridgeExpand d (bridgeEta R)) = 1 := by
  rw [bridge_expand_constantCoeff, bridge_eta_constantCoeff]

/-- `D(q^d)` has constant coefficient `1`. -/
theorem bridge_Dq_expand_constantCoeff (R : Type*) [CommRing R] (d : ℕ) [NeZero d] :
    constantCoeff (bridgeExpand d (bridgeDq R)) = 1 := by
  rw [bridge_expand_constantCoeff, bridge_Dq_constantCoeff]

/-- The eta quotient `w̃ = (E(q) E(q⁶) / (E(q²) E(q³)))⁶` has constant coefficient `1`. -/
theorem bridge_Wq_constantCoeff : constantCoeff bridgeWq = 1 := by
  simp only [bridgeWq, map_pow, map_mul, constantCoeff_inv, bridge_eta_expand_constantCoeff,
    bridge_eta_constantCoeff, mul_one, inv_one, one_pow]

/-- The quotient `R̃ = D(q²)⁸ D(q⁶)²⁴ / (D(q)⁴ D(q³)¹²)` has constant coefficient `1`. -/
theorem bridge_RHSq_constantCoeff : constantCoeff bridgeRHSq = 1 := by
  simp only [bridgeRHSq, map_pow, map_mul, constantCoeff_inv, bridge_Dq_expand_constantCoeff,
    bridge_Dq_constantCoeff, mul_one, inv_one, one_pow]

/-- **The logarithmic derivative of the eta quotient** `w̃ = (E(q) E(q⁶) / (E(q²) E(q³)))⁶`:
`4 θw̃ = (E₂(q) - 2E₂(q²) - 3E₂(q³) + 6E₂(q⁶) - 2) w̃`. -/
theorem bridge_Wq_theta :
    4 * bridgeTheta bridgeWq =
      (ramSysE2 - 2 * bridgeExpand 2 ramSysE2 - 3 * bridgeExpand 3 ramSysE2 +
        6 * bridgeExpand 6 ramSysE2 - 2) * bridgeWq := by
  have h1 := bridge_eta_logD
  have h2 := bridge_logD_expand h1 2
  have h3 := bridge_logD_expand h1 3
  have h6 := bridge_logD_expand h1 6
  have hden : constantCoeff (bridgeExpand 2 (bridgeEta ℚ) * bridgeExpand 3 (bridgeEta ℚ)) ≠ 0 := by
    rw [map_mul, bridge_eta_expand_constantCoeff, bridge_eta_expand_constantCoeff]
    norm_num
  have hW : bridgeLogD bridgeWq _ :=
    bridge_logD_pow (bridge_logD_mul (bridge_logD_mul h1 h6)
      (bridge_logD_inv (bridge_logD_mul h2 h3) hden)) 6
  rw [bridgeLogD] at hW
  rw [hW]
  simp only [map_mul, map_sub, map_one, expand_C]
  linear_combination ((ramSysE2 - 2 * bridgeExpand 2 ramSysE2 - 3 * bridgeExpand 3 ramSysE2 +
    6 * bridgeExpand 6 ramSysE2 - 2) * bridgeWq) * bridge_eta_C_mul

/-- **The logarithmic derivative of** `R̃ = D(q²)⁸ D(q⁶)²⁴ / (D(q)⁴ D(q³)¹²)`:
`60 θR̃ = (30 + E₄(q) - 4E₄(q²) + 9E₄(q³) - 36E₄(q⁶)) R̃`. -/
theorem bridge_RHSq_theta :
    60 * bridgeTheta bridgeRHSq =
      (30 + ramSysE4 - 4 * bridgeExpand 2 ramSysE4 + 9 * bridgeExpand 3 ramSysE4 -
        36 * bridgeExpand 6 ramSysE4) * bridgeRHSq := by
  have h1 := bridge_Dq_logD
  have h2 := bridge_logD_expand h1 2
  have h3 := bridge_logD_expand h1 3
  have h6 := bridge_logD_expand h1 6
  have hden : constantCoeff (bridgeDq ℚ ^ 4 * bridgeExpand 3 (bridgeDq ℚ) ^ 12) ≠ 0 := by
    rw [map_mul, map_pow, map_pow, bridge_Dq_expand_constantCoeff, bridge_Dq_constantCoeff]
    norm_num
  have hR : bridgeLogD bridgeRHSq _ :=
    bridge_logD_mul (bridge_logD_mul (bridge_logD_pow h2 8) (bridge_logD_pow h6 24))
      (bridge_logD_inv (bridge_logD_mul (bridge_logD_pow h1 4) (bridge_logD_pow h3 12)) hden)
  rw [bridgeLogD] at hR
  rw [hR]
  simp only [map_mul, map_sub, map_one, expand_C]
  linear_combination ((30 + ramSysE4 - 4 * bridgeExpand 2 ramSysE4 + 9 * bridgeExpand 3 ramSysE4 -
    36 * bridgeExpand 6 ramSysE4) * bridgeRHSq) * bridge_Dq_C_mul

end Ising3D
