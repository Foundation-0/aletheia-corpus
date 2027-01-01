import Ising.Shared.Isotropic.Coupling.KFormalDefs
import Ising.Shared.Arithmetic.Integrality.GaussSeq

/-!
# `κ = artanh x` and the pressure series are independent over bounded-denominator series
-/

namespace Ising3D

open PowerSeries Finset.HasAntidiagonal

/-- The `ℓ`-adic norm of an inverse is the inverse of the `ℓ`-adic norm. -/
theorem padicNorm_inv_eq {ℓ : ℕ} [Fact ℓ.Prime] (x : ℚ) :
    padicNorm ℓ x⁻¹ = (padicNorm ℓ x)⁻¹ := by
  rw [← one_div, padicNorm.div, padicNorm.one, one_div]

/-- `|ℓ⁻¹|_ℓ = ℓ`. -/
theorem padicNorm_inv_prime {ℓ : ℕ} [Fact ℓ.Prime] : padicNorm ℓ ((ℓ : ℚ)⁻¹) = ℓ := by
  rw [padicNorm_inv_eq, padicNorm.padicNorm_p_of_prime, inv_inv]

/-- `|(ℓ ^ k)⁻¹|_ℓ = ℓ ^ k`. -/
theorem padicNorm_inv_prime_pow {ℓ : ℕ} [Fact ℓ.Prime] (k : ℕ) :
    padicNorm ℓ (((ℓ : ℚ) ^ k)⁻¹) = (ℓ : ℚ) ^ k := by
  rw [← inv_pow, IsAbsoluteValue.abv_pow (padicNorm ℓ), padicNorm_inv_prime]

/-- If `ℓ ∤ k` then `|1 / k|_ℓ = 1`. -/
theorem padicNorm_inv_nat_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk : ¬ ℓ ∣ k) :
    padicNorm ℓ ((k : ℚ)⁻¹) = 1 := by
  rw [padicNorm_inv_eq, (padicNorm.nat_eq_one_iff k).mpr hk, inv_one]

/-- If `0 < k < ℓ²` then `|1 / k|_ℓ ≤ ℓ`. -/
theorem padicNorm_inv_nat_le {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk0 : 0 < k)
    (hk : k < ℓ * ℓ) : padicNorm ℓ ((k : ℚ)⁻¹) ≤ ℓ := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  by_cases hd : ℓ ∣ k
  · obtain ⟨t, rfl⟩ := hd
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hk0)
    have htℓ : t < ℓ := Nat.lt_of_mul_lt_mul_left hk
    rw [Nat.cast_mul, mul_inv, padicNorm.mul, padicNorm_inv_prime,
      padicNorm_inv_nat_eq_one (Nat.not_dvd_of_pos_of_lt ht0 htℓ), mul_one]
  · rw [padicNorm_inv_nat_eq_one hd]
    exact_mod_cast hℓ

/-- A rational `x` with `D x ∈ ℤ` and `ℓ ∤ D` has `|x|_ℓ ≤ 1`. -/
theorem padicNorm_le_one_of_mul_eq_int {ℓ : ℕ} [Fact ℓ.Prime] {D : ℕ} (hD : ¬ ℓ ∣ D)
    {x : ℚ} {z : ℤ} (h : (D : ℚ) * x = z) : padicNorm ℓ x ≤ 1 := by
  have h' := congrArg (padicNorm ℓ) h
  rw [padicNorm.mul, (padicNorm.nat_eq_one_iff D).mpr hD, one_mul] at h'
  exact h' ▸ padicNorm.of_int z

/-- A rational whose numerator and denominator are prime to `ℓ` has `|x|_ℓ = 1`. -/
theorem padicNorm_rat_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {x : ℚ} (hnum : ¬ (ℓ : ℤ) ∣ x.num)
    (hden : ¬ ℓ ∣ x.den) : padicNorm ℓ x = 1 := by
  rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.int_eq_one_iff _).mpr hnum,
    (padicNorm.nat_eq_one_iff _).mpr hden, div_one]

/-- A number larger than `|q.num|` does not divide the numerator of a nonzero rational `q`. -/
theorem not_dvd_num_of_lt {ℓ : ℕ} {q : ℚ} (hq : q ≠ 0) (hℓ : q.num.natAbs < ℓ) :
    ¬ (ℓ : ℤ) ∣ q.num := fun hd ↦
  Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)) hℓ
    (Int.ofNat_dvd_left.mp hd)

/-- `|[x^N] κ|_ℓ ≤ ℓ ^ min [ℓ ∣ N] (N / ℓ)` for `N < ℓ²`. -/
theorem coeff_artanh_le {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} (hN : N < ℓ * ℓ) :
    padicNorm ℓ (coeff N artanhSeries) ≤ (ℓ : ℚ) ^ min (if ℓ ∣ N then 1 else 0) (N / ℓ) := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  rw [artanhSeries, coeff_mk]
  by_cases hodd : Odd N
  · have hN0 : 0 < N := hodd.pos
    simp only [hodd, ↓reduceIte, one_div]
    by_cases hd : ℓ ∣ N
    · have h1 : 1 ≤ N / ℓ := Nat.div_pos (Nat.le_of_dvd hN0 hd) hℓ
      simp only [hd, ↓reduceIte, min_eq_left h1, pow_one]
      exact padicNorm_inv_nat_le hN0 hN
    · simp only [hd, ↓reduceIte, Nat.zero_le, min_eq_left, pow_zero]
      exact (padicNorm_inv_nat_eq_one hd).le
  · simp only [hodd, ↓reduceIte, padicNorm.zero]
    positivity

/-- Exponent arithmetic for the coefficients of `κ ^ (j + 2) = κ ^ (j + 1) * κ`. -/
theorem artanh_exp_step (ℓ j N₁ N₂ : ℕ) :
    min (if ℓ ∣ N₁ then j + 1 else j) (N₁ / ℓ) + min (if ℓ ∣ N₂ then 1 else 0) (N₂ / ℓ) ≤
      min (if ℓ ∣ N₁ + N₂ then j + 1 + 1 else j + 1) ((N₁ + N₂) / ℓ) := by
  have : N₁ / ℓ + N₂ / ℓ ≤ (N₁ + N₂) / ℓ := Nat.div_add_div_le_add_div
  by_cases h1 : ℓ ∣ N₁ <;> by_cases h2 : ℓ ∣ N₂ <;> by_cases h3 : ℓ ∣ N₁ + N₂ <;>
    simp only [h1, h2, h3, ↓reduceIte] <;> try omega
  exact absurd (dvd_add h1 h2) h3

/-- `|[x^N] κ ^ (j + 1)|_ℓ ≤ ℓ ^ min (j + [ℓ ∣ N]) (N / ℓ)` for `N < ℓ²`. -/
theorem coeff_artanh_pow_le {ℓ : ℕ} [Fact ℓ.Prime] (j : ℕ) {N : ℕ} (hN : N < ℓ * ℓ) :
    padicNorm ℓ (coeff N (artanhSeries ^ (j + 1))) ≤
      (ℓ : ℚ) ^ min (if ℓ ∣ N then j + 1 else j) (N / ℓ) := by
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le
  induction j generalizing N with
  | zero => simpa using coeff_artanh_le hN
  | succ j ih =>
    rw [pow_succ, coeff_mul]
    refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
    rw [mem_antidiagonal] at hp
    rw [padicNorm.mul]
    calc _ ≤ (ℓ : ℚ) ^ min (if ℓ ∣ p.1 then j + 1 else j) (p.1 / ℓ) *
          (ℓ : ℚ) ^ min (if ℓ ∣ p.2 then 1 else 0) (p.2 / ℓ) :=
          mul_le_mul (ih (by omega)) (coeff_artanh_le (by omega)) (padicNorm.nonneg _)
            (by positivity)
      _ ≤ _ := by
        rw [← pow_add, ← hp]
        exact pow_le_pow_right₀ hℓ1 (artanh_exp_step ℓ j p.1 p.2)

/-- `|[x^N] κ ^ j|_ℓ ≤ ℓ ^ min j (N / ℓ)` for `N < ℓ²`. -/
theorem coeff_artanh_pow_le_weak {ℓ : ℕ} [Fact ℓ.Prime] (j : ℕ) {N : ℕ} (hN : N < ℓ * ℓ) :
    padicNorm ℓ (coeff N (artanhSeries ^ j)) ≤ (ℓ : ℚ) ^ min j (N / ℓ) := by
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le
  rcases j with _ | j
  · rw [pow_zero, coeff_one]
    split_ifs <;> simp
  · refine (coeff_artanh_pow_le j hN).trans (pow_le_pow_right₀ hℓ1 ?_)
    split_ifs <;> omega

/-- Exponent arithmetic for the non-leading terms of `[x^{(j+2)ℓ}] κ ^ (j + 2)`. -/
theorem artanh_exp_main (ℓ j N₁ N₂ : ℕ) (hℓ : 0 < ℓ) (hN : N₁ + N₂ = (j + 1 + 1) * ℓ)
    (hne : (N₁, N₂) ≠ ((j + 1) * ℓ, ℓ)) :
    min (if ℓ ∣ N₁ then j + 1 else j) (N₁ / ℓ) + min (if ℓ ∣ N₂ then 1 else 0) (N₂ / ℓ) ≤
      j + 1 := by
  by_cases h2 : ℓ ∣ N₂
  · have h1 : ℓ ∣ N₁ := (Nat.dvd_add_left h2).mp (hN ▸ dvd_mul_left ℓ _)
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    have hab : a + b = j + 2 := by
      have : ℓ * (a + b) = ℓ * (j + 2) := by rw [mul_add, hN]; ring
      exact Nat.eq_of_mul_eq_mul_left hℓ this
    have hb : b ≠ 1 := by
      rintro rfl
      have : a = j + 1 := by omega
      subst this
      exact hne (by rw [mul_comm, mul_one])
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hℓ]
    omega
  · simp only [h2, ↓reduceIte]
    split_ifs <;> omega

/-- The leading coefficient: `|[x^{(j+1)ℓ}] κ ^ (j + 1) - ℓ^{-(j+1)}|_ℓ ≤ ℓ ^ j`. -/
theorem coeff_artanh_pow_main {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (j : ℕ) (hj : j + 2 < ℓ) :
    padicNorm ℓ (coeff ((j + 1) * ℓ) (artanhSeries ^ (j + 1)) - ((ℓ : ℚ) ^ (j + 1))⁻¹) ≤
      (ℓ : ℚ) ^ j := by
  have hp : ℓ.Prime := Fact.out
  have hℓ0 : 0 < ℓ := hp.pos
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast hp.one_lt.le
  have hκ : coeff ℓ artanhSeries = (ℓ : ℚ)⁻¹ := by
    rw [artanhSeries, coeff_mk]
    simp [hp.odd_of_ne_two hℓ2]
  induction j with
  | zero => simp [hκ]
  | succ j ih =>
    have hmem : ((j + 1) * ℓ, ℓ) ∈ antidiagonal ((j + 1 + 1) * ℓ) := by
      rw [mem_antidiagonal]; ring
    rw [pow_succ, coeff_mul, ← Finset.add_sum_erase _ _ hmem, hκ]
    set S := ∑ p ∈ (antidiagonal ((j + 1 + 1) * ℓ)).erase ((j + 1) * ℓ, ℓ),
      coeff p.1 (artanhSeries ^ (j + 1)) * coeff p.2 artanhSeries
    have hrw : coeff ((j + 1) * ℓ) (artanhSeries ^ (j + 1)) * (ℓ : ℚ)⁻¹ + S -
        ((ℓ : ℚ) ^ (j + 1 + 1))⁻¹ =
        (coeff ((j + 1) * ℓ) (artanhSeries ^ (j + 1)) - ((ℓ : ℚ) ^ (j + 1))⁻¹) * (ℓ : ℚ)⁻¹ +
          S := by
      rw [pow_succ (ℓ : ℚ) (j + 1), mul_inv]; ring
    rw [hrw]
    refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
    · rw [padicNorm.mul, padicNorm_inv_prime]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans_eq
        (pow_succ _ _).symm
    · refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
      obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
      rw [mem_antidiagonal] at hp
      have hlt : (j + 1 + 1) * ℓ < ℓ * ℓ := Nat.mul_lt_mul_of_pos_right (by omega) hℓ0
      rw [padicNorm.mul]
      calc _ ≤ (ℓ : ℚ) ^ min (if ℓ ∣ p.1 then j + 1 else j) (p.1 / ℓ) *
            (ℓ : ℚ) ^ min (if ℓ ∣ p.2 then 1 else 0) (p.2 / ℓ) :=
            mul_le_mul (coeff_artanh_pow_le j (by omega)) (coeff_artanh_le (by omega))
              (padicNorm.nonneg _) (by positivity)
        _ ≤ _ := by
          rw [← pow_add]
          exact pow_le_pow_right₀ hℓ1 (artanh_exp_main ℓ j p.1 p.2 hℓ0 hp hne)

/-- Product bound used for the terms of the final coefficient comparison. -/
theorem padicNorm_mul_le_pow {ℓ : ℕ} [Fact ℓ.Prime] {x y : ℚ} {a b n : ℕ}
    (hx : padicNorm ℓ x ≤ (ℓ : ℚ) ^ a) (hy1 : padicNorm ℓ y ≤ ℓ)
    (hy0 : b < 2 * ℓ → padicNorm ℓ y ≤ 1) (ha : a ≤ n) (hb : 2 * ℓ ≤ b → a + 1 ≤ n) :
    padicNorm ℓ (x * y) ≤ (ℓ : ℚ) ^ n := by
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le
  rw [padicNorm.mul]
  by_cases hb' : b < 2 * ℓ
  · calc _ ≤ (ℓ : ℚ) ^ a * 1 := mul_le_mul hx (hy0 hb') (padicNorm.nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_right₀ hℓ1 ha
  · calc _ ≤ (ℓ : ℚ) ^ a * ℓ := mul_le_mul hx hy1 (padicNorm.nonneg _) (by positivity)
      _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ hℓ1 (hb (by omega))

/-- `|[x^N] Y₀|_ℓ ≤ ℓ` for `N < ℓ²`, and `|[x^N] Y₀|_ℓ ≤ 1` for `N < 2ℓ`. -/
theorem coeff_pressureSeriesX_le {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {N : ℕ}
    (hN : N < ℓ * ℓ) :
    padicNorm ℓ (coeff N pressureSeriesX) ≤ ℓ ∧
      (N < 2 * ℓ → padicNorm ℓ (coeff N pressureSeriesX) ≤ 1) := by
  have hp : ℓ.Prime := Fact.out
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast hp.one_lt.le
  obtain ⟨c, hc, -⟩ := exists_gauss_seq
  rw [pressureSeriesX, coeff_mk]
  by_cases hev : Even N
  swap
  · simp only [hev, ↓reduceIte, padicNorm.zero]
    exact ⟨by positivity, fun _ ↦ zero_le_one⟩
  obtain ⟨k, rfl⟩ := hev
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [constantCoeff_isotropicSeries]
  have hk2 : (k + k) / 2 = k := by omega
  have hak : coeff k isotropicSeries = (c k : ℚ) * (k : ℚ)⁻¹ := by
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [← hc k]; field_simp
  have hev : Even (k + k) := ⟨k, rfl⟩
  simp only [hev, ↓reduceIte, hk2, hak]
  have hbound : ∀ t : ℚ, padicNorm ℓ (((k + k : ℕ) : ℚ)⁻¹) ≤ t →
      padicNorm ℓ ((k : ℚ)⁻¹) ≤ t →
      padicNorm ℓ (3 / ((k + k : ℕ) : ℚ) + (c k : ℚ) * (k : ℚ)⁻¹) ≤ t := by
    intro t h1 h2
    refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
    · rw [div_eq_mul_inv, padicNorm.mul]
      calc _ ≤ 1 * padicNorm ℓ (((k + k : ℕ) : ℚ)⁻¹) :=
            mul_le_mul_of_nonneg_right (by simpa using padicNorm.of_nat (p := ℓ) 3)
              (padicNorm.nonneg _)
        _ ≤ t := by rw [one_mul]; exact h1
    · rw [padicNorm.mul]
      calc _ ≤ 1 * padicNorm ℓ ((k : ℚ)⁻¹) :=
            mul_le_mul_of_nonneg_right (padicNorm.of_int _) (padicNorm.nonneg _)
        _ ≤ t := by rw [one_mul]; exact h2
  refine ⟨hbound _ (padicNorm_inv_nat_le (by omega) hN) (padicNorm_inv_nat_le hk (by nlinarith)),
    fun h2ℓ ↦ hbound _ (padicNorm_inv_nat_eq_one ?_).le
      (padicNorm_inv_nat_eq_one (Nat.not_dvd_of_pos_of_lt hk (by omega))).le⟩
  intro hd
  rw [← two_mul] at hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact Nat.not_dvd_of_pos_of_lt hk (by omega) h

/-- Coefficient bounds for `a • Y₀ + g` with `|a|_ℓ ≤ 1` and `ℓ`-integral `g`. -/
theorem coeff_smul_pressure_add_le {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {a : ℚ}
    {g : PowerSeries ℚ} (ha : padicNorm ℓ a ≤ 1) (hg : ∀ N, padicNorm ℓ (coeff N g) ≤ 1)
    {N : ℕ} (hN : N < ℓ * ℓ) :
    padicNorm ℓ (coeff N (a • pressureSeriesX + g)) ≤ ℓ ∧
      (N < 2 * ℓ → padicNorm ℓ (coeff N (a • pressureSeriesX + g)) ≤ 1) := by
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le
  obtain ⟨hY1, hY0⟩ := coeff_pressureSeriesX_le hℓ2 hN
  rw [map_add, coeff_smul, smul_eq_mul]
  refine ⟨padicNorm.nonarchimedean.trans (max_le ?_ ((hg N).trans hℓ1)), fun h ↦
    padicNorm.nonarchimedean.trans (max_le ?_ (hg N))⟩
  · rw [padicNorm.mul]
    calc _ ≤ 1 * (ℓ : ℚ) := mul_le_mul ha hY1 (padicNorm.nonneg _) zero_le_one
      _ = ℓ := one_mul _
  · rw [padicNorm.mul]
    calc _ ≤ 1 * 1 := mul_le_mul ha (hY0 h) (padicNorm.nonneg _) zero_le_one
      _ = 1 := one_mul _

/-- `Y₀` is not a rational multiple of a series with bounded denominators: if
`a • Y₀ + g = 0` with `g` of bounded denominators, then `a = 0` and `g = 0`. -/
theorem smul_pressure_add_eq_zero {a : ℚ} {g : PowerSeries ℚ} (hg : HasBoundedDenoms g)
    (h : a • pressureSeriesX + g = 0) : a = 0 ∧ g = 0 := by
  suffices ha : a = 0 by
    refine ⟨ha, ?_⟩
    rwa [ha, zero_smul, zero_add] at h
  by_contra ha
  obtain ⟨D, hD0, hD⟩ := hg
  obtain ⟨c, hc, -, hc1, hgauss, -⟩ := exists_gauss_seq
  obtain ⟨ℓ, hℓB, hp⟩ := Nat.exists_infinite_primes (D + a.num.natAbs + a.den + 4)
  have := Fact.mk hp
  have hcoef := congrArg (coeff (2 * ℓ)) h
  rw [map_add, coeff_smul, smul_eq_mul, map_zero] at hcoef
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hY : coeff (2 * ℓ) pressureSeriesX =
      ((3 + 2 * c ℓ : ℤ) : ℚ) * ((2 * ℓ : ℕ) : ℚ)⁻¹ := by
    have haℓ : coeff ℓ isotropicSeries = (c ℓ : ℚ) / ℓ := by
      rw [← hc ℓ]; field_simp
    rw [pressureSeriesX, coeff_mk]
    simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left ℓ two_pos, haℓ]
    push_cast
    field_simp
  have hdvd : ¬ (ℓ : ℤ) ∣ 3 + 2 * c ℓ := by
    intro hd
    have hcℓ : (ℓ : ℤ) ∣ c ℓ := by simpa [hc1] using hgauss ℓ hp 1
    have h3 : (ℓ : ℤ) ∣ 3 := by
      have := dvd_sub hd (dvd_mul_of_dvd_right hcℓ 2)
      simpa using this
    have h3' : ℓ ∣ 3 := by exact_mod_cast h3
    have := Nat.le_of_dvd (by norm_num) h3'
    omega
  have hnY : padicNorm ℓ (coeff (2 * ℓ) pressureSeriesX) = ℓ := by
    rw [hY, padicNorm.mul, (padicNorm.int_eq_one_iff _).mpr hdvd, one_mul, Nat.cast_mul,
      mul_inv, padicNorm.mul, padicNorm_inv_prime,
      padicNorm_inv_nat_eq_one (Nat.not_dvd_of_pos_of_lt two_pos (by omega)), one_mul]
  have hna : padicNorm ℓ a = 1 :=
    padicNorm_rat_eq_one (not_dvd_num_of_lt ha (by omega))
      (Nat.not_dvd_of_pos_of_lt a.den_pos (by omega))
  have hng : padicNorm ℓ (coeff (2 * ℓ) g) ≤ 1 := by
    obtain ⟨z, hz⟩ := hD (2 * ℓ)
    exact padicNorm_le_one_of_mul_eq_int (Nat.not_dvd_of_pos_of_lt hD0 (by omega)) hz
  have heq := congrArg (padicNorm ℓ) (eq_neg_of_add_eq_zero_left hcoef)
  rw [padicNorm.neg, padicNorm.mul, hna, hnY, one_mul] at heq
  have h1 : (1 : ℚ) < ℓ := by exact_mod_cast hp.one_lt
  linarith

/-- The `ℓ`-adic heart of the argument: from `Σ_{j ≤ n+1} κ^j f_j = 0` with `f_j` suitably
`ℓ`-integral, the `r`-th coefficient of `f_{n+1}` has `ℓ`-adic norm `< 1`. -/
theorem coeff_top_padicNorm_lt_one {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {n r : ℕ}
    (hn : n + 2 < ℓ) (hr : r < ℓ) (f : ℕ → PowerSeries ℚ)
    (hf1 : ∀ j ≤ n + 1, ∀ N < ℓ * ℓ, padicNorm ℓ (coeff N (f j)) ≤ ℓ)
    (hf0 : ∀ j ≤ n + 1, ∀ N < 2 * ℓ, padicNorm ℓ (coeff N (f j)) ≤ 1)
    (h : ∑ j ∈ Finset.range (n + 2), artanhSeries ^ j * f j = 0) :
    padicNorm ℓ (coeff r (f (n + 1))) < 1 := by
  have hp : ℓ.Prime := Fact.out
  have hℓ0 : 0 < ℓ := hp.pos
  have hℓ1 : (1 : ℚ) < ℓ := by exact_mod_cast hp.one_lt
  have hnl : (n + 1) * ℓ = n * ℓ + ℓ := by ring
  have hM : (n + 1) * ℓ + r < ℓ * ℓ := by nlinarith
  have hmem : ((n + 1) * ℓ, r) ∈ antidiagonal ((n + 1) * ℓ + r) :=
    mem_antidiagonal.mpr rfl
  have hc := congrArg (coeff ((n + 1) * ℓ + r)) h
  rw [map_sum, Finset.sum_range_succ, map_zero, coeff_mul _ (artanhSeries ^ (n + 1)),
    ← Finset.add_sum_erase _ _ hmem] at hc
  set M := (n + 1) * ℓ + r with hMdef
  set q := coeff r (f (n + 1)) with hqdef
  set S1 := ∑ j ∈ Finset.range (n + 1), coeff M (artanhSeries ^ j * f j) with hS1def
  set S2 := ∑ p ∈ (antidiagonal M).erase ((n + 1) * ℓ, r),
    coeff p.1 (artanhSeries ^ (n + 1)) * coeff p.2 (f (n + 1)) with hS2def
  set E := coeff ((n + 1) * ℓ) (artanhSeries ^ (n + 1)) - ((ℓ : ℚ) ^ (n + 1))⁻¹ with hEdef
  have key : ((ℓ : ℚ) ^ (n + 1))⁻¹ * q = -(S1 + E * q + S2) := by
    rw [hEdef]; linear_combination hc
  have hS1 : padicNorm ℓ S1 ≤ (ℓ : ℚ) ^ n := by
    refine padicNorm.sum_le' (fun j hj ↦ ?_) (by positivity)
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    rw [coeff_mul]
    refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
    rw [mem_antidiagonal] at hp
    refine padicNorm_mul_le_pow (coeff_artanh_pow_le_weak j (N := p.1) (by omega))
      (hf1 j (by omega) p.2 (by omega)) (hf0 j (by omega) p.2) (by omega) (fun h2 ↦ ?_)
    have : p.1 / ℓ < n := (Nat.div_lt_iff_lt_mul hℓ0).mpr (by omega)
    omega
  have hE : padicNorm ℓ (E * q) ≤ (ℓ : ℚ) ^ n := by
    rw [padicNorm.mul]
    calc _ ≤ (ℓ : ℚ) ^ n * 1 := mul_le_mul (coeff_artanh_pow_main hℓ2 n hn)
          (hf0 (n + 1) le_rfl r (by omega)) (padicNorm.nonneg _) (by positivity)
      _ = _ := mul_one _
  have hS2 : padicNorm ℓ S2 ≤ (ℓ : ℚ) ^ n := by
    refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    rw [mem_antidiagonal] at hp
    refine padicNorm_mul_le_pow (coeff_artanh_pow_le n (N := p.1) (by omega))
      (hf1 (n + 1) le_rfl p.2 (by omega)) (hf0 (n + 1) le_rfl p.2) ?_ (fun h2 ↦ ?_)
    · split_ifs with hd
      · obtain ⟨t, ht⟩ := hd
        have hdiv : p.1 / ℓ = t := by rw [ht, Nat.mul_div_cancel_left _ hℓ0]
        have hlt : ℓ * t < ℓ * (n + 2) := by
          have : ℓ * (n + 2) = n * ℓ + 2 * ℓ := by ring
          omega
        have htn : t < n + 2 := Nat.lt_of_mul_lt_mul_left hlt
        have htn' : t ≠ n + 1 := by
          rintro rfl
          have e1 : p.1 = (n + 1) * ℓ := by rw [ht, mul_comm]
          exact hne (Prod.ext e1 (show p.2 = r by omega))
        omega
      · omega
    · have : p.1 / ℓ < n := (Nat.div_lt_iff_lt_mul hℓ0).mpr (by omega)
      have := min_le_right (if ℓ ∣ p.1 then n + 1 else n) (p.1 / ℓ)
      omega
  have hX : padicNorm ℓ (((ℓ : ℚ) ^ (n + 1))⁻¹ * q) ≤ (ℓ : ℚ) ^ n := by
    rw [key, padicNorm.neg]
    exact padicNorm.nonarchimedean.trans
      (max_le (padicNorm.nonarchimedean.trans (max_le hS1 hE)) hS2)
  rw [padicNorm.mul, padicNorm_inv_prime_pow] at hX
  by_contra hq
  push Not at hq
  have h1 : (ℓ : ℚ) ^ n < (ℓ : ℚ) ^ (n + 1) := pow_lt_pow_right₀ hℓ1 (Nat.lt_succ_self n)
  have h2 : (ℓ : ℚ) ^ (n + 1) ≤ (ℓ : ℚ) ^ (n + 1) * padicNorm ℓ q :=
    le_mul_of_one_le_right (by positivity) hq
  linarith

/-- The top term `α_{n+1} Y₀ + m_{n+1}` of a vanishing combination `Σ_{j ≤ n+1} κ^j (α_j Y₀ + m_j)`
vanishes. -/
theorem top_term_eq_zero (n : ℕ) (α : ℕ → ℚ) (m : ℕ → PowerSeries ℚ)
    (hm : ∀ j, HasBoundedDenoms (m j))
    (h : ∑ j ∈ Finset.range (n + 2), artanhSeries ^ j * (α j • pressureSeriesX + m j) = 0) :
    α (n + 1) • pressureSeriesX + m (n + 1) = 0 := by
  ext r
  rw [map_zero]
  by_contra hq
  set q := coeff r (α (n + 1) • pressureSeriesX + m (n + 1)) with hqdef
  choose D hD0 hD using hm
  obtain ⟨ℓ, hℓB, hp⟩ := Nat.exists_infinite_primes
    (r + n + 4 + q.num.natAbs + q.den + ∑ j ∈ Finset.range (n + 2), (D j + (α j).den) + 1)
  have := Fact.mk hp
  have hsmall : ∀ j ≤ n + 1, D j < ℓ ∧ (α j).den < ℓ := by
    intro j hj
    have := Finset.single_le_sum (f := fun j ↦ D j + (α j).den) (fun i _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : j < n + 2))
    omega
  have hℓ2 : ℓ ≠ 2 := by omega
  have hℓ2' : 2 ≤ ℓ := hp.two_le
  have hbd : ∀ j ≤ n + 1, ∀ N < ℓ * ℓ,
      padicNorm ℓ (coeff N (α j • pressureSeriesX + m j)) ≤ ℓ ∧
      (N < 2 * ℓ → padicNorm ℓ (coeff N (α j • pressureSeriesX + m j)) ≤ 1) := by
    intro j hj N hN
    obtain ⟨h1, h2⟩ := hsmall j hj
    refine coeff_smul_pressure_add_le hℓ2 ?_ (fun N' ↦ ?_) hN
    · exact padicNorm_le_one_of_mul_eq_int (Nat.not_dvd_of_pos_of_lt (α j).den_pos h2)
        (Rat.den_mul_eq_num _)
    · obtain ⟨z, hz⟩ := hD j N'
      exact padicNorm_le_one_of_mul_eq_int (Nat.not_dvd_of_pos_of_lt (hD0 j) h1) hz
  have hlt : padicNorm ℓ q < 1 :=
    coeff_top_padicNorm_lt_one hℓ2 (n := n) (r := r) (by omega) (by omega)
      (fun j ↦ α j • pressureSeriesX + m j) (fun j hj N hN ↦ (hbd j hj N hN).1)
      (fun j hj N hN ↦ (hbd j hj N (by nlinarith)).2 hN) h
  have hq1 : padicNorm ℓ q = 1 :=
    padicNorm_rat_eq_one (not_dvd_num_of_lt hq (by omega))
      (Nat.not_dvd_of_pos_of_lt q.den_pos (by omega))
  rw [hq1] at hlt
  exact lt_irrefl 1 hlt

/-- If `Σ_{j ≤ n} κ^j (α_j Y₀ + m_j) = 0` with rational `α_j` and series `m_j` of bounded
denominators, then every `α_j` and every `m_j` vanishes. -/
theorem ladic_independence (n : ℕ) (α : ℕ → ℚ) (m : ℕ → PowerSeries ℚ)
    (hm : ∀ j, HasBoundedDenoms (m j))
    (h : ∑ j ∈ Finset.range (n + 1), artanhSeries ^ j * (α j • pressureSeriesX + m j) = 0) :
    ∀ j ∈ Finset.range (n + 1), α j = 0 ∧ m j = 0 := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul] at h
    intro j hj
    rw [Finset.mem_range, Nat.lt_one_iff] at hj
    subst hj
    exact smul_pressure_add_eq_zero (hm 0) h
  | succ n ih =>
    have htop := top_term_eq_zero n α m hm h
    obtain ⟨ha, hm0⟩ := smul_pressure_add_eq_zero (hm (n + 1)) htop
    rw [Finset.sum_range_succ, htop, mul_zero, add_zero] at h
    intro j hj
    by_cases hjn : j = n + 1
    · subst hjn
      exact ⟨ha, hm0⟩
    · exact ih h j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))

end Ising3D
