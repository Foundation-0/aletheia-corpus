import Ising.Shared.Isotropic.Coupling.LAdicIndependence

/-!
# `κ = artanh x` and the pressure series are algebraically independent over bounded-denominator
series
-/

namespace Ising3D

open PowerSeries Finset.HasAntidiagonal

/-- Convert a natural-power bound into an integer-power bound. -/
theorem padicNorm_le_zpow_of_le_pow {ℓ : ℕ} [Fact ℓ.Prime] {x : ℚ} {a : ℕ} {c : ℤ}
    (hx : padicNorm ℓ x ≤ (ℓ : ℚ) ^ a) (hc : (a : ℤ) ≤ c) : padicNorm ℓ x ≤ (ℓ : ℚ) ^ c := by
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le
  calc _ ≤ (ℓ : ℚ) ^ a := hx
    _ = (ℓ : ℚ) ^ (a : ℤ) := (zpow_natCast _ _).symm
    _ ≤ _ := zpow_le_zpow_right₀ hℓ1 hc

/-- Product bound with integer exponents. -/
theorem padicNorm_mul_le_zpow {ℓ : ℕ} [Fact ℓ.Prime] {x y : ℚ} {a b c : ℤ}
    (hx : padicNorm ℓ x ≤ (ℓ : ℚ) ^ a) (hy : padicNorm ℓ y ≤ (ℓ : ℚ) ^ b) (hc : a + b ≤ c) :
    padicNorm ℓ (x * y) ≤ (ℓ : ℚ) ^ c := by
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  rw [padicNorm.mul]
  calc _ ≤ (ℓ : ℚ) ^ a * (ℓ : ℚ) ^ b :=
        mul_le_mul hx hy (padicNorm.nonneg _) (by positivity)
    _ = (ℓ : ℚ) ^ (a + b) := (zpow_add₀ hℓ0 a b).symm
    _ ≤ _ := zpow_le_zpow_right₀ hℓ1 hc

/-- Isolating one term of a sum: if the term at `a` is within `t` of `M` and every other term is
at most `t`, then the sum is within `t` of `M`. -/
theorem padicNorm_sum_sub_le {ℓ : ℕ} [Fact ℓ.Prime] {α : Type*} [DecidableEq α]
    {s : Finset α} {f : α → ℚ} {a : α} (ha : a ∈ s) {M t : ℚ} (ht : 0 ≤ t)
    (hfa : padicNorm ℓ (f a - M) ≤ t) (hf : ∀ b ∈ s, b ≠ a → padicNorm ℓ (f b) ≤ t) :
    padicNorm ℓ (∑ b ∈ s, f b - M) ≤ t := by
  rw [← Finset.add_sum_erase s f ha, add_sub_right_comm]
  refine padicNorm.nonarchimedean.trans (max_le hfa (padicNorm.sum_le' (fun b hb ↦ ?_) ht))
  obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
  exact hf b hb hne

/-- A number strictly between `t ℓ` and `t ℓ + ℓ` is not a multiple of `ℓ`. -/
theorem not_dvd_of_between {ℓ t N : ℕ} (h1 : t * ℓ < N) (h2 : N < t * ℓ + ℓ) : ¬ ℓ ∣ N := by
  rintro ⟨s, rfl⟩
  have e1 : ℓ * (t + 1) = t * ℓ + ℓ := by ring
  have e2 : ℓ * t = t * ℓ := by ring
  have h3 : t < s := Nat.lt_of_mul_lt_mul_left (a := ℓ) (by omega)
  have h4 : s < t + 1 := Nat.lt_of_mul_lt_mul_left (a := ℓ) (by omega)
  omega

/-! ### Coefficients of `κ ^ j` -/

/-- `|[x^N] κ ^ j|_ℓ ≤ ℓ ^ j` for `N < ℓ²`. -/
theorem coeff_artanh_pow_le_zpow {ℓ : ℕ} [Fact ℓ.Prime] (j : ℕ) {N : ℕ} (hN : N < ℓ * ℓ) :
    padicNorm ℓ (coeff N (artanhSeries ^ j)) ≤ (ℓ : ℚ) ^ (j : ℤ) :=
  padicNorm_le_zpow_of_le_pow (coeff_artanh_pow_le_weak j hN)
    (by exact_mod_cast min_le_left j (N / ℓ))

/-- Below the first pole: `|[x^N] κ ^ j|_ℓ ≤ ℓ ^ (j - 1)` for `N < j ℓ`. -/
theorem coeff_artanh_pow_le_of_lt {ℓ : ℕ} [Fact ℓ.Prime] (j : ℕ) {N : ℕ} (hN : N < ℓ * ℓ)
    (hj : N < j * ℓ) :
    padicNorm ℓ (coeff N (artanhSeries ^ j)) ≤ (ℓ : ℚ) ^ ((j : ℤ) - 1) := by
  have hℓ0 : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have h1 : N / ℓ < j := (Nat.div_lt_iff_lt_mul hℓ0).mpr hj
  have h2 := min_le_right j (N / ℓ)
  exact padicNorm_le_zpow_of_le_pow (coeff_artanh_pow_le_weak j hN) (by omega)

/-- Just above the first pole: `|[x^N] κ ^ j|_ℓ ≤ ℓ ^ (j - 1)` for `j ℓ < N < j ℓ + ℓ`. -/
theorem coeff_artanh_pow_le_of_gt {ℓ : ℕ} [Fact ℓ.Prime] (j : ℕ) {N : ℕ} (hN : N < ℓ * ℓ)
    (h1 : j * ℓ < N) (h2 : N < j * ℓ + ℓ) :
    padicNorm ℓ (coeff N (artanhSeries ^ j)) ≤ (ℓ : ℚ) ^ ((j : ℤ) - 1) := by
  rcases j with _ | j
  · rw [pow_zero, coeff_one]
    split_ifs with h
    · omega
    · rw [padicNorm.zero]
      positivity
  · have hnd : ¬ ℓ ∣ N := not_dvd_of_between h1 h2
    refine padicNorm_le_zpow_of_le_pow (coeff_artanh_pow_le j hN) ?_
    simp only [hnd, ↓reduceIte]
    have := min_le_left j (N / ℓ)
    omega

/-- The leading coefficient: `|[x^{jℓ}] κ ^ j - ℓ^{-j}|_ℓ ≤ ℓ ^ (j - 1)`. -/
theorem coeff_artanh_pow_main_zpow {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (j : ℕ)
    (hj : j + 1 < ℓ) :
    padicNorm ℓ (coeff (j * ℓ) (artanhSeries ^ j) - ((ℓ : ℚ) ^ j)⁻¹) ≤
      (ℓ : ℚ) ^ ((j : ℤ) - 1) := by
  rcases j with _ | j
  · simp
  · exact padicNorm_le_zpow_of_le_pow (coeff_artanh_pow_main hℓ2 j (by omega)) (by omega)

/-! ### Coefficients of `Y₀ ^ k` -/

/-- `|[x^N] Y₀|_ℓ ≤ 1` when `ℓ ∤ N`. -/
theorem coeff_pressureSeriesX_le_one {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ} (hd : ¬ ℓ ∣ N) :
    padicNorm ℓ (coeff N pressureSeriesX) ≤ 1 := by
  obtain ⟨c, hc, -⟩ := exists_gauss_seq
  rw [pressureSeriesX, coeff_mk]
  by_cases hev : Even N
  swap
  · simp only [hev, ↓reduceIte, padicNorm.zero]
    exact zero_le_one
  obtain ⟨k, rfl⟩ := hev
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (dvd_zero ℓ) hd
  have hk2 : (k + k) / 2 = k := by omega
  have hak : coeff k isotropicSeries = (c k : ℚ) * (k : ℚ)⁻¹ := by
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [← hc k]; field_simp
  have hev : Even (k + k) := ⟨k, rfl⟩
  have hdk : ¬ ℓ ∣ k := fun h ↦ hd (dvd_add h h)
  simp only [hev, ↓reduceIte, hk2, hak]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
  · rw [div_eq_mul_inv, padicNorm.mul, padicNorm_inv_nat_eq_one hd, mul_one]
    simpa using padicNorm.of_nat (p := ℓ) 3
  · rw [padicNorm.mul, padicNorm_inv_nat_eq_one hdk, mul_one]
    exact padicNorm.of_int _

/-- `|[x^N] Y₀|_ℓ ≤ ℓ` for `N < ℓ²`, in integer-power form. -/
theorem coeff_pressureSeriesX_le_zpow {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {N : ℕ}
    (hN : N < ℓ * ℓ) : padicNorm ℓ (coeff N pressureSeriesX) ≤ (ℓ : ℚ) ^ (1 : ℤ) := by
  rw [zpow_one]
  exact (coeff_pressureSeriesX_le hℓ2 hN).1

/-- `|[x^N] Y₀|_ℓ ≤ ℓ ^ min 1 (N / 2ℓ)` for `N < ℓ²`. -/
theorem coeff_pressureSeriesX_le_pow {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {N : ℕ}
    (hN : N < ℓ * ℓ) :
    padicNorm ℓ (coeff N pressureSeriesX) ≤ (ℓ : ℚ) ^ min 1 (N / (2 * ℓ)) := by
  have hℓ0 : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  obtain ⟨h1, h0⟩ := coeff_pressureSeriesX_le hℓ2 hN
  by_cases h : N < 2 * ℓ
  · rw [Nat.div_eq_of_lt h]
    simpa using h0 h
  · have : 1 ≤ N / (2 * ℓ) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [min_eq_left this, pow_one]
    exact h1

/-- `|[x^N] Y₀ ^ k|_ℓ ≤ ℓ ^ min k (N / 2ℓ)` for `N < ℓ²`. -/
theorem coeff_pressure_pow_le {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (k : ℕ) {N : ℕ}
    (hN : N < ℓ * ℓ) :
    padicNorm ℓ (coeff N (pressureSeriesX ^ k)) ≤ (ℓ : ℚ) ^ min k (N / (2 * ℓ)) := by
  have hℓ1 : (1 : ℚ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le
  induction k generalizing N with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ pressureSeriesX k, coeff_mul]
    refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
    rw [mem_antidiagonal] at hp
    rw [padicNorm.mul]
    calc _ ≤ (ℓ : ℚ) ^ min k (p.1 / (2 * ℓ)) * (ℓ : ℚ) ^ min 1 (p.2 / (2 * ℓ)) :=
          mul_le_mul (ih (by omega)) (coeff_pressureSeriesX_le_pow hℓ2 (by omega))
            (padicNorm.nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← pow_add, ← hp]
        refine pow_le_pow_right₀ hℓ1 ?_
        have : p.1 / (2 * ℓ) + p.2 / (2 * ℓ) ≤ (p.1 + p.2) / (2 * ℓ) :=
          Nat.div_add_div_le_add_div
        omega

/-- `|[x^N] Y₀ ^ k|_ℓ ≤ ℓ ^ k` for `N < ℓ²`. -/
theorem coeff_pressure_pow_le_zpow {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (k : ℕ) {N : ℕ}
    (hN : N < ℓ * ℓ) : padicNorm ℓ (coeff N (pressureSeriesX ^ k)) ≤ (ℓ : ℚ) ^ (k : ℤ) :=
  padicNorm_le_zpow_of_le_pow (coeff_pressure_pow_le hℓ2 k hN)
    (by exact_mod_cast min_le_left k (N / (2 * ℓ)))

/-- Below the first pole: `|[x^N] Y₀ ^ k|_ℓ ≤ ℓ ^ (k - 1)` for `N < 2 k ℓ`. -/
theorem coeff_pressure_pow_le_of_lt {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (k : ℕ) {N : ℕ}
    (hN : N < ℓ * ℓ) (hk : N < k * (2 * ℓ)) :
    padicNorm ℓ (coeff N (pressureSeriesX ^ k)) ≤ (ℓ : ℚ) ^ ((k : ℤ) - 1) := by
  have hℓ0 : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have h1 : N / (2 * ℓ) < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk
  have h2 := min_le_right k (N / (2 * ℓ))
  exact padicNorm_le_zpow_of_le_pow (coeff_pressure_pow_le hℓ2 k hN) (by omega)

/-- Just above the first pole: `|[x^N] Y₀ ^ k|_ℓ ≤ ℓ ^ (k - 1)` for `2kℓ < N < 2kℓ + ℓ`. -/
theorem coeff_pressure_pow_le_of_gt {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (k : ℕ) {N : ℕ}
    (hN : N < ℓ * ℓ) (h1 : k * (2 * ℓ) < N) (h2 : N < k * (2 * ℓ) + ℓ) :
    padicNorm ℓ (coeff N (pressureSeriesX ^ k)) ≤ (ℓ : ℚ) ^ ((k : ℤ) - 1) := by
  induction k generalizing N with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs with h
    · omega
    · rw [padicNorm.zero]
      positivity
  | succ k ih =>
    have hk2 : (k + 1) * (2 * ℓ) = k * (2 * ℓ) + 2 * ℓ := by ring
    rw [pow_succ pressureSeriesX k, coeff_mul]
    refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
    rw [mem_antidiagonal] at hp
    by_cases ha : p.2 < 2 * ℓ
    · exact padicNorm_mul_le_zpow (coeff_pressure_pow_le_zpow hℓ2 k (by omega))
        (by rw [zpow_zero]; exact (coeff_pressureSeriesX_le hℓ2 (by omega)).2 ha) (by omega)
    by_cases hb : p.2 = 2 * ℓ
    · exact padicNorm_mul_le_zpow (ih (N := p.1) (by omega) (by omega) (by omega))
        (coeff_pressureSeriesX_le_zpow hℓ2 (by omega)) (by omega)
    by_cases hc : p.2 < 2 * ℓ + ℓ
    · exact padicNorm_mul_le_zpow (coeff_pressure_pow_le_zpow hℓ2 k (by omega))
        (by
          rw [zpow_zero]
          exact coeff_pressureSeriesX_le_one (not_dvd_of_between (t := 2) (by omega) hc))
        (by omega)
    · exact padicNorm_mul_le_zpow (coeff_pressure_pow_le_of_lt hℓ2 k (by omega) (by omega))
        (coeff_pressureSeriesX_le_zpow hℓ2 (by omega)) (by omega)

/-- The leading coefficient: `|[x^{2kℓ}] Y₀ ^ k - ([x^{2ℓ}] Y₀) ^ k|_ℓ ≤ ℓ ^ (k - 1)`. -/
theorem coeff_pressure_pow_main {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (k : ℕ)
    (hk : 2 * k < ℓ) :
    padicNorm ℓ (coeff (k * (2 * ℓ)) (pressureSeriesX ^ k) -
      coeff (2 * ℓ) pressureSeriesX ^ k) ≤ (ℓ : ℚ) ^ ((k : ℤ) - 1) := by
  have hℓ0 : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  induction k with
  | zero => simp
  | succ k ih =>
    have hk2 : (k + 1) * (2 * ℓ) = k * (2 * ℓ) + 2 * ℓ := by ring
    have hlt : (k + 1) * (2 * ℓ) < ℓ * ℓ := by nlinarith
    have hmem : (k * (2 * ℓ), 2 * ℓ) ∈ antidiagonal ((k + 1) * (2 * ℓ)) :=
      mem_antidiagonal.mpr hk2.symm
    rw [pow_succ pressureSeriesX k, coeff_mul]
    refine padicNorm_sum_sub_le hmem (by positivity) ?_ (fun p hp hne ↦ ?_)
    · have e : coeff (k * (2 * ℓ)) (pressureSeriesX ^ k) * coeff (2 * ℓ) pressureSeriesX -
          coeff (2 * ℓ) pressureSeriesX ^ (k + 1) =
          (coeff (k * (2 * ℓ)) (pressureSeriesX ^ k) - coeff (2 * ℓ) pressureSeriesX ^ k) *
            coeff (2 * ℓ) pressureSeriesX := by ring
      dsimp only
      rw [e]
      exact padicNorm_mul_le_zpow (ih (by omega))
        (coeff_pressureSeriesX_le_zpow hℓ2 (by omega)) (by omega)
    · rw [mem_antidiagonal] at hp
      have hne' : ¬ (p.1 = k * (2 * ℓ) ∧ p.2 = 2 * ℓ) := fun h ↦ hne (Prod.ext h.1 h.2)
      by_cases ha : p.2 < 2 * ℓ
      · exact padicNorm_mul_le_zpow (coeff_pressure_pow_le_zpow hℓ2 k (by omega))
          (by rw [zpow_zero]; exact (coeff_pressureSeriesX_le hℓ2 (by omega)).2 ha) (by omega)
      · exact padicNorm_mul_le_zpow (coeff_pressure_pow_le_of_lt hℓ2 k (by omega) (by omega))
          (coeff_pressureSeriesX_le_zpow hℓ2 (by omega)) (by omega)

/-- `|[x^{2ℓ}] Y₀|_ℓ = ℓ` for primes `ℓ > 3`. -/
theorem padicNorm_coeff_two_mul_pressureSeriesX {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 3 < ℓ) :
    padicNorm ℓ (coeff (2 * ℓ) pressureSeriesX) = ℓ := by
  have hp : ℓ.Prime := Fact.out
  obtain ⟨c, hc, -, hc1, hgauss, -⟩ := exists_gauss_seq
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
  rw [hY, padicNorm.mul, (padicNorm.int_eq_one_iff _).mpr hdvd, one_mul, Nat.cast_mul,
    mul_inv, padicNorm.mul, padicNorm_inv_prime,
    padicNorm_inv_nat_eq_one (Nat.not_dvd_of_pos_of_lt two_pos (by omega)), one_mul]

/-! ### Coefficients of `κ ^ j Y₀ ^ k` -/

/-- `|[x^N] κ ^ j Y₀ ^ k|_ℓ ≤ ℓ ^ (j + k)` for `N < ℓ²`. -/
theorem coeff_artanh_pressure_le {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (j k : ℕ) {N : ℕ}
    (hN : N < ℓ * ℓ) :
    padicNorm ℓ (coeff N (artanhSeries ^ j * pressureSeriesX ^ k)) ≤
      (ℓ : ℚ) ^ ((j : ℤ) + k) := by
  rw [coeff_mul]
  refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
  rw [mem_antidiagonal] at hp
  exact padicNorm_mul_le_zpow (coeff_artanh_pow_le_zpow j (by omega))
    (coeff_pressure_pow_le_zpow hℓ2 k (by omega)) le_rfl

/-- A term `[x^{N₁}] κ ^ j · [x^{N₂}] Y₀ ^ k` away from the leading position has norm
`≤ ℓ ^ (j + k - 1)`. -/
theorem coeff_artanh_pressure_term_le {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (j k : ℕ)
    {N₁ N₂ : ℕ} (h1 : N₁ < ℓ * ℓ) (h2 : N₂ < ℓ * ℓ)
    (h : N₁ < j * ℓ ∨ (j * ℓ < N₁ ∧ N₁ < j * ℓ + ℓ) ∨ N₂ < k * (2 * ℓ) ∨
      (k * (2 * ℓ) < N₂ ∧ N₂ < k * (2 * ℓ) + ℓ)) :
    padicNorm ℓ (coeff N₁ (artanhSeries ^ j) * coeff N₂ (pressureSeriesX ^ k)) ≤
      (ℓ : ℚ) ^ ((j : ℤ) + k - 1) := by
  rcases h with h | ⟨ha, hb⟩ | h | ⟨ha, hb⟩
  · exact padicNorm_mul_le_zpow (coeff_artanh_pow_le_of_lt j h1 h)
      (coeff_pressure_pow_le_zpow hℓ2 k h2) (by omega)
  · exact padicNorm_mul_le_zpow (coeff_artanh_pow_le_of_gt j h1 ha hb)
      (coeff_pressure_pow_le_zpow hℓ2 k h2) (by omega)
  · exact padicNorm_mul_le_zpow (coeff_artanh_pow_le_zpow j h1)
      (coeff_pressure_pow_le_of_lt hℓ2 k h2 h) (by omega)
  · exact padicNorm_mul_le_zpow (coeff_artanh_pow_le_zpow j h1)
      (coeff_pressure_pow_le_of_gt hℓ2 k h2 ha hb) (by omega)

/-- `|[x^N] κ ^ j Y₀ ^ k|_ℓ ≤ ℓ ^ (j + k - 1)` for `N < j ℓ + 2 k ℓ`. -/
theorem coeff_artanh_pressure_le_of_lt {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (j k : ℕ)
    {N : ℕ} (hN : N < ℓ * ℓ) (hlt : N < j * ℓ + k * (2 * ℓ)) :
    padicNorm ℓ (coeff N (artanhSeries ^ j * pressureSeriesX ^ k)) ≤
      (ℓ : ℚ) ^ ((j : ℤ) + k - 1) := by
  rw [coeff_mul]
  refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
  rw [mem_antidiagonal] at hp
  exact coeff_artanh_pressure_term_le hℓ2 j k (by omega) (by omega) (by omega)

/-- `|[x^N] κ ^ j Y₀ ^ k|_ℓ ≤ ℓ ^ (j + k - 1)` for `j ℓ + 2 k ℓ < N < j ℓ + 2 k ℓ + ℓ`. -/
theorem coeff_artanh_pressure_le_of_gt {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (j k : ℕ)
    {N : ℕ} (hN : N < ℓ * ℓ) (h1 : j * ℓ + k * (2 * ℓ) < N)
    (h2 : N < j * ℓ + k * (2 * ℓ) + ℓ) :
    padicNorm ℓ (coeff N (artanhSeries ^ j * pressureSeriesX ^ k)) ≤
      (ℓ : ℚ) ^ ((j : ℤ) + k - 1) := by
  rw [coeff_mul]
  refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
  rw [mem_antidiagonal] at hp
  exact coeff_artanh_pressure_term_le hℓ2 j k (by omega) (by omega) (by omega)

/-- The leading coefficient of `κ ^ j Y₀ ^ k` is within `ℓ ^ (j + k - 1)` of
`ℓ^{-j} ([x^{2ℓ}] Y₀) ^ k`. -/
theorem coeff_artanh_pressure_main {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (j k : ℕ)
    (hj : j + 1 < ℓ) (hk : 2 * k < ℓ) (hN : j * ℓ + k * (2 * ℓ) < ℓ * ℓ) :
    padicNorm ℓ (coeff (j * ℓ + k * (2 * ℓ)) (artanhSeries ^ j * pressureSeriesX ^ k) -
      ((ℓ : ℚ) ^ j)⁻¹ * coeff (2 * ℓ) pressureSeriesX ^ k) ≤ (ℓ : ℚ) ^ ((j : ℤ) + k - 1) := by
  have hmem : (j * ℓ, k * (2 * ℓ)) ∈ antidiagonal (j * ℓ + k * (2 * ℓ)) :=
    mem_antidiagonal.mpr rfl
  rw [coeff_mul]
  refine padicNorm_sum_sub_le hmem (by positivity) ?_ (fun p hp hne ↦ ?_)
  · have e : coeff (j * ℓ) (artanhSeries ^ j) * coeff (k * (2 * ℓ)) (pressureSeriesX ^ k) -
        ((ℓ : ℚ) ^ j)⁻¹ * coeff (2 * ℓ) pressureSeriesX ^ k =
        (coeff (j * ℓ) (artanhSeries ^ j) - ((ℓ : ℚ) ^ j)⁻¹) *
          coeff (k * (2 * ℓ)) (pressureSeriesX ^ k) +
        ((ℓ : ℚ) ^ j)⁻¹ * (coeff (k * (2 * ℓ)) (pressureSeriesX ^ k) -
          coeff (2 * ℓ) pressureSeriesX ^ k) := by ring
    dsimp only
    rw [e]
    refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
    · exact padicNorm_mul_le_zpow (coeff_artanh_pow_main_zpow hℓ2 j hj)
        (coeff_pressure_pow_le_zpow hℓ2 k (by omega)) (by omega)
    · refine padicNorm_mul_le_zpow (a := (j : ℤ)) ?_ (coeff_pressure_pow_main hℓ2 k hk)
        (by omega)
      rw [padicNorm_inv_prime_pow, zpow_natCast]
  · rw [mem_antidiagonal] at hp
    have hne' : ¬ (p.1 = j * ℓ ∧ p.2 = k * (2 * ℓ)) := fun h ↦ hne (Prod.ext h.1 h.2)
    exact coeff_artanh_pressure_term_le hℓ2 j k (by omega) (by omega) (by omega)

/-! ### The independence theorem -/

/-- All coefficients of `f` are `ℓ`-integral for every sufficiently large prime `ℓ`. -/
def HasFinitelyManyPrimeDenoms (f : PowerSeries ℚ) : Prop :=
  ∃ B : ℕ, ∀ ℓ : ℕ, ℓ.Prime → B < ℓ → ∀ n : ℕ, padicNorm ℓ (PowerSeries.coeff n f) ≤ 1

/-- A series with bounded denominators has only finitely many primes in its denominators. -/
theorem hasFinitelyManyPrimeDenoms_of_hasBoundedDenoms {f : PowerSeries ℚ}
    (hf : HasBoundedDenoms f) : HasFinitelyManyPrimeDenoms f := by
  obtain ⟨D, hD0, hD⟩ := hf
  refine ⟨D, fun ℓ hp hDℓ N ↦ ?_⟩
  have := Fact.mk hp
  obtain ⟨z, hz⟩ := hD N
  exact padicNorm_le_one_of_mul_eq_int (Nat.not_dvd_of_pos_of_lt hD0 hDℓ) hz

/-- The independence lemma under the weaker hypothesis that each `m_{j,k}` has only finitely many
primes in its denominators (coefficients in `ℤ[1/N]`). -/
theorem ladic_independence_of_finitelyManyPrimeDenoms (n : ℕ) (m : ℕ → ℕ → PowerSeries ℚ)
    (hm : ∀ j k, HasFinitelyManyPrimeDenoms (m j k))
    (h : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      artanhSeries ^ j * pressureSeriesX ^ k * m j k = 0) :
    ∀ j ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1), m j k = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨j₁, hj₁, k₁, hk₁, hm₁⟩ := hne
  set R := Finset.range (n + 1) ×ˢ Finset.range (n + 1) with hR
  have hmemR : ∀ j k, j < n + 1 → k < n + 1 → (j, k) ∈ R := fun j k hj hk ↦
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hk⟩
  obtain ⟨⟨j₀, k₀⟩, hmem, hmax⟩ := (R.filter (fun p ↦ m p.1 p.2 ≠ 0)).exists_max_image
    (fun p ↦ (p.1 + p.2) * (n + 2) + (n - p.2))
    ⟨(j₁, k₁), Finset.mem_filter.mpr
      ⟨hmemR j₁ k₁ (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hk₁), hm₁⟩⟩
  obtain ⟨hR₀, hm₀⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hj₀, hk₀⟩ := Finset.mem_product.mp hR₀
  rw [Finset.mem_range] at hj₀ hk₀
  have hord : ∀ j k, j < n + 1 → k < n + 1 → m j k ≠ 0 →
      j + k < j₀ + k₀ ∨ (j + k = j₀ + k₀ ∧ k₀ ≤ k) := by
    intro j k hj hk hmjk
    have hle := hmax (j, k) (Finset.mem_filter.mpr ⟨hmemR j k hj hk, hmjk⟩)
    dsimp only at hle
    rcases Nat.lt_trichotomy (j + k) (j₀ + k₀) with hlt | heq | hgt
    · exact Or.inl hlt
    · rw [heq] at hle
      exact Or.inr ⟨heq, by omega⟩
    · have h1 : (j₀ + k₀ + 1) * (n + 2) ≤ (j + k) * (n + 2) := Nat.mul_le_mul_right _ hgt
      have h2 : (j₀ + k₀ + 1) * (n + 2) = (j₀ + k₀) * (n + 2) + (n + 2) := by ring
      omega
  apply hm₀
  ext r
  rw [map_zero]
  by_contra hq
  set q := coeff r (m j₀ k₀) with hqdef
  choose B hB using hm
  obtain ⟨ℓ, hℓB, hp⟩ := Nat.exists_infinite_primes
    (r + 3 * n + 5 + q.num.natAbs + q.den + ∑ p ∈ R, B p.1 p.2)
  have := Fact.mk hp
  have hℓ0 : 0 < ℓ := hp.pos
  have hℓ1 : (1 : ℚ) < ℓ := by exact_mod_cast hp.one_lt
  have hℓ2 : ℓ ≠ 2 := by omega
  have hmle : ∀ j k, j < n + 1 → k < n + 1 → ∀ N,
      padicNorm ℓ (coeff N (m j k)) ≤ (ℓ : ℚ) ^ (0 : ℤ) := by
    intro j k hj hk N
    have hsum := Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ B p.1 p.2)
      (fun i _ ↦ Nat.zero_le _) (hmemR j k hj hk)
    dsimp only at hsum
    rw [zpow_zero]
    exact hB j k ℓ hp (by omega) N
  have hNℓ : j₀ * ℓ + k₀ * (2 * ℓ) + ℓ ≤ ℓ * ℓ := by
    have h1 : (j₀ + 2 * k₀ + 1) * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right _ (by omega)
    have h2 : (j₀ + 2 * k₀ + 1) * ℓ = j₀ * ℓ + k₀ * (2 * ℓ) + ℓ := by ring
    omega
  set N := j₀ * ℓ + k₀ * (2 * ℓ) + r with hNdef
  have hc : ∑ p ∈ R, coeff N (artanhSeries ^ p.1 * pressureSeriesX ^ p.2 * m p.1 p.2) = 0 := by
    rw [Finset.sum_product]
    simpa only [map_sum, map_zero] using congrArg (coeff N) h
  set M := ((ℓ : ℚ) ^ j₀)⁻¹ * coeff (2 * ℓ) pressureSeriesX ^ k₀ * q with hMdef
  have key : padicNorm ℓ (∑ p ∈ R,
      coeff N (artanhSeries ^ p.1 * pressureSeriesX ^ p.2 * m p.1 p.2) - M) ≤
      (ℓ : ℚ) ^ ((j₀ : ℤ) + k₀ - 1) := by
    refine padicNorm_sum_sub_le hR₀ (by positivity) ?_ (fun b hb hne ↦ ?_)
    · dsimp only
      have hmem' : (j₀ * ℓ + k₀ * (2 * ℓ), r) ∈ antidiagonal N := mem_antidiagonal.mpr rfl
      rw [coeff_mul]
      refine padicNorm_sum_sub_le hmem' (by positivity) ?_ (fun p hp hne' ↦ ?_)
      · dsimp only
        rw [← hqdef]
        have e : coeff (j₀ * ℓ + k₀ * (2 * ℓ)) (artanhSeries ^ j₀ * pressureSeriesX ^ k₀) * q -
            M = (coeff (j₀ * ℓ + k₀ * (2 * ℓ)) (artanhSeries ^ j₀ * pressureSeriesX ^ k₀) -
              ((ℓ : ℚ) ^ j₀)⁻¹ * coeff (2 * ℓ) pressureSeriesX ^ k₀) * q := by
          rw [hMdef]; ring
        rw [e]
        exact padicNorm_mul_le_zpow
          (coeff_artanh_pressure_main hℓ2 j₀ k₀ (by omega) (by omega) (by omega))
          (hmle j₀ k₀ hj₀ hk₀ r) (by omega)
      · rw [mem_antidiagonal] at hp
        have hne'' : p.1 ≠ j₀ * ℓ + k₀ * (2 * ℓ) := fun h1 ↦
          hne' (Prod.ext h1 (show p.2 = r by omega))
        rcases Nat.lt_or_gt_of_ne hne'' with hlt | hgt
        · exact padicNorm_mul_le_zpow (coeff_artanh_pressure_le_of_lt hℓ2 j₀ k₀ (by omega) hlt)
            (hmle j₀ k₀ hj₀ hk₀ p.2) (by omega)
        · exact padicNorm_mul_le_zpow
            (coeff_artanh_pressure_le_of_gt hℓ2 j₀ k₀ (by omega) hgt (by omega))
            (hmle j₀ k₀ hj₀ hk₀ p.2) (by omega)
    · obtain ⟨j, k⟩ := b
      obtain ⟨hj, hk⟩ := Finset.mem_product.mp hb
      rw [Finset.mem_range] at hj hk
      dsimp only
      by_cases hz : m j k = 0
      · rw [hz, mul_zero, map_zero, padicNorm.zero]
        positivity
      rw [coeff_mul]
      refine padicNorm.sum_le' (fun p hp ↦ ?_) (by positivity)
      rw [mem_antidiagonal] at hp
      rcases hord j k hj hk hz with hlt | ⟨heq, hkk⟩
      · exact padicNorm_mul_le_zpow (coeff_artanh_pressure_le hℓ2 j k (by omega))
          (hmle j k hj hk p.2) (by omega)
      · have hkk' : k₀ < k := by
          rcases Nat.lt_or_ge k₀ k with h' | h'
          · exact h'
          · exact absurd (Prod.ext (show j = j₀ by omega) (show k = k₀ by omega)) hne
        have h1 : (j₀ + 2 * k₀ + 1) * ℓ ≤ (j + 2 * k) * ℓ := Nat.mul_le_mul_right _ (by omega)
        have h2 : (j₀ + 2 * k₀ + 1) * ℓ = j₀ * ℓ + k₀ * (2 * ℓ) + ℓ := by ring
        have h3 : (j + 2 * k) * ℓ = j * ℓ + k * (2 * ℓ) := by ring
        exact padicNorm_mul_le_zpow (coeff_artanh_pressure_le_of_lt hℓ2 j k (by omega) (by omega))
          (hmle j k hj hk p.2) (by omega)
  rw [hc, zero_sub, padicNorm.neg] at key
  have hq1 : padicNorm ℓ q = 1 :=
    padicNorm_rat_eq_one (not_dvd_num_of_lt hq (by omega))
      (Nat.not_dvd_of_pos_of_lt q.den_pos (by omega))
  have hM : padicNorm ℓ M = (ℓ : ℚ) ^ ((j₀ + k₀ : ℕ) : ℤ) := by
    rw [hMdef, padicNorm.mul, padicNorm.mul, padicNorm_inv_prime_pow,
      IsAbsoluteValue.abv_pow (padicNorm ℓ), padicNorm_coeff_two_mul_pressureSeriesX (by omega),
      hq1, mul_one, zpow_natCast, pow_add]
  rw [hM] at key
  have hlt := zpow_lt_zpow_right₀ hℓ1 (show (j₀ : ℤ) + k₀ - 1 < ((j₀ + k₀ : ℕ) : ℤ) by omega)
  linarith

/-- If `Σ_{j,k ≤ n} κ^j Y₀^k m_{j,k} = 0` with all `m_{j,k}` of bounded denominators, then every
`m_{j,k}` vanishes. -/
theorem ladic_independence_general (n : ℕ) (m : ℕ → ℕ → PowerSeries ℚ)
    (hm : ∀ j k, HasBoundedDenoms (m j k))
    (h : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      artanhSeries ^ j * pressureSeriesX ^ k * m j k = 0) :
    ∀ j ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1), m j k = 0 :=
  ladic_independence_of_finitelyManyPrimeDenoms n m
    (fun j k ↦ hasFinitelyManyPrimeDenoms_of_hasBoundedDenoms (hm j k)) h

end Ising3D
