import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAB: the product coefficients `c_n` of a formal unit (tex 3959-3977)

For a real sequence `b_1, b_2, …` the product coefficients `c_n` are defined by the divisor
recursion `n c_n = b_n - ∑_{m ∣ n, m < n} m c_m^{n/m}` (the scaled form of
`field:product-recursion` of `cubic_ising_onsager.tex`). This file proves, by formal algebra
only:

* the divisor relation `b_N = ∑_{n ∣ N} n c_n^{N/n}` and the uniqueness of `c`;
* the formal factorisation: a power series `g` with `g(0) = 1` and `x g' = -(∑ b_n x^n) g`
  (that is, `g = exp(-∑ b_n x^n/n)`) agrees with `∏_{n ≤ R} (1 - c_n x^n)` through degree `R`;
* the removal lemma (tex 3973): dividing a unit with nonpositive positive-degree coefficients by
  its first factor `1 - c x^m` keeps the coefficients nonpositive;
* hence `c_n ≥ 0` when the positive-degree coefficients of `g` are nonpositive, and then
  `c_n ≤ b_n/n`.

The factorisation is proved through logarithmic derivatives: the finite product
`P_R = ∏_{n ≤ R} (1 - c_n x^n)` satisfies `x P_R' = -(∑_{n ≤ R} G_n) P_R` with the geometric
series `G_n = ∑_{k ≥ 1} n c_n^k x^{nk}` (`exAB_fac_G`), whose coefficients through degree `R`
are the `b_j` by the divisor relation; a unit is determined through degree `R` by the first `R`
coefficients of its logarithmic derivative (`exAB_fac_unique`).
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-- The product coefficients `c_n` of the sequence `b`: `c_0 = 0` and
`c_n = (1/n) (b_n - ∑_{m ∣ n, m < n} m c_m^{n/m})` for `n ≥ 1` (the recursion
`field:product-recursion`, tex 697-700, for real numbers). The value `b 0` is not used. -/
noncomputable def exAB_c (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ((n : ℝ) + 1)⁻¹ * (b (n + 1) -
      ∑ m ∈ (Nat.properDivisors (n + 1)).attach,
        (m.1 : ℝ) * exAB_c b m.1 ^ ((n + 1) / m.1))
  decreasing_by
    have := Nat.mem_properDivisors.1 m.2
    omega

/-- `c_0 = 0` (a convention; the paper uses `n ≥ 1` only). -/
theorem exAB_c_zero (b : ℕ → ℝ) : exAB_c b 0 = 0 := by
  rw [exAB_c]

/-- The defining recursion: `n c_n = b_n - ∑_{m ∣ n, m < n} m c_m^{n/m}` for `n ≥ 1`. -/
theorem exAB_c_rec (b : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * exAB_c b n = b n - ∑ m ∈ n.properDivisors, (m : ℝ) * exAB_c b m ^ (n / m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [exAB_c, Finset.sum_attach (k + 1).properDivisors
    (fun m => (m : ℝ) * exAB_c b m ^ ((k + 1) / m))]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]

/-- **Divisor relation (tex 716-718, scaled).** `b_N = ∑_{n ∣ N} n c_n^{N/n}` for `N ≥ 1`. -/
theorem exAB_c_divisor (b : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    b N = ∑ n ∈ N.divisors, (n : ℝ) * exAB_c b n ^ (N / n) := by
  rw [← Nat.cons_self_properDivisors (by omega : N ≠ 0), Finset.sum_cons, Nat.div_self hN,
    pow_one, exAB_c_rec b N hN]
  ring

/-- Uniqueness: a sequence satisfying the divisor relation for every `N ≥ 1` is the sequence of
product coefficients (on `n ≥ 1`). -/
theorem exAB_c_unique (b c : ℕ → ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → b N = ∑ n ∈ N.divisors, (n : ℝ) * c n ^ (N / n)) (n : ℕ)
    (hn : 1 ≤ n) : c n = exAB_c b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := h n hn
    rw [← Nat.cons_self_properDivisors (by omega : n ≠ 0), Finset.sum_cons, Nat.div_self hn,
      pow_one] at h1
    have h2 := exAB_c_rec b n hn
    have h3 : ∑ m ∈ n.properDivisors, (m : ℝ) * c m ^ (n / m) =
        ∑ m ∈ n.properDivisors, (m : ℝ) * exAB_c b m ^ (n / m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Nat.mem_properDivisors] at hm
      rw [ih m hm.2 (Nat.pos_of_dvd_of_pos hm.1 hn)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    apply mul_left_cancel₀ hn0
    rw [h2, ← h3]
    linarith

/-- If `b_n = 0` for all `n ≥ 1` then every `c_n` vanishes (the case `K = 0`, tex 3977). -/
theorem exAB_c_eq_zero (b : ℕ → ℝ) (hb : ∀ n : ℕ, 1 ≤ n → b n = 0) (n : ℕ) :
    exAB_c b n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact exAB_c_zero b
    · have h2 := exAB_c_rec b n hn
      rw [hb n hn, Finset.sum_eq_zero, sub_zero] at h2
      · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact (mul_eq_zero.1 h2).resolve_left hn0
      · intro m hm
        rw [Nat.mem_properDivisors] at hm
        rw [ih m hm.2, zero_pow, mul_zero]
        exact (Nat.div_pos (Nat.le_of_lt hm.2) (Nat.pos_of_dvd_of_pos hm.1 hn)).ne'

/-- The geometric series `G_n = ∑_{k ≥ 1} n c_n^k x^{nk}`, i.e. `-x` times the logarithmic
derivative of the factor `1 - c_n x^n`: its `N`-th coefficient is `n c_n^{N/n}` when `N ≠ 0`
and `n ∣ N`, and `0` otherwise. -/
noncomputable def exAB_fac_G (c : ℕ → ℝ) (n : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun N => if N ≠ 0 ∧ n ∣ N then (n : ℝ) * c n ^ (N / n) else 0

/-- The geometric series identity `G_n (1 - c_n x^n) = n c_n x^n` for `n ≥ 1`. -/
theorem exAB_fac_G_mul (c : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    exAB_fac_G c n * (1 - C (c n) * X ^ n) = C ((n : ℝ) * c n) * X ^ n := by
  ext N
  rw [mul_sub, mul_one, map_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_C_mul,
    coeff_X_pow]
  simp only [exAB_fac_G, coeff_mk]
  rcases lt_trichotomy N n with hlt | rfl | hlt
  · have h1 : ¬(N ≠ 0 ∧ n ∣ N) := fun h =>
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) h.2) (by omega)
    have h2 : ¬n ≤ N := by omega
    have h3 : N ≠ n := by omega
    simp only [h1, h2, h3, ↓reduceIte, mul_zero, sub_zero]
  · have h1 : N ≠ 0 ∧ N ∣ N := ⟨by omega, dvd_rfl⟩
    have h2 : ¬(N - N ≠ 0 ∧ N ∣ N - N) := fun h => h.1 (Nat.sub_self N)
    simp only [eq_true h1, h2, le_refl, ↓reduceIte, Nat.div_self hn, pow_one, mul_zero,
      sub_zero, mul_one]
  · have h4 : N ≠ n := by omega
    have h5 : n ≤ N := by omega
    by_cases hd : n ∣ N
    · obtain ⟨q, rfl⟩ := hd
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := by
        rcases q with _ | _ | r
        · omega
        · omega
        · exact ⟨r, rfl⟩
      have e1 : n * (r + 2) / n = r + 2 := Nat.mul_div_cancel_left _ hn
      have e2 : n * (r + 2) - n = n * (r + 1) := by
        have : n * (r + 2) = n * (r + 1) + n := by ring
        omega
      have e3 : n * (r + 1) / n = r + 1 := Nat.mul_div_cancel_left _ hn
      have h1 : n * (r + 2) ≠ 0 ∧ n ∣ n * (r + 2) := ⟨by omega, dvd_mul_right _ _⟩
      have h3 : n * (r + 1) ≠ 0 ∧ n ∣ n * (r + 1) := ⟨by positivity, dvd_mul_right _ _⟩
      simp only [eq_true h1, eq_true h3, h4, h5, e1, e2, e3, ↓reduceIte, mul_zero]
      ring
    · have h1 : ¬(N ≠ 0 ∧ n ∣ N) := fun h => hd h.2
      have h3 : ¬(N - n ≠ 0 ∧ n ∣ N - n) := fun h => hd (by
        have h6 := Nat.dvd_add h.2 (dvd_refl n)
        rwa [Nat.sub_add_cancel h5] at h6)
      simp only [h1, h3, h4, ↓reduceIte, ite_self, mul_zero, sub_zero]

/-- The finite product `P_R = ∏_{n=1}^{R} (1 - c_n x^n)` has constant coefficient `1`. -/
theorem exAB_fac_prod_coeff_zero (c : ℕ → ℝ) (R : ℕ) :
    coeff 0 (∏ n ∈ Finset.Icc 1 R, (1 - C (c n) * X ^ n)) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one fun n hn => ?_
  have hn0 : n ≠ 0 := by
    have := (Finset.mem_Icc.1 hn).1
    omega
  simp [hn0]

/-- Logarithmic derivative of the finite product: `x P_R' = -(∑_{n=1}^{R} G_n) P_R` for
`P_R = ∏_{n=1}^{R} (1 - c_n x^n)`. -/
theorem exAB_fac_prod_deriv (c : ℕ → ℝ) (R : ℕ) :
    X * d⁄dX (∏ n ∈ Finset.Icc 1 R, (1 - C (c n) * X ^ n)) =
      -((∑ n ∈ Finset.Icc 1 R, exAB_fac_G c n) *
        ∏ n ∈ Finset.Icc 1 R, (1 - C (c n) * X ^ n)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hG := exAB_fac_G_mul c (R + 1) (by omega)
    have hF : X * d⁄dX (1 - C (c (R + 1)) * X ^ (R + 1) : PowerSeries ℝ) =
        -(C (((R + 1 : ℕ) : ℝ) * c (R + 1)) * X ^ (R + 1)) := by
      rw [map_sub, derivative_C_mul_X_pow, Nat.add_sub_cancel, pow_succ, mul_comm (c (R + 1))]
      simp
      ring
    rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination (∏ n ∈ Finset.Icc 1 R, (1 - C (c n) * X ^ n)) * hF +
      (1 - C (c (R + 1)) * X ^ (R + 1)) * ih +
      (∏ n ∈ Finset.Icc 1 R, (1 - C (c n) * X ^ n)) * hG

/-- Coefficient form of a logarithmic derivative: if `x P' = -B P` and `B(0) = 0` then
`n P_n = -∑_{j=1}^{n} B_j P_{n-j}` for `n ≥ 1`. -/
theorem exAB_fac_coeff_rec (B P : PowerSeries ℝ) (hB : coeff 0 B = 0)
    (h : X * d⁄dX P = -(B * P)) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * coeff n P = -∑ j ∈ Finset.Icc 1 n, coeff j B * coeff (n - j) P := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := congrArg (coeff (m + 1)) h
  rw [coeff_succ_X_mul, coeff_derivative, map_neg, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
  have h2 : ∑ k ∈ Finset.range (m + 1).succ, coeff k B * coeff (m + 1 - k) P =
      ∑ j ∈ Finset.Icc 1 (m + 1), coeff j B * coeff (m + 1 - j) P := by
    symm
    refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj2 => ?_)
    · rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · have hj0 : j = 0 := by
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc] at hj2
        omega
      rw [hj0, hB, zero_mul]
  rw [← h2, ← h1]
  push_cast
  ring

/-- The coefficients of `B_R = ∑_{n=1}^{R} G_n` in degrees `1 ≤ j ≤ R` are the divisor sums
`∑_{n ∣ j} n c_n^{j/n}`. -/
theorem exAB_fac_coeff_B (c : ℕ → ℝ) (R j : ℕ) (hj : 1 ≤ j) (hjR : j ≤ R) :
    coeff j (∑ n ∈ Finset.Icc 1 R, exAB_fac_G c n) =
      ∑ n ∈ j.divisors, (n : ℝ) * c n ^ (j / n) := by
  rw [map_sum]
  simp only [exAB_fac_G, coeff_mk]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), (Nat.le_of_dvd (by omega) h1).trans hjR⟩,
      h2, h1⟩

/-- The series `B_R = ∑_{n=1}^{R} G_n` has zero constant coefficient. -/
theorem exAB_fac_coeff_B_zero (c : ℕ → ℝ) (R : ℕ) :
    coeff 0 (∑ n ∈ Finset.Icc 1 R, exAB_fac_G c n) = 0 := by
  rw [map_sum]
  simp [exAB_fac_G]

/-- A unit is determined through degree `R` by the first `R` coefficients of its logarithmic
derivative: if `f(0) = f₂(0) = 1`, `n f_n = -∑_{j=1}^{n} β_j f_{n-j}` and
`n f₂_n = -∑_{j=1}^{n} β₂_j f₂_{n-j}` for `n ≥ 1`, and `β_j = β₂_j` for `1 ≤ j ≤ R`, then
`f_k = f₂_k` for `k ≤ R`. -/
theorem exAB_fac_unique (β β2 : ℕ → ℝ) (f f2 : PowerSeries ℝ) (R : ℕ)
    (hf0 : coeff 0 f = 1) (hf20 : coeff 0 f2 = 1)
    (hf : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * coeff n f = -∑ j ∈ Finset.Icc 1 n, β j * coeff (n - j) f)
    (hf2 : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * coeff n f2 = -∑ j ∈ Finset.Icc 1 n, β2 j * coeff (n - j) f2)
    (hβ : ∀ j : ℕ, 1 ≤ j → j ≤ R → β j = β2 j) (k : ℕ) (hk : k ≤ R) :
    coeff k f = coeff k f2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [hf0, hf20]
    · have h1 := hf k hpos
      have h2 := hf2 k hpos
      have hsum : ∑ j ∈ Finset.Icc 1 k, β j * coeff (k - j) f =
          ∑ j ∈ Finset.Icc 1 k, β2 j * coeff (k - j) f2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        rw [hβ j hj.1 (hj.2.trans hk), ih (k - j) (by omega) (by omega)]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [hsum, ← h2] at h1
      exact mul_left_cancel₀ hk0 h1

/-- **Formal factorisation.** Let `g` be a real power series with `g(0) = 1` whose coefficients
satisfy `n g_n = -∑_{j=1}^{n} b_j g_{n-j}` for `n ≥ 1` (the coefficient form of
`x g' = -(∑ b_n x^n) g`, i.e. `g = exp(-∑ b_n x^n/n)`). Then `g` and the finite product
`∏_{n=1}^{R} (1 - c_n x^n)` have the same coefficients through degree `R`. -/
theorem exAB_factor_coeff (b : ℕ → ℝ) (g : PowerSeries ℝ) (h0 : coeff 0 g = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * coeff n g = -∑ j ∈ Finset.Icc 1 n, b j * coeff (n - j) g)
    (R k : ℕ) (hk : k ≤ R) :
    coeff k g = coeff k (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n)) := by
  refine exAB_fac_unique b
    (fun j => coeff j (∑ n ∈ Finset.Icc 1 R, exAB_fac_G (exAB_c b) n)) g _ R h0
    (exAB_fac_prod_coeff_zero (exAB_c b) R) hrec
    (exAB_fac_coeff_rec _ _ (exAB_fac_coeff_B_zero (exAB_c b) R)
      (exAB_fac_prod_deriv (exAB_c b) R)) (fun j hj hjR => ?_) k hk
  rw [exAB_fac_coeff_B (exAB_c b) R j hj hjR]
  exact exAB_c_divisor b j hj

/-- **Removal of a factor (tex 3973).** Let `a` be a real power series with `a_0 = 1`,
`a_k ≤ 0` for `k ≥ 1` and `a_m = -c` with `c ≥ 0`, `m ≥ 1`, and let `h (1 - c x^m) = a`. Then
`h_0 = 1`, `h_k ≤ 0` for all `k ≥ 1`, `h_k = a_k` for `k < m`, and `h_m = 0`. (In the paper `m`
is the degree of the first nonzero coefficient, so `h` has zero coefficients in degrees
`1, …, m`.) -/
theorem exAB_remove_factor (a h : PowerSeries ℝ) (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 ≤ c)
    (ha0 : coeff 0 a = 1) (ham : coeff m a = -c) (hneg : ∀ k : ℕ, 1 ≤ k → coeff k a ≤ 0)
    (hh : h * (1 - C c * X ^ m) = a) :
    coeff 0 h = 1 ∧ (∀ k : ℕ, 1 ≤ k → coeff k h ≤ 0) ∧
      (∀ k : ℕ, k < m → coeff k h = coeff k a) ∧ coeff m h = 0 := by
  have key : ∀ k : ℕ,
      coeff k a = coeff k h - c * (if m ≤ k then coeff (k - m) h else 0) := by
    intro k
    rw [← hh, mul_sub, mul_one, map_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  have hlow : ∀ k : ℕ, k < m → coeff k h = coeff k a := by
    intro k hk
    have h1 := key k
    have h2 : ¬m ≤ k := by omega
    simp only [h2, ↓reduceIte, mul_zero, sub_zero] at h1
    exact h1.symm
  have h0 : coeff 0 h = 1 := by rw [hlow 0 (by omega), ha0]
  have hmid : coeff m h = 0 := by
    have h1 := key m
    simp only [le_refl, ↓reduceIte, Nat.sub_self, h0, mul_one, ham] at h1
    linarith
  refine ⟨h0, fun k hk => ?_, hlow, hmid⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_trichotomy k m with hlt | rfl | hlt
    · rw [hlow k hlt]
      exact hneg k hk
    · exact hmid.le
    · have h1 := key k
      have h2 : m ≤ k := by omega
      simp only [h2, ↓reduceIte] at h1
      have h3 := ih (k - m) (by omega) (by omega)
      have h4 := hneg k hk
      nlinarith [mul_nonneg hc (neg_nonneg.2 h3)]

/-- The quotient `g / P_R` of a unit `g` by the finite product `P_R = ∏_{n=1}^{R} (1 - c_n x^n)`
has constant coefficient `1`. -/
theorem exAB_fac_quot_coeff_zero (c : ℕ → ℝ) (g : PowerSeries ℝ) (h0 : coeff 0 g = 1)
    (R : ℕ) : coeff 0 (g * (∏ n ∈ Finset.Icc 1 R, (1 - C (c n) * X ^ n))⁻¹) = 1 := by
  have h1 := exAB_fac_prod_coeff_zero c R
  rw [coeff_zero_eq_constantCoeff_apply] at h0 h1 ⊢
  rw [map_mul, constantCoeff_inv, h0, h1, inv_one, one_mul]

/-- Under the hypotheses of the formal factorisation, the quotient
`g / ∏_{n=1}^{R} (1 - c_n x^n)` is `1 - c_{R+1} x^{R+1} + O(x^{R+2})`: its coefficient of degree
`R + 1` is `-c_{R+1}`. -/
theorem exAB_fac_quot_coeff_succ (b : ℕ → ℝ) (g : PowerSeries ℝ) (h0 : coeff 0 g = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * coeff n g = -∑ j ∈ Finset.Icc 1 n, b j * coeff (n - j) g) (R : ℕ) :
    coeff (R + 1) (g * (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n))⁻¹) =
      -exAB_c b (R + 1) := by
  have hdvd : (X : PowerSeries ℝ) ^ (R + 2) ∣
      g - ∏ n ∈ Finset.Icc 1 (R + 1), (1 - C (exAB_c b n) * X ^ n) := by
    refine X_pow_dvd_iff.2 fun m hm => ?_
    rw [map_sub, exAB_factor_coeff b g h0 hrec (R + 1) m (by omega), sub_self]
  have hP : (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n)) *
      (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n))⁻¹ = 1 := by
    refine PowerSeries.mul_inv_cancel _ ?_
    rw [← coeff_zero_eq_constantCoeff_apply, exAB_fac_prod_coeff_zero]
    exact one_ne_zero
  have heq : g * (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n))⁻¹ -
      (1 - C (exAB_c b (R + 1)) * X ^ (R + 1)) =
      (g - ∏ n ∈ Finset.Icc 1 (R + 1), (1 - C (exAB_c b n) * X ^ n)) *
        (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n))⁻¹ := by
    rw [Finset.prod_Icc_succ_top (by omega)]
    linear_combination (1 - C (exAB_c b (R + 1)) * X ^ (R + 1)) * hP
  have hdvd2 := Dvd.dvd.mul_right hdvd
    (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n))⁻¹
  rw [← heq] at hdvd2
  have h1 := X_pow_dvd_iff.1 hdvd2 (R + 1) (by omega)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, map_sub, coeff_one, coeff_C_mul, coeff_X_pow]
  simp

/-- Under the hypotheses of the formal factorisation and `g_k ≤ 0` for `k ≥ 1`, every quotient
`g / ∏_{n=1}^{R} (1 - c_n x^n)` has nonpositive coefficients in positive degrees (induction on
`R` with the removal lemma). -/
theorem exAB_fac_quot_nonpos (b : ℕ → ℝ) (g : PowerSeries ℝ) (h0 : coeff 0 g = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * coeff n g = -∑ j ∈ Finset.Icc 1 n, b j * coeff (n - j) g)
    (hneg : ∀ k : ℕ, 1 ≤ k → coeff k g ≤ 0) (R : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      coeff k (g * (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n))⁻¹) ≤ 0 := by
  induction R with
  | zero => simpa using hneg
  | succ R ih =>
    have hB := exAB_fac_quot_coeff_succ b g h0 hrec R
    have hc : 0 ≤ exAB_c b (R + 1) := by
      have h1 := ih (R + 1) (by omega)
      rw [hB] at h1
      linarith
    have hF : (1 - C (exAB_c b (R + 1)) * X ^ (R + 1) : PowerSeries ℝ)⁻¹ *
        (1 - C (exAB_c b (R + 1)) * X ^ (R + 1)) = 1 := by
      refine PowerSeries.inv_mul_cancel _ ?_
      simp
    have hh : g * (∏ n ∈ Finset.Icc 1 (R + 1), (1 - C (exAB_c b n) * X ^ n))⁻¹ *
        (1 - C (exAB_c b (R + 1)) * X ^ (R + 1)) =
        g * (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n))⁻¹ := by
      rw [Finset.prod_Icc_succ_top (by omega), PowerSeries.mul_inv_rev]
      linear_combination (g * (∏ n ∈ Finset.Icc 1 R, (1 - C (exAB_c b n) * X ^ n))⁻¹) * hF
    exact (exAB_remove_factor _ _ (R + 1) (by omega) (exAB_c b (R + 1)) hc
      (exAB_fac_quot_coeff_zero (exAB_c b) g h0 R) hB ih hh).2.1

/-- **Nonnegativity of the product coefficients (tex 3973).** If `g(0) = 1`,
`n g_n = -∑_{j=1}^{n} b_j g_{n-j}` for `n ≥ 1`, and every positive-degree coefficient of `g` is
nonpositive, then `c_n ≥ 0` for every `n`. -/
theorem exAB_c_nonneg_of_series (b : ℕ → ℝ) (g : PowerSeries ℝ) (h0 : coeff 0 g = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * coeff n g = -∑ j ∈ Finset.Icc 1 n, b j * coeff (n - j) g)
    (hneg : ∀ k : ℕ, 1 ≤ k → coeff k g ≤ 0) (n : ℕ) : 0 ≤ exAB_c b n := by
  rcases n with _ | R
  · exact (exAB_c_zero b).ge
  · have h1 := exAB_fac_quot_nonpos b g h0 hrec hneg R (R + 1) (by omega)
    rw [exAB_fac_quot_coeff_succ b g h0 hrec R] at h1
    linarith

/-- **The bound `c_n ≤ b_n/n` (tex 3974-3976).** If all product coefficients are nonnegative
then `c_n ≤ b_n/n` for `n ≥ 1`, by the divisor relation. -/
theorem exAB_c_le_of_nonneg (b : ℕ → ℝ) (hc : ∀ n : ℕ, 0 ≤ exAB_c b n) (n : ℕ)
    (hn : 1 ≤ n) : exAB_c b n ≤ b n / n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [le_div_iff₀ hn0, exAB_c_divisor b n hn, mul_comm]
  have h1 := Finset.single_le_sum (f := fun m : ℕ => (m : ℝ) * exAB_c b m ^ (n / m))
    (fun m _ => mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hc m) _))
    (Nat.mem_divisors_self n (by omega))
  simpa only [Nat.div_self hn, pow_one] using h1

end Ising3D
