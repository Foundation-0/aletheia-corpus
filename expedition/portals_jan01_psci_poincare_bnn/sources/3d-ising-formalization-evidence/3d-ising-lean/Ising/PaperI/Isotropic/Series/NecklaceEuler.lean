import Ising.Shared.Lattice.Periods.CubicPhiMain

/-!
# Euler products for the lattice return product

For a family of exponents `b : ℕ → ℕ` with `u_m = Σ_{ℓ ∣ m} ℓ b_ℓ` for every `m ≥ 1`, where
`u_m = cubicReturn m` counts the closed walks of length `m` on `ℤ³`, the lattice return product
is the Euler product `Φ(t) = Π_{ℓ ≥ 1} (1 - t^ℓ)^{b_ℓ}` coefficientwise
(`combR_neck_euler`): below order `N + 1` the coefficients of `Φ` are those of the finite
product over `1 ≤ ℓ ≤ N`.

The proof compares logarithmic derivatives: `t ((1 - t^ℓ)^b)' = -(b ℓ Σ_{k ≥ 1} t^{kℓ})
(1 - t^ℓ)^b` (`combR_neck_logDeriv_factor`), logarithmic derivatives of products add
(`combR_neck_logDeriv_prod`), and the datum of the product agrees with `Σ_{m ≥ 1} u_m t^m` below
order `N + 1`; `cubicPhi_logDeriv_congr` then compares coefficients.
-/

open PowerSeries

namespace Ising3D

/-- The series `Σ_{k ≥ 1} t^{kℓ}`. -/
noncomputable def combR_neckGeom (ℓ : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦ if ℓ ∣ m ∧ m ≠ 0 then 1 else 0

/-- `(Σ_{k ≥ 1} t^{kℓ}) (1 - t^ℓ) = t^ℓ` for `ℓ ≥ 1`. -/
theorem combR_neckGeom_mul {ℓ : ℕ} (hℓ : 0 < ℓ) :
    combR_neckGeom ℓ * (1 - X ^ ℓ) = X ^ ℓ := by
  ext m
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X_pow, combR_neckGeom]
  simp only [coeff_mk]
  rcases lt_trichotomy m ℓ with hm | rfl | hm
  · have h1 : ¬(ℓ ∣ m ∧ m ≠ 0) := fun h ↦
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1) (by omega)
    simp [h1, show ¬ℓ ≤ m by omega, hm.ne]
  · simp [hℓ.ne']
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm.le
    have hr : r ≠ 0 := by omega
    have h1 : ℓ ∣ ℓ + r ↔ ℓ ∣ r := Nat.dvd_add_self_left
    simp [h1, hr]

/-- The logarithmic derivative of one Euler factor:
`t ((1 - t^ℓ)^b)' = -(b ℓ Σ_{k ≥ 1} t^{kℓ}) (1 - t^ℓ)^b` for `ℓ ≥ 1`. -/
theorem combR_neck_logDeriv_factor {ℓ : ℕ} (hℓ : 0 < ℓ) (b : ℕ) :
    X * derivative ((1 - X ^ ℓ : PowerSeries ℤ) ^ b) =
      -((b : PowerSeries ℤ) * ((ℓ : PowerSeries ℤ) * combR_neckGeom ℓ)) *
        (1 - X ^ ℓ : PowerSeries ℤ) ^ b := by
  refine cubicPhi_logDeriv_pow ?_ b
  ext m
  rw [cubicPhi_coeff_X_mul_derivative, neg_mul, mul_assoc, combR_neckGeom_mul hℓ, map_neg,
    coeff_natCast_mul, map_sub, coeff_X_pow, coeff_one]
  by_cases hm : m = ℓ
  · subst hm
    simp [hℓ.ne']
  · by_cases h0 : m = 0
    · subst h0
      simp [hm]
    · simp [hm, h0]

/-- Logarithmic derivatives of finite products add. -/
theorem combR_neck_logDeriv_prod {ι : Type*} (s : Finset ι) (G V : ι → PowerSeries ℤ)
    (h : ∀ i ∈ s, X * derivative (G i) = -V i * G i) :
    X * derivative (∏ i ∈ s, G i) = -(∑ i ∈ s, V i) * ∏ i ∈ s, G i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    linear_combination (∏ i ∈ s, G i) * h1 + G a * h2

/-- The coefficients of the datum `Σ_{1 ≤ ℓ ≤ N} b_ℓ ℓ Σ_{k ≥ 1} t^{kℓ}` of the finite Euler
product: for `1 ≤ m ≤ N` the coefficient of `t^m` is `Σ_{ℓ ∣ m} ℓ b_ℓ`. -/
theorem combR_neck_datum_coeff (b : ℕ → ℕ) (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) :
    coeff m (∑ ℓ ∈ Finset.Icc 1 N,
        (b ℓ : PowerSeries ℤ) * ((ℓ : PowerSeries ℤ) * combR_neckGeom ℓ)) =
      ∑ ℓ ∈ m.divisors, ((ℓ * b ℓ : ℕ) : ℤ) := by
  rw [map_sum]
  simp only [coeff_natCast_mul, combR_neckGeom, coeff_mk]
  have hfil : (Finset.Icc 1 N).filter (fun ℓ ↦ ℓ ∣ m) = m.divisors := by
    ext ℓ
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨-, hd⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, -⟩
      have := Nat.le_of_dvd (by omega) hd
      have := Nat.pos_of_dvd_of_pos hd (by omega)
      exact ⟨⟨by omega, by omega⟩, hd⟩
  rw [← hfil, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hd : ℓ ∣ m
  · simp [hd, show m ≠ 0 by omega, mul_comm]
  · simp [hd]

/-- **The Euler product of the lattice return product**, coefficientwise: if
`u_m = Σ_{ℓ ∣ m} ℓ b_ℓ` for every `m ≥ 1`, then for `n ≤ N` the coefficient of `t^n` in `Φ`
equals that in `Π_{1 ≤ ℓ ≤ N} (1 - t^ℓ)^{b_ℓ}`. -/
theorem combR_neck_euler (b : ℕ → ℕ)
    (hb : ∀ m, 1 ≤ m → cubicReturn m = ∑ ℓ ∈ m.divisors, ℓ * b ℓ) (N n : ℕ) (hn : n ≤ N) :
    coeff n cubicPhi =
      coeff n (∏ ℓ ∈ Finset.Icc 1 N, (1 - X ^ ℓ : PowerSeries ℤ) ^ b ℓ) := by
  have hP := combR_neck_logDeriv_prod (Finset.Icc 1 N)
    (fun ℓ ↦ (1 - X ^ ℓ : PowerSeries ℤ) ^ b ℓ)
    (fun ℓ ↦ (b ℓ : PowerSeries ℤ) * ((ℓ : PowerSeries ℤ) * combR_neckGeom ℓ))
    (fun ℓ hℓ ↦ combR_neck_logDeriv_factor (by simp at hℓ; omega) (b ℓ))
  refine cubicPhi_logDeriv_congr (N + 1) ?_ ?_ ?_ cubicPhi_derivative hP ?_ n (by omega)
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  · rw [← coeff_zero_eq_constantCoeff_apply, map_sum]
    simp [combR_neckGeom, coeff_natCast_mul]
  · intro m hm
    rw [coeff_mk]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [map_sum]
      simp [combR_neckGeom, coeff_natCast_mul]
    · simp only [hm0.ne', ↓reduceIte]
      rw [combR_neck_datum_coeff b N m hm0 (by omega), hb m hm0]
      push_cast
      rfl
  · rw [cubicPhi_constantCoeff, map_prod]
    refine (Finset.prod_eq_one fun ℓ hℓ ↦ ?_).symm
    have : ℓ ≠ 0 := by simp at hℓ; omega
    simp [this]

end Ising3D
