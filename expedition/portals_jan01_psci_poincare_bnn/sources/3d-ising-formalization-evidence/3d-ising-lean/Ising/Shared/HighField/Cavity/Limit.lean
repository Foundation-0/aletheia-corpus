import Ising.Shared.HighField.Cavity.Factor

/-!
# The cavity equations: the formal limit of the depth recursion (stage K4a, part 3)

Pure power-series algebra.  Let `τ_m` (the occupation series of the root of a branch of depth
`m`) and `ρ_m` (the occupation series of the root of the ball of radius `m`) satisfy
`τ_{m+1} = (1 - τ_{m+1}) X (1 + (β-1) τ_m)^d`, `ρ_{m+1} = (1 - ρ_{m+1}) X (1 + (β-1) τ_m)^{d+1}`,
and let `ρ ≡ ρ_m mod X^{m+2}`.  Then:

* `blockEq_cav_limit_step`: the recursion contracts, `τ_{m+1} ≡ τ_m mod X^{m+1}`;
* the diagonal series `σ = Σ_n [Xⁿ] τ_n Xⁿ` (`blockEq_cav_limit_diag`) satisfies
  `σ ≡ τ_m mod X^{m+1}`, hence `σ = (1 - σ) X (1 + (β-1) σ)^d` and
  `ρ = (1 - ρ) X (1 + (β-1) σ)^{d+1}` (`blockEq_cav_limit_fix`);
* with `t = σ/(1 - σ)`: `t (1 + t)^d = X (1 + β t)^d` and
  `ρ (1 + t)^{d+1} = (1 - ρ) X (1 + β t)^{d+1}` (`blockEq_cav_limit`).
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- Two series congruent modulo `X^m` have the same image in the quotient by `(X^m)`. -/
theorem blockEq_cav_limit_mk_eq {m : ℕ} {a b : ℝ⟦X⟧} (h : (PowerSeries.X : ℝ⟦X⟧) ^ m ∣ a - b) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ m}) a =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ m}) b :=
  Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)

/-- A series divisible by every power of `X` vanishes. -/
theorem blockEq_cav_limit_eq_zero {E : ℝ⟦X⟧} (h : ∀ m : ℕ, (PowerSeries.X : ℝ⟦X⟧) ^ (m + 1) ∣ E) :
    E = 0 := by
  ext k
  rw [map_zero]
  exact PowerSeries.X_pow_dvd_iff.mp (h k) k (Nat.lt_succ_self k)

/-- **Contraction.** The depth recursion `τ_{m+1} = (1 - τ_{m+1}) X (1 + (β-1) τ_m)^d` gains
one order at every step: `τ_{m+1} ≡ τ_m mod X^{m+1}`. -/
theorem blockEq_cav_limit_step (β : ℝ) (d : ℕ) (τ : ℕ → ℝ⟦X⟧)
    (h0 : ∀ m, (PowerSeries.X : ℝ⟦X⟧) ∣ τ m)
    (hτ : ∀ m, τ (m + 1) =
      (1 - τ (m + 1)) * PowerSeries.X * (1 + PowerSeries.C (β - 1) * τ m) ^ d) (m : ℕ) :
    (PowerSeries.X : ℝ⟦X⟧) ^ (m + 1) ∣ τ (m + 1) - τ m := by
  induction m with
  | zero =>
    rw [zero_add, pow_one]
    exact dvd_sub (h0 1) (h0 0)
  | succ m ih =>
    have key : (τ (m + 2) - τ (m + 1)) *
        (1 + PowerSeries.X * (1 + PowerSeries.C (β - 1) * τ (m + 1)) ^ d) =
        PowerSeries.X * ((1 + PowerSeries.C (β - 1) * τ (m + 1)) ^ d -
          (1 + PowerSeries.C (β - 1) * τ m) ^ d) * (1 - τ (m + 1)) := by
      linear_combination hτ (m + 1) - hτ m
    have hu : IsUnit (1 + PowerSeries.X * (1 + PowerSeries.C (β - 1) * τ (m + 1)) ^ d :
        ℝ⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    have h1 : (PowerSeries.X : ℝ⟦X⟧) ^ (m + 1) ∣
        (1 + PowerSeries.C (β - 1) * τ (m + 1)) ^ d - (1 + PowerSeries.C (β - 1) * τ m) ^ d := by
      refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ d)
      have : (1 + PowerSeries.C (β - 1) * τ (m + 1)) - (1 + PowerSeries.C (β - 1) * τ m) =
          PowerSeries.C (β - 1) * (τ (m + 1) - τ m) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right ih _
    rw [← hu.dvd_mul_right, key, pow_succ' _ (m + 1)]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ h1) _

/-- The contraction telescopes: `τ_{m+k} ≡ τ_m mod X^{m+1}`. -/
theorem blockEq_cav_limit_tele (β : ℝ) (d : ℕ) (τ : ℕ → ℝ⟦X⟧)
    (h0 : ∀ m, (PowerSeries.X : ℝ⟦X⟧) ∣ τ m)
    (hτ : ∀ m, τ (m + 1) =
      (1 - τ (m + 1)) * PowerSeries.X * (1 + PowerSeries.C (β - 1) * τ m) ^ d) (m k : ℕ) :
    (PowerSeries.X : ℝ⟦X⟧) ^ (m + 1) ∣ τ (m + k) - τ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := blockEq_cav_limit_step β d τ h0 hτ (m + k)
    have h2 : (PowerSeries.X : ℝ⟦X⟧) ^ (m + 1) ∣ τ (m + k + 1) - τ (m + k) :=
      dvd_trans (pow_dvd_pow _ (by omega)) h1
    have h3 : τ (m + (k + 1)) - τ m = (τ (m + k + 1) - τ (m + k)) + (τ (m + k) - τ m) := by
      rw [← add_assoc]
      ring
    rw [h3]
    exact dvd_add h2 ih

/-- The diagonal series `σ = Σ_n [Xⁿ] τ_n Xⁿ` of a sequence of power series. -/
def blockEq_cav_limit_diag (τ : ℕ → ℝ⟦X⟧) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (τ n)

/-- The diagonal series of a contracting recursion is its limit: `σ ≡ τ_m mod X^{m+1}`. -/
theorem blockEq_cav_limit_diag_dvd (β : ℝ) (d : ℕ) (τ : ℕ → ℝ⟦X⟧)
    (h0 : ∀ m, (PowerSeries.X : ℝ⟦X⟧) ∣ τ m)
    (hτ : ∀ m, τ (m + 1) =
      (1 - τ (m + 1)) * PowerSeries.X * (1 + PowerSeries.C (β - 1) * τ m) ^ d) (m : ℕ) :
    (PowerSeries.X : ℝ⟦X⟧) ^ (m + 1) ∣ blockEq_cav_limit_diag τ - τ m := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  have h1 := blockEq_cav_limit_tele β d τ h0 hτ k (m - k)
  have h2 := PowerSeries.X_pow_dvd_iff.mp h1 k (Nat.lt_succ_self k)
  have h3 : k + (m - k) = m := by omega
  rw [h3, map_sub, sub_eq_zero] at h2
  rw [map_sub, blockEq_cav_limit_diag, PowerSeries.coeff_mk, h2, sub_self]

/-- **The limit equations.** The diagonal series `σ` of the depth recursion satisfies
`σ = (1 - σ) X (1 + (β-1) σ)^d`, and a series `ρ` with `ρ ≡ ρ_m mod X^{m+2}`, where
`ρ_{m+1} = (1 - ρ_{m+1}) X (1 + (β-1) τ_m)^{d+1}`, satisfies
`ρ = (1 - ρ) X (1 + (β-1) σ)^{d+1}`. -/
theorem blockEq_cav_limit_fix (β : ℝ) (d : ℕ) (τ ρs : ℕ → ℝ⟦X⟧) (ρ : ℝ⟦X⟧)
    (h0 : ∀ m, (PowerSeries.X : ℝ⟦X⟧) ∣ τ m)
    (hτ : ∀ m, τ (m + 1) =
      (1 - τ (m + 1)) * PowerSeries.X * (1 + PowerSeries.C (β - 1) * τ m) ^ d)
    (hρ : ∀ m, ρs (m + 1) =
      (1 - ρs (m + 1)) * PowerSeries.X * (1 + PowerSeries.C (β - 1) * τ m) ^ (d + 1))
    (hlim : ∀ m, (PowerSeries.X : ℝ⟦X⟧) ^ (m + 2) ∣ ρ - ρs m) :
    blockEq_cav_limit_diag τ = (1 - blockEq_cav_limit_diag τ) * PowerSeries.X *
        (1 + PowerSeries.C (β - 1) * blockEq_cav_limit_diag τ) ^ d ∧
      ρ = (1 - ρ) * PowerSeries.X *
        (1 + PowerSeries.C (β - 1) * blockEq_cav_limit_diag τ) ^ (d + 1) := by
  set σ := blockEq_cav_limit_diag τ with hσ
  have hd := blockEq_cav_limit_diag_dvd β d τ h0 hτ
  have e1 : ∀ m, Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ (m + 1)}) σ =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ (m + 1)}) (τ m) :=
    fun m ↦ blockEq_cav_limit_mk_eq (hd m)
  have e2 : ∀ m, Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ (m + 1)}) σ =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ (m + 1)}) (τ (m + 1)) :=
    fun m ↦ blockEq_cav_limit_mk_eq (dvd_trans (pow_dvd_pow _ (by omega)) (hd (m + 1)))
  have e3 : ∀ m, Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ (m + 1)}) ρ =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ (m + 1)}) (ρs (m + 1)) :=
    fun m ↦ blockEq_cav_limit_mk_eq (dvd_trans (pow_dvd_pow _ (by omega)) (hlim (m + 1)))
  constructor
  · rw [← sub_eq_zero]
    refine blockEq_cav_limit_eq_zero fun m ↦ ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    have h := congrArg (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ (m + 1)})) (hτ m)
    simp only [map_sub, map_mul, map_add, map_pow, map_one] at h ⊢
    rw [← e1 m, ← e2 m] at h
    rw [sub_eq_zero]
    exact h
  · rw [← sub_eq_zero]
    refine blockEq_cav_limit_eq_zero fun m ↦ ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    have h := congrArg (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ (m + 1)})) (hρ m)
    simp only [map_sub, map_mul, map_add, map_pow, map_one] at h ⊢
    rw [← e1 m, ← e3 m] at h
    rw [sub_eq_zero]
    exact h

/-- **From the occupation series to the occupation ratio.** If `σ = (1 - σ) X (1 + (β-1) σ)^d`
and `ρ = (1 - ρ) X (1 + (β-1) σ)^{d+1}` with `X ∣ σ`, then `t = σ/(1 - σ)` has no constant term
and satisfies `t (1 + t)^d = X (1 + β t)^d`, `ρ (1 + t)^{d+1} = (1 - ρ) X (1 + β t)^{d+1}`. -/
theorem blockEq_cav_limit_ratio (β : ℝ) (d : ℕ) (σ ρ : ℝ⟦X⟧)
    (h0 : PowerSeries.constantCoeff σ = 0)
    (hσ : σ = (1 - σ) * PowerSeries.X * (1 + PowerSeries.C (β - 1) * σ) ^ d)
    (hρ : ρ = (1 - ρ) * PowerSeries.X * (1 + PowerSeries.C (β - 1) * σ) ^ (d + 1)) :
    ∃ t : ℝ⟦X⟧, PowerSeries.constantCoeff t = 0 ∧
      t * (1 + t) ^ d = PowerSeries.X * (1 + PowerSeries.C β * t) ^ d ∧
      ρ * (1 + t) ^ (d + 1) = (1 - ρ) * PowerSeries.X * (1 + PowerSeries.C β * t) ^ (d + 1) := by
  have hc : PowerSeries.constantCoeff (1 - σ) ≠ 0 := by
    rw [map_sub, h0, map_one, sub_zero]
    exact one_ne_zero
  have hu : (1 - σ) * (1 - σ)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  set u := (1 - σ)⁻¹ with hudef
  have h1 : 1 + σ * u = u := by linear_combination -hu
  have h2 : 1 + PowerSeries.C β * (σ * u) = (1 + PowerSeries.C (β - 1) * σ) * u := by
    rw [map_sub, map_one]
    linear_combination -hu
  have h3 : σ * u = PowerSeries.X * (1 + PowerSeries.C (β - 1) * σ) ^ d := by
    linear_combination u * hσ +
      PowerSeries.X * (1 + PowerSeries.C (β - 1) * σ) ^ d * hu
  refine ⟨σ * u, by rw [map_mul, h0, zero_mul], ?_, ?_⟩
  · rw [h1, h2, mul_pow]
    linear_combination u ^ d * h3
  · rw [h1, h2, mul_pow]
    linear_combination u ^ (d + 1) * hρ

/-- **The cavity equations from the depth recursion.** Let `τ_m`, `ρ_m` be power series with
`X ∣ τ_m`, `τ_{m+1} = (1 - τ_{m+1}) X (1 + (β-1) τ_m)^d`,
`ρ_{m+1} = (1 - ρ_{m+1}) X (1 + (β-1) τ_m)^{d+1}`, and let `ρ ≡ ρ_m mod X^{m+2}` for all `m`.
Then there is a series `t` without constant term with `t (1 + t)^d = X (1 + β t)^d` and
`ρ (1 + t)^{d+1} = (1 - ρ) X (1 + β t)^{d+1}`. -/
theorem blockEq_cav_limit (β : ℝ) (d : ℕ) (τ ρs : ℕ → ℝ⟦X⟧) (ρ : ℝ⟦X⟧)
    (h0 : ∀ m, (PowerSeries.X : ℝ⟦X⟧) ∣ τ m)
    (hτ : ∀ m, τ (m + 1) =
      (1 - τ (m + 1)) * PowerSeries.X * (1 + PowerSeries.C (β - 1) * τ m) ^ d)
    (hρ : ∀ m, ρs (m + 1) =
      (1 - ρs (m + 1)) * PowerSeries.X * (1 + PowerSeries.C (β - 1) * τ m) ^ (d + 1))
    (hlim : ∀ m, (PowerSeries.X : ℝ⟦X⟧) ^ (m + 2) ∣ ρ - ρs m) :
    ∃ t : ℝ⟦X⟧, PowerSeries.constantCoeff t = 0 ∧
      t * (1 + t) ^ d = PowerSeries.X * (1 + PowerSeries.C β * t) ^ d ∧
      ρ * (1 + t) ^ (d + 1) = (1 - ρ) * PowerSeries.X * (1 + PowerSeries.C β * t) ^ (d + 1) := by
  obtain ⟨h1, h2⟩ := blockEq_cav_limit_fix β d τ ρs ρ h0 hτ hρ hlim
  refine blockEq_cav_limit_ratio β d _ ρ ?_ h1 h2
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, blockEq_cav_limit_diag,
    PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  obtain ⟨c, hc⟩ := h0 0
  rw [hc, map_mul, PowerSeries.constantCoeff_X, zero_mul]

end

end Ising3D
