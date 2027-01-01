import Ising.Shared.Strips.Slices.StripDefs

/-!
# Rational power series and slices: calculus
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- Polynomials are rational. -/
theorem isRatSeries_coe (p : ℚ[X]) : IsRatSeries (p : ℚ⟦X⟧) := by
  exact ⟨p, 1, by simp, by simp⟩

/-- Sums of rational series are rational. -/
theorem isRatSeries_add {g h : ℚ⟦X⟧} (hg : IsRatSeries g) (hh : IsRatSeries h) :
    IsRatSeries (g + h) := by
  obtain ⟨N₁, D₁, hD₁, h₁⟩ := hg
  obtain ⟨N₂, D₂, hD₂, h₂⟩ := hh
  refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, ?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero hD₁ hD₂
  · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, ← h₁, ← h₂]
    ring

/-- Products of rational series are rational. -/
theorem isRatSeries_mul {g h : ℚ⟦X⟧} (hg : IsRatSeries g) (hh : IsRatSeries h) :
    IsRatSeries (g * h) := by
  obtain ⟨N₁, D₁, hD₁, h₁⟩ := hg
  obtain ⟨N₂, D₂, hD₂, h₂⟩ := hh
  refine ⟨N₁ * N₂, D₁ * D₂, ?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero hD₁ hD₂
  · rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h₁, ← h₂]
    ring

/-- Scalar multiples of rational series are rational. -/
theorem isRatSeries_const_mul {g : ℚ⟦X⟧} (c : ℚ) (hg : IsRatSeries g) :
    IsRatSeries (PowerSeries.C c * g) := by
  obtain ⟨N₁, D₁, hD₁, h₁⟩ := hg
  refine ⟨Polynomial.C c * N₁, D₁, hD₁, ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_C, ← h₁]
  ring

/-- Finite sums of rational series are rational. -/
theorem isRatSeries_sum {ι : Type*} (s : Finset ι) (g : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, IsRatSeries (g i)) : IsRatSeries (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa using isRatSeries_coe 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isRatSeries_add (h i (Finset.mem_insert_self i s))
      (ih fun l hl ↦ h l (Finset.mem_insert_of_mem hl))

/-- Division by `1 - X^k` (`k ≥ 1`) preserves rationality. -/
theorem isRatSeries_of_one_sub_X_pow_mul {g : ℚ⟦X⟧} (k : ℕ) (hk : k ≠ 0)
    (h : IsRatSeries ((1 - PowerSeries.X ^ k) * g)) : IsRatSeries g := by
  obtain ⟨N₁, D₁, hD₁, h₁⟩ := h
  refine ⟨N₁, D₁ * (1 - Polynomial.X ^ k), ?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero]
    simp [Polynomial.coeff_X_pow, Ne.symm hk, hD₁]
  · rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, ← h₁]
    ring

/-- The coefficient `2n` of `P(X) g(X²)` is the coefficient `n` of `contract 2 P · g`. -/
theorem coeff_two_mul_mul_mk_even (P : ℚ[X]) (g : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (2 * n) ((P : ℚ⟦X⟧) *
      PowerSeries.mk fun m ↦ if Even m then PowerSeries.coeff (m / 2) g else 0) =
      PowerSeries.coeff n ((Polynomial.contract 2 P : ℚ⟦X⟧) * g) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  symm
  refine Finset.sum_of_injOn (fun x ↦ (2 * x.1, 2 * x.2)) ?_ ?_ ?_ ?_
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)
  · intro x hx
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    omega
  · intro y hy hy'
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    rw [PowerSeries.coeff_mk]
    split_ifs with he
    · exfalso
      obtain ⟨r, hr⟩ := he
      apply hy'
      refine ⟨(y.1 / 2, r), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · exact Prod.ext (show 2 * (y.1 / 2) = y.1 by omega) (show 2 * r = y.2 by omega)
    · rw [mul_zero]
  · intro x _
    simp only [Polynomial.coeff_coe, Polynomial.coeff_contract two_ne_zero, PowerSeries.coeff_mk,
      even_two_mul, ite_true]
    rw [mul_comm x.1 2, Nat.mul_div_cancel_left _ two_pos]

/-- If `g(X²)` is rational then `g` is rational. -/
theorem isRatSeries_of_comp_sq {g : ℚ⟦X⟧}
    (h : IsRatSeries (PowerSeries.mk fun n ↦ if Even n then PowerSeries.coeff (n / 2) g else 0)) :
    IsRatSeries g := by
  obtain ⟨N, D, hD, hDG⟩ := h
  refine ⟨Polynomial.contract 2 N, Polynomial.contract 2 D, ?_, ?_⟩
  · rwa [Polynomial.coeff_contract two_ne_zero, zero_mul]
  · ext n
    rw [← coeff_two_mul_mul_mk_even, hDG, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.coeff_contract two_ne_zero, mul_comm]

/-- A rational power series is the expansion of a rational function. -/
theorem isRatSeries_exists_ratFunc {g : ℚ⟦X⟧} (h : IsRatSeries g) :
    ∃ R : RatFunc ℚ, (R : ℚ⸨X⸩) = ((g : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  obtain ⟨N, D, hD, hDg⟩ := h
  have hD0 : D ≠ 0 := fun h0 ↦ hD (by simp [h0])
  refine ⟨algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D, ?_⟩
  have key : ∀ P : ℚ[X], algebraMap ℚ[X] ℚ⸨X⸩ P = ((P : ℚ⟦X⟧) : ℚ⸨X⸩) := fun P ↦ by
    rw [RatFunc.coe_coe]
    open scoped RatFunc in exact IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) ℚ⸨X⸩ P
  have hDne : algebraMap ℚ[X] ℚ⸨X⸩ D ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)]
    exact hD0
  rw [RatFunc.algebraMap_apply_div, div_eq_iff hDne, key, key, ← hDg, PowerSeries.coe_mul,
    mul_comm]

/-- The slice of a sum. -/
theorem slice_add (F G : MvPowerSeries (Fin 3) ℚ) (j k : ℕ) :
    slice (F + G) j k = slice F j k + slice G j k := by
  ext a
  simp [slice]

/-- The slice of a finite sum. -/
theorem slice_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries (Fin 3) ℚ) (j k : ℕ) :
    slice (∑ i ∈ s, F i) j k = ∑ i ∈ s, slice (F i) j k := by
  ext a
  simp [slice, map_sum]

/-- Every exponent on `Fin 3` is of the form `expo a j k`. -/
theorem expo_coords (p : Fin 3 →₀ ℕ) : expo (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

/-- If `p + q = expo a j k`, then `q` is determined by `q 0` and `p`. -/
theorem eq_expo_of_add_eq_expo {p q : Fin 3 →₀ ℕ} {a j k : ℕ} (h : p + q = expo a j k) :
    q = expo (q 0) (j - p 1) (k - p 2) := by
  have h1 : p 1 + q 1 = j := DFunLike.congr_fun h 1
  have h2 : p 2 + q 2 = k := DFunLike.congr_fun h 2
  ext i
  fin_cases i
  · rfl
  · show q 1 = j - p 1
    omega
  · show q 2 = k - p 2
    omega

/-- The slice of a product is the convolution of the slices. -/
theorem slice_mul (F G : MvPowerSeries (Fin 3) ℚ) (j k : ℕ) :
    slice (F * G) j k = ∑ j₁ ∈ Finset.range (j + 1), ∑ k₁ ∈ Finset.range (k + 1),
      slice F j₁ k₁ * slice G (j - j₁) (k - k₁) := by
  ext a
  simp only [slice, PowerSeries.coeff_mk, MvPowerSeries.coeff_mul, map_sum,
    PowerSeries.coeff_mul]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x ↦ ((x.1 1, x.1 2), (x.1 0, x.2 0)))
    (fun y ↦ (expo y.2.1 y.1.1 y.1.2, expo y.2.2 (j - y.1.1) (k - y.1.2))) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h0 : x.1 0 + x.2 0 = a := DFunLike.congr_fun hx 0
    have h1 : x.1 1 + x.2 1 = j := DFunLike.congr_fun hx 1
    have h2 : x.1 2 + x.2 2 = k := DFunLike.congr_fun hx 2
    simp only [Finset.mem_product, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    ext i
    fin_cases i
    · exact hy.2
    · show y.1.1 + (j - y.1.1) = j
      omega
    · show y.1.2 + (k - y.1.2) = k
      omega
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    exact Prod.ext (expo_coords x.1) (eq_expo_of_add_eq_expo hx).symm
  · intro y _
    rfl
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    dsimp only
    rw [expo_coords, ← eq_expo_of_add_eq_expo hx]

/-- The slices of a polynomial are rational. -/
theorem isRatSeries_slice_toSeries (p : MvPolynomial (Fin 3) ℤ) (j k : ℕ) :
    IsRatSeries (slice (toSeries p) j k) := by
  set q := MvPolynomial.map (Int.castRingHom ℚ) p with hq
  have h : slice (toSeries p) j k = ((∑ a ∈ Finset.range (q.totalDegree + 1),
      Polynomial.monomial a (q.coeff (expo a j k)) : ℚ[X]) : ℚ⟦X⟧) := by
    ext a
    rw [slice, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
    rw [toSeries, MvPolynomial.coeff_coe, ← hq]
    split_ifs with ha
    · rfl
    · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_three]
      show q.totalDegree < a + j + k
      omega
  rw [h]
  exact isRatSeries_coe _

end Ising3D
