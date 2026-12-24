/- Reading edition
Integer coefficients allow negative powers, so the product can have poles.
The first construction uses positivity of weighted zero orders to extend the
product to an entire function. The second keeps the negative powers in a
separate denominator g. Positive powers and a reciprocal gamma correction
form the numerator f. The character average m supplies the extra factor
(s − 1)^m in the denominator. If all coefficients are nonnegative, g = 1.
Both arguments assume the Dedekind zero-free input. In the quotient result
all zeros of g lie on the critical line, while the assertion for f is
restricted to Re s > 0.
-/

module

public import P.Zeta.C.ComplexConjugationInvolution
public import P.Zeta.I.InducedEulerContinuation
public import P.Zeta.C.CompletedInducedFunction
public import P.Zeta.C.CompletedInducedZerosOnLine
public import P.Zeta.L.LogDerivDecompositionConstruction
public import P.Zeta.Z.ZeroOrderViaDecomposition
public import P.Zeta.R.RationalDedekindZetaCase
public import P.Zeta.R.ReciprocalGammaZeroOrders
public import P.Zeta.P.PositiveTypeTestFunctions
public import P.Zeta.E.EntireIntegerPowerProduct
public import P.Zeta.P.ProductExponentAlgebra
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem int_nonneg_of_cast_eq (k : ℤ) (z : ℂ) (h : (k : ℂ) = z) (hz : 0 ≤ z.re) : 0 ≤ k := by
  have h1 : ((k : ℂ)).re = z.re := by rw [h]
  have h2 : (0 : ℝ) ≤ k := by
    rw [← Complex.intCast_re k, h1]
    exact hz
  exact_mod_cast h2

theorem average_induced_combination (hMI : inducedCharacterAverage) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * inducedCharacter (H i) (ψ i) g) :
    (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = ((∑ i, n i * (trivialIndicator (ψ i) : ℤ) : ℤ) : ℂ) := by
  classical
  simp_rw [hχ]
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hMI Gal(M/ℚ) (H i) (ψ i)]
  unfold trivialIndicator
  split_ifs <;> simp

theorem induced_combination_half_sum {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * inducedCharacter (H i) (ψ i) g)
    (τ : Gal(M/ℚ)) (ε : ℂ) (a : ι → ℕ)
    (ha : ∀ i, (a i : ℂ) = (inducedCharacter (H i) (ψ i) 1 + ε * inducedCharacter (H i) (ψ i) τ) / 2) :
    ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = (χ 1 + ε * χ τ) / 2 := by
  push_cast
  rw [hχ 1, hχ τ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha i]
  ring

theorem ne_zero_of_euler_product {H : Subgroup Gal(M/ℚ)} {ψ : H →* ℂˣ} {F : ℂ → ℂ}
    (hFEq : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ trivialIndicator ψ * Complex.exp (artinLogSeries (inducedCharacter H ψ) s))
    (s : ℂ) (hs : 1 < s.re) : F s ≠ 0 := by
  rw [hFEq s hs]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.exp_ne_zero _)
  intro h
  have h1 : s = 1 := by linear_combination h
  rw [h1] at hs
  simp at hs

theorem prod_pow_eq_combined {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * inducedCharacter (H i) (ψ i) g)
    (m : ℕ) (hm : ∑ i, n i * (trivialIndicator (ψ i) : ℤ) = m) (F : ι → ℂ → ℂ)
    (hFEq : ∀ i, ∀ s : ℂ, 1 < s.re →
      F i s = (s - 1) ^ trivialIndicator (ψ i) * Complex.exp (artinLogSeries (inducedCharacter (H i) (ψ i)) s))
    (s : ℂ) (hs : 1 < s.re) :
    ∏ i, F i s ^ n i = (s - 1) ^ m * Complex.exp (artinLogSeries χ s) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h1 : s = 1 := by linear_combination h
    rw [h1] at hs
    simp at hs
  rw [Finset.prod_congr rfl fun i _ => by rw [hFEq i s hs],
    prod_pow_exp_zpow_eq (s - 1) hs1 (fun i => trivialIndicator (ψ i)) (fun i => artinLogSeries (inducedCharacter (H i) (ψ i)) s) n]
  have hCharSumExpansion : artinLogSeries χ s = ∑ i, (n i : ℂ) * artinLogSeries (inducedCharacter (H i) (ψ i)) s := by
    rw [show χ = fun g => ∑ i ∈ Finset.univ, (n i : ℂ) * inducedCharacter (H i) (ψ i) g from funext hχ]
    exact LocalFactors.artinLogSeries_linear_sum Finset.univ (fun i => (n i : ℂ)) (fun i => inducedCharacter (H i) (ψ i)) hs
  have hm' : ∑ i, (trivialIndicator (ψ i) : ℤ) * n i = m := by
    rw [← hm]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hCharSumExpansion, hm', zpow_natCast]

theorem exists_entire_factor_zeros_on_half_line (hH : heckeAnalyticContinuation) (hR : galoisCharacterRealization) (hDataZ : dedekindZetaFunctionalEquation) (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hInducedPowerSum : inducedPowerSum) (hCyclicOrthogonality : cyclicInducedOrthogonality) (hMI : inducedCharacterAverage)
    (hE : ∀ D : LogDerivDecomposition (ZeroEstimates.frobeniusShare M), ∑ σ, D.weightedZeroMultiplicity 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.weightedZeroMultiplicity γ σ).re) → ∀ γ : ℝ, isPositiveType (D.weightedZeroMultiplicity γ))
    {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ)
    (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * inducedCharacter (H i) (ψ i) g)
    (hpos : isPositivityCompatible χ) (m : ℕ) (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (artinLogSeries χ s) = f s / (s - 1) ^ m := by
  classical
  obtain ⟨φ, τ, hτ, hConjugationSquaresToOne⟩ := exists_conj_involution (M := M)
  choose F hF hFEq _ using fun i => exists_entire_induced_euler hH hR (H i) (ψ i)
  choose a b ha hb Ξ hCompletedEntire hXiEq2 using fun i =>
    exists_completed_induced_function hH hR (H i) (ψ i) (F i) (hF i) (hFEq i) φ τ hτ
  have hXiNe : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    completed_induced_ne_zero_off_line hH hR hDataZ hERHInput hInducedPowerSum (H i) (ψ i) (F i) (hF i) (hFEq i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (hCompletedEntire i) (hXiEq2 i)
  obtain ⟨D⟩ := nonempty_log_deriv_decomposition (M := M) hH hR hDataZ hERHInput hInducedPowerSum hCyclicOrthogonality hMI
  obtain ⟨trivialEulerFunc, hTrivialEulerEntire, hTrivialEulerFormula, -⟩ := exists_entire_induced_euler hH hR (⊤ : Subgroup Gal(M/ℚ)) 1
  have hθ : ∀ γ : ℝ, ∑ σ, D.weightedZeroMultiplicity γ σ = (analyticOrderNatAt trivialEulerFunc (1 / 2 + γ * Complex.I) : ℂ) := by
    intro γ
    rw [analytic_order_eq_sum_mul_induced_character hR hMI D ⊤ 1 trivialEulerFunc hTrivialEulerEntire hTrivialEulerFormula γ]
    simp [inducedCharacter_top_one]
  have h0 : ∑ σ, D.weightedZeroMultiplicity 0 σ = 0 := by
    rw [hθ 0]
    have hProductHalfNeZero : trivialEulerFunc (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simpa using trivial_function_ne_zero_half trivialEulerFunc hTrivialEulerEntire hTrivialEulerFormula
    have hOrderHalfEqZero : analyticOrderNatAt trivialEulerFunc (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      by_contra h
      exact hProductHalfNeZero (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    rw [hOrderHalfEqZero]
    simp
  have hnn : ∀ γ : ℝ, 0 ≤ (∑ σ, D.weightedZeroMultiplicity γ σ).re := fun γ => by
    rw [hθ γ]
    simp
  have hMultiplicityPositiveType := hE D h0 hnn
  have hFNeZeroOfOneLtRe : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0 := fun i => ne_zero_of_euler_product (hFEq i)
  have hCharacterAverage := average_induced_combination hMI H ψ n χ hχ
  rw [hm] at hCharacterAverage
  have hWeightedTrivialIndicator : ∑ i, n i * (trivialIndicator (ψ i) : ℤ) = m := by exact_mod_cast hCharacterAverage.symm
  have hA := induced_combination_half_sum H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := induced_combination_half_sum H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  obtain ⟨hg1, hg2⟩ := positivity_half_trace_bounds χ hpos τ hConjugationSquaresToOne
  have hWeightedBNonneg : 0 ≤ ∑ i, n i * (b i : ℤ) :=
    int_nonneg_of_cast_eq _ _ (by rw [hB]; ring) hg1
  have hWeightedASubMNonneg : 0 ≤ ∑ i, n i * (a i : ℤ) - m :=
    int_nonneg_of_cast_eq _ _ (by rw [Int.cast_sub, hA, Int.cast_natCast, ← hm]; ring) hg2
  have hWeightedOrderNonneg : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ) := by
    intro z
    by_cases hz : z.re = 1 / 2
    · obtain ⟨γ, rfl⟩ : ∃ γ : ℝ, z = 1 / 2 + γ * Complex.I :=
        ⟨z.im, Complex.ext (by simp [hz]) (by simp)⟩
      have hsum : ((∑ i, n i * (analyticOrderNatAt (F i) (1 / 2 + γ * Complex.I) : ℤ) : ℤ) : ℂ) =
          ∑ g, D.weightedZeroMultiplicity γ g * χ g := by
        push_cast
        simp_rw [hχ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [analytic_order_eq_sum_mul_induced_character hR hMI D (H i) (ψ i) (F i) (hF i) (hFEq i) γ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      exact int_nonneg_of_cast_eq _ _ hsum (hpos _ (hMultiplicityPositiveType γ))
    · have key := fun i => order_of_completed_function_ne_zero (F i) (Ξ i) (trivialIndicator (ψ i)) (a i) (b i) (hF i) (hCompletedEntire i)
        (hFNeZeroOfOneLtRe i) (hXiEq2 i) z (hXiNe i z hz)
      have hCA : z = 0 → ∃ k : ℕ, z = -(2 * k : ℂ) := fun h => ⟨0, by simp [h]⟩
      have hk : ∀ i, (analyticOrderNatAt (F i) z : ℤ) =
          (if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0) * (a i : ℤ) +
            (if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0) * (b i : ℤ) -
            (if z = 0 then (1 : ℤ) else 0) * (trivialIndicator (ψ i) : ℤ) := by
        intro i
        rw [key i]
        split_ifs <;> ring
      simp_rw [hk]
      have hsum : ∀ evenWeight oddWeight originWeight : ℤ, ∑ i, n i * (evenWeight * (a i : ℤ) + oddWeight * (b i : ℤ) - originWeight * (trivialIndicator (ψ i) : ℤ)) =
          evenWeight * ∑ i, n i * (a i : ℤ) + oddWeight * ∑ i, n i * (b i : ℤ) -
            originWeight * ∑ i, n i * (trivialIndicator (ψ i) : ℤ) := by
        intro evenWeight oddWeight originWeight
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hWeightedTrivialIndicator]
      have hm0 : (0 : ℤ) ≤ m := by positivity
      have hNegEvenIndicatorNonneg : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have hNegOddIndicatorNonneg : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have hIndLe : (if z = 0 then (1 : ℤ) else 0) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        by_cases hZZero : z = 0
        · rw [if_pos hZZero, if_pos (hCA hZZero)]
        · rw [if_neg hZZero]
          split_ifs <;> norm_num
      nlinarith [mul_nonneg hNegEvenIndicatorNonneg hWeightedASubMNonneg, mul_nonneg hNegOddIndicatorNonneg hWeightedBNonneg, mul_nonneg (sub_nonneg.mpr hIndLe) hm0]
  obtain ⟨f, hf, hfe⟩ := exists_entire_prod_zpow F n hF hFNeZeroOfOneLtRe hWeightedOrderNonneg
  refine ⟨f, hf, ?_, ?_⟩
  · intro s hs hNumeratorZero
    by_contra hReNe
    have hFs : ∀ i, F i s ≠ 0 := by
      intro i hFactorZero
      apply hXiNe i s hReNe
      rw [hXiEq2 i s hs, hFactorZero, mul_zero]
    rw [hfe s hFs] at hNumeratorZero
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hFs i)) hNumeratorZero
  · intro s hs
    have hs1 : (s - 1) ^ m ≠ 0 := by
      refine pow_ne_zero _ fun h => ?_
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    rw [hfe s fun i => hFNeZeroOfOneLtRe i s hs, prod_pow_eq_combined H ψ n χ hχ m hWeightedTrivialIndicator F hFEq s hs]
    field_simp

theorem exists_quotient_of_induced_character_sum (hH : heckeAnalyticContinuation) (hR : galoisCharacterRealization) (hDataZ : dedekindZetaFunctionalEquation) (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hInducedPowerSum : inducedPowerSum) (hMI : inducedCharacterAverage) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * inducedCharacter (H i) (ψ i) g) (m : ℕ)
    (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m)
    (hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ gammaExp shiftedGammaExp : ℕ, (χ 1 + χ τ) / 2 = gammaExp ∧
      (χ 1 - χ τ) / 2 = shiftedGammaExp ∧ m ≤ gammaExp) :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ (∃ s, g s ≠ 0) ∧
      (∀ s : ℂ, g s = 0 → s.re = 1 / 2) ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → Complex.exp (artinLogSeries χ s) = f s / (g s * (s - 1) ^ m)) ∧
      ((∀ i, 0 ≤ n i) → ∀ s, g s = 1) := by
  classical
  obtain ⟨φ, τ, hτ, hConjugationSquaresToOne⟩ := exists_conj_involution (M := M)
  obtain ⟨gammaExp, shiftedGammaExp, hMultiplicityA, hMultiplicityB, hmN⟩ := hN τ hConjugationSquaresToOne
  choose F hF hFEq _ using fun i => exists_entire_induced_euler hH hR (H i) (ψ i)
  choose a b ha hb Ξ hCompletedEntire hXiEq2 using fun i =>
    exists_completed_induced_function hH hR (H i) (ψ i) (F i) (hF i) (hFEq i) φ τ hτ
  have hXiNe : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    completed_induced_ne_zero_off_line hH hR hDataZ hERHInput hInducedPowerSum (H i) (ψ i) (F i) (hF i) (hFEq i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (hCompletedEntire i) (hXiEq2 i)
  have hCharacterAverage := average_induced_combination hMI H ψ n χ hχ
  rw [hm] at hCharacterAverage
  have hWeightedTrivialIndicator : ∑ i, n i * (trivialIndicator (ψ i) : ℤ) = m := by exact_mod_cast hCharacterAverage.symm
  have hA := induced_combination_half_sum H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := induced_combination_half_sum H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  have hWeightedAEq : ∑ i, n i * (a i : ℤ) = gammaExp := by
    have h1 : ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = ((gammaExp : ℤ) : ℂ) := by
      rw [hA, Int.cast_natCast, ← hMultiplicityA]
      ring
    exact_mod_cast h1
  have hWeightedBEq : ∑ i, n i * (b i : ℤ) = shiftedGammaExp := by
    have h1 : ((∑ i, n i * (b i : ℤ) : ℤ) : ℂ) = ((shiftedGammaExp : ℤ) : ℂ) := by
      rw [hB, Int.cast_natCast, ← hMultiplicityB]
      ring
    exact_mod_cast h1
  obtain ⟨W, hW, hReciprocalGammaSpec⟩ := exists_entire_inv_gamma_product m gammaExp shiftedGammaExp hmN
  have hdiff : ∀ k : ι → ℕ, Differentiable ℂ fun s => ∏ i, Ξ i s ^ k i := fun k =>
    by
      convert Differentiable.finset_prod (u := Finset.univ) (fun i _ => (hCompletedEntire i).pow (k i)) using 1
      ext s
      simp [Finset.prod_apply]
  refine ⟨fun s => (∏ i, Ξ i s ^ (n i).toNat) * W s, fun s => ∏ i, Ξ i s ^ (-n i).toNat,
    (hdiff _).mul hW, hdiff _, ⟨2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (hXiNe i 2 (by norm_num))
  · intro s hs
    by_contra hReNe
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hXiNe i s hReNe)) hs
  · intro s hs hNumeratorZero
    by_contra hReNe
    rcases mul_eq_zero.mp hNumeratorZero with h | h
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hXiNe i s hReNe)) h
    · exact (hReciprocalGammaSpec s hs).2 h
  · intro s hs
    have hs0 : (0 : ℝ) < s.re := by linarith
    have hReNe : s.re ≠ 1 / 2 := by intro h; linarith
    have hXiNeZero : ∀ i, Ξ i s ≠ 0 := fun i => hXiNe i s hReNe
    have hs1 : s - 1 ≠ 0 := by
      intro h
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    have hSNeZero : s ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hs
      linarith
    have hGammaRealNeZero : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have hGammaRealSuccNeZero : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hPQ := pos_part_div_neg_part_eq (fun i => Ξ i s) hXiNeZero n
    have hfac : ∏ i, Ξ i s ^ n i = s ^ (m : ℤ) * Complex.Gammaℝ s ^ (gammaExp : ℤ) * Complex.Gammaℝ (s + 1) ^ (shiftedGammaExp : ℤ) *
        ((s - 1) ^ m * Complex.exp (artinLogSeries χ s)) := by
      rw [Finset.prod_congr rfl fun i _ => by rw [hXiEq2 i s hs0],
        prod_three_pow_zpow_eq s (Complex.Gammaℝ s) (Complex.Gammaℝ (s + 1)) hSNeZero hGammaRealNeZero hGammaRealSuccNeZero (fun i => trivialIndicator (ψ i)) a b
          (fun i => F i s) n, prod_pow_eq_combined H ψ n χ hχ m hWeightedTrivialIndicator F hFEq s hs]
      have e1 : ∑ i, (trivialIndicator (ψ i) : ℤ) * n i = m := by
        rw [← hWeightedTrivialIndicator]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, (a i : ℤ) * n i = gammaExp := by
        rw [← hWeightedAEq]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hSumBMulNEq : ∑ i, (b i : ℤ) * n i = shiftedGammaExp := by
        rw [← hWeightedBEq]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2, hSumBMulNEq]
    have hWs := (hReciprocalGammaSpec s hs0).1
    have hQ : ∏ i, Ξ i s ^ (-n i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hXiNeZero i)
    simp only [zpow_natCast] at hfac
    dsimp only
    have hu : (s - 1) ^ m ≠ 0 := pow_ne_zero _ hs1
    have hC : s ^ m * Complex.Gammaℝ s ^ gammaExp * Complex.Gammaℝ (s + 1) ^ shiftedGammaExp ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hSNeZero) (pow_ne_zero _ hGammaRealNeZero)) (pow_ne_zero _ hGammaRealSuccNeZero)
    rw [show (∏ i, Ξ i s ^ (n i).toNat) * W s / ((∏ i, Ξ i s ^ (-n i).toNat) * (s - 1) ^ m) =
        ((∏ i, Ξ i s ^ (n i).toNat) / ∏ i, Ξ i s ^ (-n i).toNat) * W s / (s - 1) ^ m by
      field_simp, hPQ, hfac, hWs]
    field_simp
  · intro hn s
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show (-n i).toNat = 0 by have := hn i; omega, pow_zero]

end ZetaTheory.AuxiliaryInterpolation
