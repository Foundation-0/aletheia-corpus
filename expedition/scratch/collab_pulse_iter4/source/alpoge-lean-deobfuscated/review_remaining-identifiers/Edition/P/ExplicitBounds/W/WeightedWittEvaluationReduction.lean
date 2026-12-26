/- Reading edition
Combines weight estimates for linear evaluations and scaled derivative sums with
coordinate weight lower bounds to establish the weighted evaluation reduction.
-/

import P.ExplicitBounds.W.WittSubstitutionAndDerivativeWeights
import P.ExplicitBounds.W.WittDegreeBoundsForTupleWeights
import P.ExplicitBounds.W.WittHomogeneityAndSubstitution

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

variable {p : ℕ} [Fact p.Prime]
section RingParameters
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem ev_linear_family_mem_weight_at_most (hL : LinearCombinationWeightSpec) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittOrder N q t + 1} {γ : ℝ}
    (hP : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1) (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P ∈
      weightAtMost p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  have h := ev_mem_weightAtMost_of_scaled (fun _ : Fin N => wittOrder N q t + 1)
      (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
    (wittLinearCombination p N q d (wittOrder N q t + 1) i a) zero_le_one (fun l j hj => mem_weightAtMost_iff.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (PrimeCoordinates.PrimeFieldClosure p) _ (wittOrder N q t + 1) (Fin (N - 1)) a
          (fun b => (PresentationVariable.y b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem fin_cases_one_eq_one {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem auxiliary_difference_mem_relation_product (hL : LinearCombinationWeightSpec) (hS : HomogenizedSlotDegreeSpec) (hF : InverseSubstitutionSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittOrder N q t + 1) (γ : ℝ)
    (hDetCoeffNeZero : (σ i (B (matrixIndex ρ₀)).det).coeff 0 ≠ 0) (hPExactWeight3 : P ∈ exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ)
    (hGammaNonneg8 : 0 ≤ γ)
    (hγ : γ ≤ baseWeightBound N q d t) (hWCastEq2 : (W : ℝ) = γ * (p : ℝ) ^ wittOrder N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (z : CoordinateFamily p (Fin N) S) (x : S),
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1) z P)
    (hCountLower2 : (wittOrder N q t + 1) * baseWeightBound N q d t + initialExponent N q d t ≤ cn ρ₀)
    (hsum : ∑ ρ, cn ρ = weightDenominator N q d t * initialExponent N q d t) :
    (∏ ρ, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.scalarMultiplierVar ρ, i)) ^ cn ρ) *
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                (X (PresentationVariable.firstSingleton, i)) ^ initialExponent N q d t *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1) (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P -
      scaledAuxiliaryTerm p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ cn W a P ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) *
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (localWeightBudget N q d t) := by
  classical
  have hThresholdLeCount : initialExponent N q d t ≤ cn ρ₀ := by omega
  have hScaledWLe2 : (wittOrder N q t + 1) * W ≤ p ^ wittOrder N q t * (cn ρ₀ - initialExponent N q d t) := by
    have h1 : (W : ℝ) ≤ baseWeightBound N q d t * (p : ℝ) ^ wittOrder N q t := by
      rw [hWCastEq2]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have hWUpper3 : W ≤ baseWeightBound N q d t * p ^ wittOrder N q t := by exact_mod_cast h1
    have h2 : (wittOrder N q t + 1) * baseWeightBound N q d t ≤ cn ρ₀ - initialExponent N q d t := by omega
    calc (wittOrder N q t + 1) * W ≤ (wittOrder N q t + 1) * (baseWeightBound N q d t * p ^ wittOrder N q t) :=
          Nat.mul_le_mul_left _ hWUpper3
      _ = p ^ wittOrder N q t * ((wittOrder N q t + 1) * baseWeightBound N q d t) := by ring
      _ ≤ p ^ wittOrder N q t * (cn ρ₀ - initialExponent N q d t) := Nat.mul_le_mul_left _ h2
  have hFrobeniusLiftX : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.scalarMultiplierVar ρ₀, i)) =
      X (zeroCoordIndex2 N q d t (PresentationVariable.scalarMultiplierVar ρ₀, i)) ^ p ^ wittOrder N q t := frobenius_lift_X_eq_pow _ _
  have hPowMulCnSplit : p ^ wittOrder N q t * cn ρ₀ = (p ^ wittOrder N q t * (cn ρ₀ - initialExponent N q d t) - (wittOrder N q t + 1) * W) +
      (wittOrder N q t + 1) * W + p ^ wittOrder N q t * initialExponent N q d t := by
    rw [Nat.sub_add_cancel hScaledWLe2, ← Nat.mul_add, Nat.sub_add_cancel hThresholdLeCount]
  have hsplit : (∏ ρ, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (PresentationVariable.scalarMultiplierVar ρ, i)) ^ cn ρ) *
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                (X (PresentationVariable.firstSingleton, i)) ^ initialExponent N q d t *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1) (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.scalarMultiplierVar ρ, i)) ^ cn ρ) *
        X (zeroCoordIndex2 N q d t (PresentationVariable.scalarMultiplierVar ρ₀, i)) ^ (p ^ wittOrder N q
            t * (cn ρ₀ - initialExponent N q d t) - (wittOrder N q t + 1) * W)) *
      ((wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.scalarMultiplierVar ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                (X (PresentationVariable.firstSingleton, i))) ^ initialExponent N q d t *
      (X (zeroCoordIndex2 N q d t (PresentationVariable.scalarMultiplierVar ρ₀, i)) ^ ((wittOrder N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1)
            (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, hFrobeniusLiftX, ← pow_mul,
        ← pow_mul, hPowMulCnSplit,
      pow_add, pow_add]
    ring
  have hchain := ev_eq_extended_pullback_at_sum N q d t hF σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ hDetCoeffNeZero a P W hWs
  have hSAux := ev_mem_exact_weight_mul_succ hS (ev_transformed_family_mem_exact_weight hL (inverseWittMatrix p N q d σ B i (matrixIndex ρ₀)) hPExactWeight3)
  have hMulGammaBound : ((wittOrder N q t : ℝ) + 1) * γ ≤ complexityBound N q d t u := by
    have h1 : (((wittOrder N q t + 1) * baseWeightBound N q d t : ℕ) : ℝ) ≤ complexityBound N q d t u := by
      exact_mod_cast order_mul_baseWeight_le_complexity N q d t u
    push_cast at h1
    nlinarith
  have hCoeffMem : ∀ j, ∀ l < wittOrder N q t + 1, (baseWittFamily p N q d t i ρ₀ a j).coeff l ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittOrder N q t + 1))) := by
    intro j l hl
    have h := linear_family_coeff_mem_weight_at_most N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [fin_cases_one_eq_one] at h
  have hE : ∀ j, ∀ l < wittOrder N q t + 1, (formalCorrectionFamily p N q d t i ρ₀ a j).coeff l ∈
      exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittOrder N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [formalCorrectionFamily, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [formalCorrectionFamily, Fin.cases_succ]
      exact mem_exactWeight_iff.2 fun a' ha' =>
        (hL p (PrimeCoordinates.PrimeFieldClosure p) _ (wittOrder N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : PresentationEquation N q d), i)) l hl a' ha').2
  have hEval : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittOrder N q t + 1)
      (baseWittFamily p N q d t i ρ₀ a + evaluatedCorrectionFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a)
        (extendedMatrixPullback p N q d t σ B i (matrixIndex ρ₀) P) - lowWeightExpansion p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a P ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) *
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (1 * (((wittOrder N q t : ℝ) + 1) * γ)) :=
    ev_add_sub_linear_mem_relation (extendedMatrixPullback p N q d t σ B i (matrixIndex ρ₀) P) hSAux hMulGammaBound zero_le_one
      (baseWittFamily p N q d t i ρ₀ a) (evaluatedCorrectionFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a)
      (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) (formalCorrectionFamily p N q d t i ρ₀ a) hCoeffMem hE
          (fun _ => rfl)
  have hExpansion21 : (∏ ρ, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (PresentationVariable.scalarMultiplierVar ρ, i)) ^ cn ρ) *
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                (X (PresentationVariable.firstSingleton, i)) ^ initialExponent N q d t *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1) (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P -
      scaledAuxiliaryTerm p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.scalarMultiplierVar ρ, i)) ^ cn ρ) *
        X (zeroCoordIndex2 N q d t (PresentationVariable.scalarMultiplierVar ρ₀, i)) ^ (p ^ wittOrder N q
            t * (cn ρ₀ - initialExponent N q d t) - (wittOrder N q t + 1) * W)) *
      ((((wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.scalarMultiplierVar ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                (X (PresentationVariable.firstSingleton, i))) ^ initialExponent N q d t -
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.n' ρ₀, i)) ^
          initialExponent N q d t)) *
      (X (zeroCoordIndex2 N q d t (PresentationVariable.scalarMultiplierVar ρ₀, i)) ^ ((wittOrder N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1)
            (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.scalarMultiplierVar ρ, i)) ^ cn ρ) *
        X (zeroCoordIndex2 N q d t (PresentationVariable.scalarMultiplierVar ρ₀, i)) ^ (p ^ wittOrder N q
            t * (cn ρ₀ - initialExponent N q d t) - (wittOrder N q t + 1) * W)) *
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.n' ρ₀, i)) ^
          initialExponent N q d t) *
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittOrder N q t + 1)
        (baseWittFamily p N q d t i ρ₀ a + evaluatedCorrectionFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a)
          (extendedMatrixPullback p N q d t σ B i (matrixIndex ρ₀) P) - lowWeightExpansion p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a
              P) := by
    rw [hsplit, scaledAuxiliaryTerm, ← hchain]
    ring
  rw [hExpansion21]
  have hWeightEstimate5 := scaled_nat_sub_div_pow_eq hWCastEq2 hThresholdLeCount hScaledWLe2
  have hErasedProd : (∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
      (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.scalarMultiplierVar ρ, i)) ^ cn ρ) *
      X (zeroCoordIndex2 N q d t (PresentationVariable.scalarMultiplierVar ρ₀, i)) ^ (p ^ wittOrder N q t * (cn ρ₀ - initialExponent N q d t) - (wittOrder N q t + 1) * W) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (((weightDenominator N q d t * initialExponent N q d t : ℕ) : ℝ) - initialExponent N q d
              t - ((wittOrder N q t : ℝ) + 1) * γ) := by
    have h1 := prod_pow_mem_weightAtMost2 (K := PrimeCoordinates.PrimeFieldClosure p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
          (X (PresentationVariable.scalarMultiplierVar ρ, i)))
      cn (fun _ => 1) (fun ρ _ => frobenius_lift_X_mem_weight_at_most (wittOrder N q t) 1 _)
    have h2 := X_zero_pow_mem_weight_at_most (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := PresentationVariable N q d × Fin d)
        (wittOrder N q t) 1 (PresentationVariable.scalarMultiplierVar ρ₀, i)
      (p ^ wittOrder N q t * (cn ρ₀ - initialExponent N q d t) - (wittOrder N q t + 1) * W)
    refine mem_weightAtMost_mono2 (le_of_eq ?_) (mul_mem_weightAtMost h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
        ((weightDenominator N q d t * initialExponent N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
          ((weightDenominator N q d t * initialExponent N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ wittOrder N q t * (cn ρ₀ - initialExponent N q d t) - (wittOrder N q t + 1) * W : ℕ) : ℝ) *
        ((1 : PresentationVariable N q d × Fin d → ℝ) (PresentationVariable.scalarMultiplierVar ρ₀, i) / (p : ℝ) ^ wittOrder N q t) =
        (cn ρ₀ : ℝ) - initialExponent N q d t - ((wittOrder N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, hWeightEstimate5]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have hParameterBoundNat := initial_cost_le_multiplier_bound N q d t
  have hParameterBound6 : (initialExponent N q d t : ℝ) * (weightDenominator N q d t + 1) + baseWeightBound N q d t + 1 ≤ localWeightBudget N q d t := by
    exact_mod_cast hParameterBoundNat
  have hOneLeFactor : (1 : ℝ) ≤ initialExponent N q d t := by
    have := four_add_four_mul_le_initialExponent N q d t
    have h4 : 1 ≤ initialExponent N q d t := by omega
    exact_mod_cast h4
  have hProductEq2 : ((weightDenominator N q d t * initialExponent N q d t : ℕ) : ℝ) = (weightDenominator N q d t : ℝ) * initialExponent N q d t := by
    push_cast; ring
  refine add_mem ?_ ?_
  · have hx : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.scalarMultiplierVar ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.firstSingleton, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 2 := by
      have h := mul_mem_weightAtMost (frobenius_lift_X_mem_weight_at_most (p := p) (K := PrimeCoordinates.PrimeFieldClosure p)
          (ι := PresentationVariable N q d × Fin d) (wittOrder N q t) 1 (PresentationVariable.scalarMultiplierVar ρ₀, i))
        (frobenius_lift_X_mem_weight_at_most (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := PresentationVariable N q d × Fin d) (wittOrder N q t) 1
            (PresentationVariable.firstSingleton, i))
      refine mem_weightAtMost_mono2 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.n' ρ₀, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 2 :=
      mem_weightAtMost_mono2 (by simp only [Pi.one_apply]; norm_num)
          (frobenius_lift_X_mem_weight_at_most (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := PresentationVariable N q d × Fin d)
              (wittOrder N q t) 1 _)
    have hXPowMul : X (zeroCoordIndex2 N q d t (PresentationVariable.scalarMultiplierVar ρ₀, i)) ^ ((wittOrder N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1) (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (((wittOrder N q t : ℝ) + 1) * γ + γ) := by
      refine mem_weightAtMost_mono2 (le_of_eq ?_) (mul_mem_weightAtMost
          (X_zero_pow_mem_weight_at_most (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := PresentationVariable N q d × Fin d) (wittOrder N q t) 1
        (PresentationVariable.scalarMultiplierVar ρ₀, i) ((wittOrder N q t + 1) * W)) (ev_linear_family_mem_weight_at_most N q d t hL i a
            (mem_weight_at_most_of_exact_weight hPExactWeight3)))
      have hp : (p : ℝ) ^ wittOrder N q t ≠ 0 := pow_ne_zero _
          (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, hWCastEq2]
      push_cast
      field_simp
    have hrel : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.scalarMultiplierVar ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.firstSingleton, i)) -
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.n' ρ₀, i)) ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (indexed_lift_mem_relation_space N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀)
    have h := mul_mem_submodule_mul_weightAtMost (pow_sub_pow_mul_mem_weight_product (by norm_num) hx hy hXPowMul hrel
        (initialExponent N q d t)) hErasedProd
    refine mem_mul_weight_at_most_of_le ?_ h
    nlinarith [hProductEq2, hParameterBound6, hγ, hOneLeFactor]
  · have hLiftAux := pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most (p := p) (K := PrimeCoordinates.PrimeFieldClosure p)
        (ι := PresentationVariable N q d × Fin d) (wittOrder N q t) 1 (PresentationVariable.n' ρ₀, i)) (initialExponent N q d t)
    have h := mul_mem_submodule_mul_weightAtMost hEval (mul_mem_weightAtMost hErasedProd hLiftAux)
    refine mem_mul_weight_at_most_of_le ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [hProductEq2, hParameterBound6, hγ, hOneLeFactor]
end RingParameters

section main

theorem shifted_weight_bound_of_exact_weight {m N : ℕ} {P' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D)
    (hfr : ∀ k, P' ∈ weightAtLeast p _ (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 {k}) L) (hD : D ≤ N * L + S0)
    (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have hd : ∀ k, L ≤ indexWeight p (indicatorWeight2 {k}) b := fun k => mem_weightAtLeast_iff.1 (hfr k) b hb
  have hSumWeightsEqD : ∑ k, indexWeight p (indicatorWeight2 {k}) b = D := by
    rw [← mem_exactWeight_iff.1 hP' b hb, index_weight_eq_sum_indicator_weights 1 b]
    simp
  rw [index_weight_eq_sum_indicator_weights]
  have hk : ∀ k, (w + c k) * indexWeight p (indicatorWeight2 {k}) b ≤
      w * indexWeight p (indicatorWeight2 {k}) b + (c k * L + (indexWeight p (indicatorWeight2 {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumWeightsEqD, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib,
    hSumWeightsEqD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem auxiliary_relation_of_weight_estimates (hL : LinearCombinationWeightSpec) (hS : HomogenizedSlotDegreeSpec) (hR : RelationSlotDegreeSpec)
    (hT : ExactWeightHomogeneitySpec)
    (hF : InverseSubstitutionSpec) : WeightedEvaluationReduction2 := by
  intro N q d t u hN hd p _ hpk R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hDetCoeffNeZero c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, energyWeightedEvaluation, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, hWCastEq2, hWs⟩ := hT p (PrimeCoordinates.PrimeFieldClosure p) N (wittOrder N q t) P γ hP
  have hWCastEq2 := hWCastEq2 hP0
  have hGammaNonneg8 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← mem_exactWeight_iff.1 hP b hb]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hForallF : ∀ f : Fin (weightDenominator N q d t * initialExponent N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = weightDenominator N q d t * initialExponent N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have hExistsRho : ∀ f : Fin (weightDenominator N q d t * initialExponent N q d t) → Fin d, ∃ ρ,
      (wittOrder N q t + 1) * baseWeightBound N q d t + initialExponent N q d t ≤ (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ fiberIndex2 : Fin d, ((wittOrder N q t + 1) * baseWeightBound N q d t + initialExponent N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [hForallF f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, weightDenominator_mul_initialExponent] at h1
    exact lt_irrefl _ h1
  choose ρ₀ hFiberCardLower2 using hExistsRho
  have he1 := one_le_weightDenominator N q t hd
  have heR : (0 : ℝ) < weightDenominator N q d t := by exact_mod_cast he1
  have hFactorLower : (4 : ℝ) + 4 * d * N ≤ initialExponent N q d t := by exact_mod_cast four_add_four_mul_le_initialExponent N q d t
  have hParameterBoundNat := initial_cost_le_multiplier_bound N q d t
  have hParameterBound6 : (initialExponent N q d t : ℝ) * (weightDenominator N q d t + 1) + baseWeightBound N q d t + 1 ≤ localWeightBudget N q d t := by
    exact_mod_cast hParameterBoundNat
  have hGammaBound2 : γ ≤ baseWeightBound N q d t := hγ
  have hGammaBoundCast : (baseWeightBound N q d t : ℝ) = N * (importedKappa9 N q t + importedKappa8 N q) * initialExponent N q d t := by
    unfold baseWeightBound; push_cast; ring
  refine ⟨∑ f, scaledAuxiliaryTerm p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have affine_height_le_projection_add_const := auxiliary_term_mem_weight_at_most N q d t hL hR σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((wittOrder N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num)
          (by norm_num)
      (by norm_num) (fun l => by rw [fin_cases_one_eq_one]; simp) (by norm_num)
      (by rw [fin_cases_one_eq_one]; exact mem_weight_at_most_of_exact_weight
            (ev_mem_exact_weight_mul_succ hS (ev_transformed_family_mem_exact_weight hL _ hP)))
    have h := scaled_auxiliary_term_mem_weight_at_most N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _
        (fun _ => rfl) rfl affine_height_le_projection_add_const (hForallF f)
    refine mem_weightAtMost_mono2 ?_ h
    have hThresholdLeCount : initialExponent N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := hFiberCardLower2 f; omega
    have hScaledWLe2 : (wittOrder N q t + 1) * W ≤ p ^ wittOrder N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - initialExponent N q d t) := by
      have h1 : (W : ℝ) ≤ baseWeightBound N q d t * (p : ℝ) ^ wittOrder N q t := by
        rw [hWCastEq2]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have hWUpper3 : W ≤ baseWeightBound N q d t * p ^ wittOrder N q t := by exact_mod_cast h1
      have h2 : (wittOrder N q t + 1) * baseWeightBound N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - initialExponent N q d t := by
        have := hFiberCardLower2 f; omega
      calc (wittOrder N q t + 1) * W ≤ (wittOrder N q t + 1) * (baseWeightBound N q d t * p ^ wittOrder N q t) :=
            Nat.mul_le_mul_left _ hWUpper3
        _ = p ^ wittOrder N q t * ((wittOrder N q t + 1) * baseWeightBound N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hWeightEstimate5 := scaled_nat_sub_div_pow_eq hWCastEq2 hThresholdLeCount hScaledWLe2
    have e1 : ((p ^ wittOrder N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - initialExponent N q d t) - (wittOrder N
        q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ wittOrder N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - initialExponent
            N q d t -
          ((wittOrder N q t : ℝ) + 1) * γ := by rw [mul_one_div, hWeightEstimate5]
    rw [e1]
    push_cast
    nlinarith [hParameterBound6, hGammaBound2, hGammaNonneg8]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((importedKappa11 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (weightDenominator N q d t : ℝ)) with hScalarCondition
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ importedKappa11 N q d t := by unfold importedKappa11; omega
      rw [hA]; exact_mod_cast h
    have hTZeroMulEqHalf : t0 * weightDenominator N q d t = 1 / 2 := by rw [hScalarCondition]; field_simp
    have hTZeroPos : 0 < t0 := by rw [hScalarCondition]; positivity
    set errorTerm : ℝ := ((wittOrder N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((importedKappa9 N q t : ℝ) * initialExponent N q d t * ∑ k, c (ρ₀ f) k + N * importedKappa8 N q * initialExponent N q d t) with hBSub
    have hP' := ev_transformed_family_mem_exact_weight hL (inverseWittMatrix p N q d σ B i (matrixIndex (ρ₀ f))) hP
    have hMemWeightAtMost : extendedMatrixPullback p N q d t σ B i (matrixIndex (ρ₀ f)) P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) errorTerm := by
      refine ev_mem_weight_at_most_of_shifted_weights hS _ ?_
      have hw : (fun k : Fin N => (wittOrder N q t :
          ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
              Fin (N + 1) → ℝ) k.succ) =
          fun k => ((wittOrder N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := shifted_weight_bound_of_exact_weight (w := ((wittOrder N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (importedKappa9 N q t : ℝ) * initialExponent N q d t) (S0 := N * importedKappa8 N q * initialExponent N q d t)
        (fun k => by have := hfr (matrixIndex (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [hGammaBoundCast] at hGammaBound2; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine mem_weightAtMost_mono2 (le_of_eq ?_) h
      rw [hBSub]
      try ring
    have affine_height_le_projection_add_const := auxiliary_term_mem_weight_at_most N q d t hL hR σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) a P
      (fun x => variableWeight N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0)
          (2 * A + t0 + 2) 2
      (2 * A + t0 - 2 * d * N) errorTerm rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith
              [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) hMemWeightAtMost
    have h := scaled_auxiliary_term_mem_weight_at_most N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) _ W a P
        (fun x => variableWeight N q d t c h' x.1)
      (2 * A + t0) (3 * A - ((importedKappa9 N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * importedKappa8 N q) + t0) _
          (fun _ => rfl) rfl affine_height_le_projection_add_const (hForallF f)
    refine mem_weightAtMost_mono2 ?_ h
    rw [nullWeightThreshold_zero_div_degree N q t u hd h']
    have hThresholdLeCount : initialExponent N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := hFiberCardLower2 f; omega
    have hScaledWLe2 : (wittOrder N q t + 1) * W ≤ p ^ wittOrder N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - initialExponent N q d t) := by
      have h1 : (W : ℝ) ≤ baseWeightBound N q d t * (p : ℝ) ^ wittOrder N q t := by
        rw [hWCastEq2]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have hWUpper3 : W ≤ baseWeightBound N q d t * p ^ wittOrder N q t := by exact_mod_cast h1
      have h2 : (wittOrder N q t + 1) * baseWeightBound N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - initialExponent N q d t := by
        have := hFiberCardLower2 f; omega
      calc (wittOrder N q t + 1) * W ≤ (wittOrder N q t + 1) * (baseWeightBound N q d t * p ^ wittOrder N q t) :=
            Nat.mul_le_mul_left _ hWUpper3
        _ = p ^ wittOrder N q t * ((wittOrder N q t + 1) * baseWeightBound N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hWeightEstimate5 := scaled_nat_sub_div_pow_eq hWCastEq2 hThresholdLeCount hScaledWLe2
    have e1 : ((p ^ wittOrder N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - initialExponent N q d t) - (wittOrder N
        q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ wittOrder N q t) =
            (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - initialExponent N q d t -
          ((wittOrder N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← hWeightEstimate5]; ring
    rw [e1, hBSub, ← hA]
    push_cast
    have hProductEq2 : (weightDenominator N q d t : ℝ) * initialExponent N q d t * t0 = initialExponent N q d t / 2 := by
      rw [mul_comm (weightDenominator N q d t : ℝ), mul_assoc, mul_comm (weightDenominator N q d t : ℝ) t0, hTZeroMulEqHalf]; ring
    linarith [hProductEq2, hFactorLower]
  · have hLiftSum : (∑ ρ, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.scalarMultiplierVar ρ, i))) ^ (weightDenominator N q d t * initialExponent N q d t) =
        ∑ f : Fin (weightDenominator N q d t * initialExponent N q d t) → Fin d, ∏ ρ,
            wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.scalarMultiplierVar ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have hExpansion21 : energyWeightedEvaluation p N q d t (wittOrder N q t + 1) i a P - ∑ f,
        scaledAuxiliaryTerm p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (PresentationVariable.energy, i)) ^ initialExponent N q d t -
          ((∑ ρ, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (PresentationVariable.scalarMultiplierVar ρ, i))) ^
            weightDenominator N q d t * wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (PresentationVariable.firstSingleton, i))) ^ initialExponent N q d t) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1)
              (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P +
        ∑ f : Fin (weightDenominator N q d t * initialExponent N q d t) → Fin d,
          ((∏ ρ, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (PresentationVariable.scalarMultiplierVar ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.firstSingleton, i)) ^
              initialExponent N q d t *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1)
                (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P -
          scaledAuxiliaryTerm p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f)
              (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hLiftSum, energyWeightedEvaluation, mul_pow, ← pow_mul]
      ring
    rw [hExpansion21]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ =>
        auxiliary_difference_mem_relation_product N q d t u hL hS hF σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i
      (ρ₀ f) _ W a P γ (hDetCoeffNeZero i (matrixIndex (ρ₀ f))) hP hGammaNonneg8 hγ hWCastEq2 hWs (hFiberCardLower2 f) (hForallF f))
    have hx : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.energy, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((weightDenominator N q d t : ℝ) + 1) :=
      mem_weightAtMost_mono2 (by simp only [Pi.one_apply]; linarith)
          (frobenius_lift_X_mem_weight_at_most (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := PresentationVariable N q d × Fin d)
              (wittOrder N q t) 1 _)
    have hs : ∑ ρ, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.scalarMultiplierVar ρ, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      mem_weightAtMost_mono2 (by simp only [Pi.one_apply]; rfl)
          (frobenius_lift_X_mem_weight_at_most (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := PresentationVariable N q d × Fin d)
              (wittOrder N q t) 1 _)
    have hy : (∑ ρ, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.scalarMultiplierVar ρ, i))) ^ weightDenominator N q d t *
          wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.firstSingleton, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((weightDenominator N q d t : ℝ) + 1) :=
      mem_weightAtMost_mono2 (by simp only [Pi.one_apply, mul_one]; rfl)
        (mul_mem_weightAtMost (pow_mem_weight_le hs (weightDenominator N q d t)) (frobenius_lift_X_mem_weight_at_most (p := p) (K := PrimeCoordinates.PrimeFieldClosure p)
            (ι := PresentationVariable N q d × Fin d) (wittOrder N q t) 1 (PresentationVariable.firstSingleton, i)))
    have h := pow_sub_pow_mul_mem_weight_product (by positivity) hx hy
        (ev_linear_family_mem_weight_at_most N q d t hL i a (mem_weight_at_most_of_exact_weight hP))
      (lifted_tag_relation_mem_relation_space N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) (initialExponent N q d t)
    refine mem_mul_weight_at_most_of_le ?_ h
    nlinarith [hParameterBound6, hGammaBound2, hGammaNonneg8]
end main

theorem weighted_evaluation_reduction : WeightedEvaluationReduction2 :=
  auxiliary_relation_of_weight_estimates linearCombination_support_weights twistedVariable_slotDegrees relationVariable_slotDegrees exact_weight_homogeneity
      inverse_substitution_eval


end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
