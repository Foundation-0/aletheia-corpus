/- Reading edition
Combines lifted signed minor relations with homogeneous binary form evaluations to control
product weights, and verifies the determinant condition for inverse Witt matrices.
-/

import P.ExplicitBounds.W.WittWeightProductsAndBinaryForms

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore WittWeightEstimates

theorem auxiliary_degree_and_weight_bounds {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * localWeightBudget N q d t ≤ complexityBound N q d t u ∧
    d * (initialExponent N q d t + localWeightBudget N q d t) ≤ complexityBound N q d t u ∧
    d * (initialExponent N q d t + baseWeightBound N q d t + localWeightBudget N q d t) + d * finalWeightBound N
        (wittOrder N q t) (baseWeightBound N q d t) +
      d * stageIncrement N q d t ≤ halfWeightBudget N q d t u ∧
    d * ((N + 1) * stageIncrement N q d t) + d * (initialExponent N q d t + stageIncrement N q d t) ≤ halfWeightBudget N q d t u ∧
    stageIncrement N q d t ≤ complexityBound N q d t u ∧ substitutionPower N q t ≤ complexityBound N q d t u ∧
        1 ≤ complexityBound N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + wittOrder N q t + substitutionPower N q t + importedKappa11 N q d t +
      initialExponent N q d t + weightDenominator
      N q d t + scalarExponent N q t +
    baseWeightBound N q d t + stageIncrement N q d t + stageOverhead N q d t u + stageCost2 N q d t u (d +
        1) + stageExponent3 N q d t u (d + 1) +
    defaultVariableWeight N q d t + typeCount N q t + 10 := ⟨_, rfl⟩
  have hk : complexityBound N q d t u = S ^ 8 := by rw [hS]; rfl
  have hHalfEighthPower : halfWeightBudget N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have hTenLeS : 10 ≤ S := by omega
  have hNLeS : N ≤ S := by omega
  have hdLeS : d ≤ S := by omega
  have hTS : initialExponent N q d t ≤ S := by omega
  have hAuxParamLeS : baseWeightBound N q d t ≤ S := by omega
  have hDeltaBoundLeS : stageIncrement N q d t ≤ S := by omega
  have hNDLeS : wittOrder N q t ≤ S := by omega
  have hrS : substitutionPower N q t ≤ S := by omega
  have hA1 : 1 ≤ importedKappa11 N q d t := by unfold importedKappa11; omega
  have hTMulSuccLe : initialExponent N q d t * (weightDenominator N q d t + 1) ≤ stageOverhead N q d t u := by
    unfold stageOverhead
    have h1 : initialExponent N q d t * (weightDenominator N q d t + 1) ≤
        2 * initialExponent N q d t * (2 * importedKappa11 N q d t * weightDenominator N q d t + 2 * importedKappa11 N q d t) +
            initialExponent N q d t +
          2 * stageIncrement N q d t * N := by
      have hAuxLeKappaMulAdd : weightDenominator N q d t ≤ 2 * importedKappa11 N q d t * weightDenominator N q d t + 2 * importedKappa11 N q d t := by
        have : weightDenominator N q d t ≤ importedKappa11 N q d t * weightDenominator N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : initialExponent N q d t * (weightDenominator N q d t + 1) ≤
          initialExponent N q d t * (2 * importedKappa11 N q d t * weightDenominator N q d t + 2 * importedKappa11 N q d t) +
              initialExponent N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hAuxLeKappaMulAdd) _
      have hTMulKappaSumLe : initialExponent N q d t * (2 * importedKappa11 N q d t * weightDenominator N q d t + 2 * importedKappa11 N q d t) ≤
          2 * initialExponent N q d t * (2 * importedKappa11 N q d t * weightDenominator N q d t + 2 * importedKappa11 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : initialExponent N q d t * (weightDenominator N q d t + 1) + baseWeightBound N q d t + scalarExponent N q t + typeCount N q t + 4 ≤
      S := by omega
  have hBasePowLeFourth : localWeightBudget N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have hAuxProductBound : finalWeightBound N (wittOrder N q t) (baseWeightBound N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : homogeneousDegreeBound (wittOrder N q t) (baseWeightBound N q d t) = stageIncrement N q d t := rfl
    unfold finalWeightBound
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hNLeS) (by omega)) (by omega)
  have hTenMulFourthLeFifth : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ hTenLeS
  have hTenMulCubeLeFourth : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ hTenLeS
  have hTenMulSqLeCube : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ hTenLeS
  have hThousandMulFifthLeEighth : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left hTenLeS 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have hSLeEighth : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * localWeightBudget N q d t ≤ S * S ^ 4 := Nat.mul_le_mul hdLeS hBasePowLeFourth
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (initialExponent N q d t + localWeightBudget N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul hdLeS (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hHalfEighthPower, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (initialExponent N q d t + baseWeightBound N q d t + localWeightBudget N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul hdLeS (by omega)
    have h2 : d * finalWeightBound N (wittOrder N q t) (baseWeightBound N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul hdLeS hAuxProductBound
    have h3 : d * stageIncrement N q d t ≤ S * S := Nat.mul_le_mul hdLeS hDeltaBoundLeS
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hHalfEighthPower, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * stageIncrement N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul hdLeS (Nat.mul_le_mul (by omega) hDeltaBoundLeS)
    have h2 : d * (initialExponent N q d t + stageIncrement N q d t) ≤ S * (S + S) := Nat.mul_le_mul hdLeS (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact hDeltaBoundLeS.trans hSLeEighth
  · rw [hk]; exact hrS.trans hSLeEighth
  · rw [hk]; exact (by omega : 1 ≤ S).trans hSLeEighth

section WeightSection
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem frobenius_lift_C {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : wittFrobeniusSubstitution p dep K (C c) =
    C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

theorem map_rename_signed_minor {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : PresentationVariable N q d => (l, i)) (signedMaximalMinor2 (N := N) (q := q) (d := d) R j)) =
      signedMinorPoly K (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j := by
  rw [signedMaximalMinor2, signedMinorPoly, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem lift_mem_relation_space_of_one_le_bound (hKey16 : LiftedRelationMembership) (σ : Fin d →
    (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hk : 1 ≤ complexityBound N q d t u) :
    wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (C (M₀ : PrimeCoordinates.PrimeFieldClosure p) * signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁ -
            X (PresentationVariable.g, i) * X (PresentationVariable.a,
                i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1)
                (complexityBound N q d t u)
              (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) ∧
    wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (C (M₀ : PrimeCoordinates.PrimeFieldClosure p) * (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂ +
            C (shiftCoeff2 : PrimeCoordinates.PrimeFieldClosure p) * signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁) - X (PresentationVariable.g, i) * X
                    (PresentationVariable.fifthSingleton, i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
                        (wittOrder N q t + 1) (complexityBound N q d t u)
              (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) := by
  have key := fun x => hKey16 N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [auxiliaryRelations, presentationEquationPolynomial, map_rename_signed_minor]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [auxiliaryRelations, presentationEquationPolynomial, map_rename_signed_minor]

end WeightSection

section SlotSection
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem mem_relation_space_mul_weight_at_most (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hr1 : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p)
        (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
            (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁ - X (PresentationVariable.g,
                i) * X (PresentationVariable.a, i)) ∈ relationSpace p
                (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)))
    (hFrobMem : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
        wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
            (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂ + C (shiftCoeff2 :
                (PrimeCoordinates.PrimeFieldClosure p)) * signedMinorPoly
                (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁) -
        X (PresentationVariable.g, i) * X (PresentationVariable.fifthSingleton,
            i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)))
    (h : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.g, i)) ^ δ *
            aeval ![wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
                wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.a, i)),
                wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
                    wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                    (X (PresentationVariable.fifthSingleton, i))]
                        (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) h) -
      C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ * wittFrobeniusSubstitution p (fun _ :
          PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
              (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁,
                  signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
                      PresentationVariable N q d), i)) j₂] h) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) * weightAtMost p
          (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
              (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, frobenius_lift_C] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, frobenius_lift_C, frobenius_lift_C] at hFrobMem
  have hFrobeniusLift : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
          PresentationVariable N q d), i)) j₁,
          signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
              PresentationVariable N q d), i)) j₂] h) =
      aeval ![wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p)
          (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
              PresentationVariable N q d), i)) j₁),
              wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                  (PrimeCoordinates.PrimeFieldClosure p)
                      (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                          ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
        wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        ((![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
            PresentationVariable N q d), i)) j₁,
            signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
                PresentationVariable N q d), i)) j₂] : Fin 2 →
                    MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j)) =
        ![wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p)
            (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
                PresentationVariable N q d), i)) j₁),
                wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
                    wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                        (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                            ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [aeval_shear_binary_form, hFrobeniusLift, ← aeval_mul_of_is_homogeneous hh, ← aeval_mul_of_is_homogeneous hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X l) ∈ weightAtMost p
      (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 1 :=
          fun l => frobenius_lift_x_mem_weight_one2 (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p)) (wittOrder N q t) l
  refine relax_mul_weight_bound _ (aeval_sub_aeval_mem_submodule_mul_weight (b := 0) (c := (N : ℝ) + 1) _ _ _
      (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_mul_weight_of_nonneg _ le_rfl ?_
      show wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.g, i)) * wittFrobeniusSubstitution p
          (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (PresentationVariable.a, i)) -
        C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
            PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁) ∈ _
      have e : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
          wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
          (X (PresentationVariable.g, i)) * wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
              wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (PresentationVariable.a, i)) -
          C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                  (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁) =
          -(C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                  (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁) - wittFrobeniusSubstitution p
                  (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                      (X (PresentationVariable.g, i)) * wittFrobeniusSubstitution p (fun _ :
                          PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_mul_weight_of_nonneg _ le_rfl ?_
      show wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p)
          (X (PresentationVariable.g, i)) * (wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
              wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (PresentationVariable.fifthSingleton, i)) -
          algebraMap (PrimeCoordinates.PrimeFieldClosure p) _ (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p
              (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                  (X (PresentationVariable.a, i))) -
        C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
            PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂) ∈ _
      have e : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
          wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
          (X (PresentationVariable.g, i)) * (wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
              wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (PresentationVariable.fifthSingleton, i)) -
          algebraMap (PrimeCoordinates.PrimeFieldClosure p) _ (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p
              (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                  (X (PresentationVariable.a, i))) -
          C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                  (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂) =
          -(C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * (wittFrobeniusSubstitution p (fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                  (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂) + C
                  (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
                      PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                           (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                               (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁)) -
            wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                (PrimeCoordinates.PrimeFieldClosure p)
                    (X (PresentationVariable.g, i)) * wittFrobeniusSubstitution p (fun _ :
                        PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                        (X (PresentationVariable.fifthSingleton, i))) +
          (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) • (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p
                   (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                       (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                           ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁) -
            wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                (PrimeCoordinates.PrimeFieldClosure p)
                    (X (PresentationVariable.g, i)) * wittFrobeniusSubstitution p (fun _ :
                        PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                        (X (PresentationVariable.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem hFrobMem) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.g, i)) * wittFrobeniusSubstitution p
          (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (PresentationVariable.a, i)) ∈ _
      exact mem_weight_at_most_of_le2 (mul_mem_weightAtMost (hX1 _) (hX1 _)) (by linarith)
    · show wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p)
          (X (PresentationVariable.g, i)) * (wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
              wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (PresentationVariable.fifthSingleton, i)) -
          algebraMap (PrimeCoordinates.PrimeFieldClosure p) _ (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p
              (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                  (X (PresentationVariable.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact mem_weight_at_most_of_le2 (mul_mem_weightAtMost (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _))))
          (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
        PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
              ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁) ∈ _
      exact mem_weight_at_most_of_le2 (mul_mem_weightAtMost (constant_mem_weight_at_most le_rfl _)
          (frobenius_minor_mem_weight_at_most (wittOrder N q t) N _ j₁))
          (by linarith)
    · show C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
        PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
              ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂) ∈ _
      exact mem_weight_at_most_of_le2 (mul_mem_weightAtMost (constant_mem_weight_at_most le_rfl _)
          (frobenius_minor_mem_weight_at_most (wittOrder N q t) N _ j₂))
          (by linarith)

end SlotSection

theorem mem_weight_at_least_of_le {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {ω : ι → ℝ}
    {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtLeast p dep K ω x) (h : y ≤ x) : Q ∈ weightAtLeast p dep K ω y :=
  mem_weightAtLeast_iff.2 fun a ha => h.trans (mem_weightAtLeast_iff.1 hQ a ha)

theorem inverse_witt_det_coeff_zero_ne_zero {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (inverseWittMatrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [inverseWittMatrix, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (PrimeCoordinates.PrimeFieldClosure p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

theorem frobenius_lift_aeval_fin_two {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    wittFrobeniusSubstitution p dep K (aeval f h) = aeval (fun j => wittFrobeniusSubstitution p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem product_weight_at_most_max {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
    (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (hKeyLemma2 : LiftedRelationMembership)
    (hOneLeBound3 : 1 ≤ complexityBound N q d t u) (h : Fin d → MvPolynomial (Fin 2)
        (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ stageIncrement N q d t) {δ₁ : ℝ}
    (hProdMem6 : ∏ i, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
        wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.energy, i)) ^ initialExponent N q d t * wittFrobeniusSubstitution p (fun _ :
            PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁,
                    signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                        ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂] (h i)) ∈
      (auxiliaryNullSpace p N q d σ (wittOrder N q t + 1) (complexityBound N q d t u)
          (auxiliaryRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
          (variableWeight N q d t c h') (nullWeightThreshold N q d t u h') (nullExponent N q d t u) 1 ⊔
              relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
              (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1))) * weightAtMost p
          (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 δ₁) :
    liftedEnergyGProduct p N q d t * liftedBinaryFormProduct2 p N q d t (fun i => shearBinaryForm (shiftCoeff2 :
        (PrimeCoordinates.PrimeFieldClosure p)) (h i)) ∈
      (auxiliaryNullSpace p N q d σ (wittOrder N q t + 1) (complexityBound N q d t u)
          (auxiliaryRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
          (variableWeight N q d t c h') (nullWeightThreshold N q d t u h') (nullExponent N q d t u) 1 ⊔
              relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
              (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1))) * weightAtMost p
          (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        (max (δ₁ + d * stageIncrement N q d t) (0 + d * ((N + 1) * stageIncrement N q d t) +
            d * (initialExponent N q d t + stageIncrement N q d t))) := by
  classical
  have hIndexedBound := fun i => lift_mem_relation_space_of_one_le_bound hKeyLemma2 σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i hOneLeBound3
  have hX1 : ∀ l, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X l) ∈ weightAtMost p
      (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 1 :=
          fun l => frobenius_lift_x_mem_weight_one2 (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p)) (wittOrder N q t) l
  have hDeltaBoundNonneg : (0 : ℝ) ≤ stageIncrement N q d t := Nat.cast_nonneg _
  have hTNonneg : (0 : ℝ) ≤ initialExponent N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hDeltaCastLe : ∀ i, (δ i : ℝ) ≤ stageIncrement N q d t := fun i => by exact_mod_cast hle i
  have hFrobeniusProdEq : liftedEnergyGProduct p N q d t = ∏ i, wittFrobeniusSubstitution p (fun _ :
      PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (PresentationVariable.energy, i)) ^ initialExponent N q d t * wittFrobeniusSubstitution p (fun _ :
          PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.g, i)) ^ stageIncrement N q d t := by
    simp only [liftedEnergyGProduct, map_prod, map_mul, map_pow]
  have hEvalFamilyEq : liftedBinaryFormProduct2 p N q d t (fun i => shearBinaryForm (shiftCoeff2 :
      (PrimeCoordinates.PrimeFieldClosure p)) (h i)) =
      ∏ i, aeval (fun j => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
          wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
          ((![X (PresentationVariable.a, i), X (PresentationVariable.fifthSingleton, i)] : Fin 2 →
              MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j))
        (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i)) := by
    simp only [liftedBinaryFormProduct2, map_prod, frobenius_lift_aeval_fin_two]
  have eA : ∀ i, (fun j => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      ((![X (PresentationVariable.a, i), X (PresentationVariable.fifthSingleton, i)] : Fin 2 →
          MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j)) =
      ![wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.a, i)),
          wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.fifthSingleton, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at hEvalFamilyEq
  rw [hFrobeniusProdEq, hEvalFamilyEq, ← Finset.prod_mul_distrib]
  have eT : ∀ i, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (PresentationVariable.energy, i)) ^ initialExponent N q d t * wittFrobeniusSubstitution p (fun _ :
          PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.g, i)) ^ stageIncrement N q d t *
      aeval ![wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.a, i)),
          wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.fifthSingleton, i))]
                  (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i)) =
      (wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p)
          (X (PresentationVariable.energy, i)) ^ initialExponent N q d t * wittFrobeniusSubstitution p (fun _ :
              PresentationVariable N q d × Fin d => wittOrder N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.g, i)) ^ (stageIncrement N q d t - δ i)) *
      (wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.g, i)) ^ δ i *
        aeval ![wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
            wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.a, i)),
            wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.fifthSingleton, i))]
                    (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i))) := by
    intro i
    have e : wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.g, i)) ^ stageIncrement N q d t =
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p)
                (X (PresentationVariable.g, i)) ^ (stageIncrement N q d t - δ i) * wittFrobeniusSubstitution p
                (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                    (X (PresentationVariable.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1 :=
      fun i => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
          wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
          (X (PresentationVariable.g, i)) ^ δ i *
    aeval ![wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.a, i)),
        wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.fifthSingleton, i))]
                (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i)) with hα
  set β : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1 :=
      fun i => C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i *
    wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁,
                signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
                    PresentationVariable N q d), i)) j₂] (h i)) with hβ
  set coordFamily : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      PresentationVariable N q d × Fin d => wittOrder N q t + 1 :=
      fun i => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
          wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
          (X (PresentationVariable.energy, i)) ^ initialExponent N q d t *
    wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (PresentationVariable.g, i)) ^ (stageIncrement N q d t - δ i) with hP1
  have hAlphaWeightOne : ∀ i, α i ∈ weightAtMost p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
      (((N : ℝ) + 1) * stageIncrement N q d t) := by
    intro i
    have h1 := aeval_mem_weight_of_total_degree_le (p := p) (ω := 1)
        ![wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.a, i)),
            wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.fifthSingleton, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
          (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i))
      (shear_binary_form_homogeneous _ (hhom i)).totalDegree_le
    refine mem_weight_at_most_of_le2 (mul_mem_weightAtMost (frobenius_X_pow_mem_weight_at_most (wittOrder N q t) _ (δ i)) h1) ?_
    nlinarith [hDeltaCastLe i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have hBetaWeightOne : ∀ i, β i ∈ weightAtMost p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
      (((N : ℝ) + 1) * stageIncrement N q d t) := by
    intro i
    have h1 := aeval_mem_weight_of_total_degree_le (p := p) (ω := 1)
        (fun j => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
            wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            ((![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
                PresentationVariable N q d), i)) j₁,
                signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
                    PresentationVariable N q d), i)) j₂] :
      Fin 2 → MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
            wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
                  PresentationVariable N q d), i)) j₁) ∈ _
          exact frobenius_minor_mem_weight_at_most (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p)) (wittOrder N q t) N _ j₁
        · show wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
            wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
                  PresentationVariable N q d), i)) j₂) ∈ _
          exact frobenius_minor_mem_weight_at_most (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p)) (wittOrder N q t) N _ j₂) (h i)
              (hhom i).totalDegree_le
    rw [← frobenius_lift_aeval_fin_two] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine mem_weight_at_most_of_le2 (mul_mem_weightAtMost (pow_mem_weight_le (constant_mem_weight_at_most le_rfl (M₀ :
        (PrimeCoordinates.PrimeFieldClosure p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ stageIncrement N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (hDeltaCastLe i) hN1 (Nat.cast_nonneg _) hDeltaBoundNonneg
    nlinarith
  have hdiff := prod_sub_prod_mem_mul_weight (relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
      (wittOrder N q t + 1) (complexityBound N q d t u)
      (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1))) α β 0
      (fun _ : Fin d => ((N : ℝ) + 1) * (stageIncrement N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) hDeltaBoundNonneg)
    (fun i _ => relax_mul_weight_bound _ (mem_relation_space_mul_weight_at_most hN σ B matrixIndex M M₀
        shiftCoeff2 j₁ j₂ i (hIndexedBound i).1 (hIndexedBound i).2
        (h i) (hhom i))
      (by nlinarith [hDeltaCastLe i]))
    (fun i _ => hAlphaWeightOne i) (fun i _ => hBetaWeightOne i)
  have hProdWeightOne : ∏ i, coordFamily i ∈ weightAtMost p (fun _ : PresentationVariable N q d × Fin d =>
      wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
      (∑ _i : Fin d, ((initialExponent N q d t : ℝ) + stageIncrement N q d t)) :=
    prod_mem_weight_at_most_sum2 _ _ _ fun i _ => mem_weight_at_most_of_le2 (mul_mem_weightAtMost
        (frobenius_X_pow_mem_weight_at_most (wittOrder N q t) _ _)
      (frobenius_X_pow_mem_weight_at_most (wittOrder N q t) _ _)) (by
        have : ((stageIncrement N q d t - δ i : ℕ) : ℝ) ≤ stageIncrement N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have hSumConstFin : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hSumConstFin] at hProdWeightOne
  rw [hSumConstFin] at hdiff
  have e2 : (∏ i, coordFamily i) * ∏ i, α i = (∏ i, coordFamily i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i * wittFrobeniusSubstitution p (fun _ :
          PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.g, i)) ^ (stageIncrement N q d t - δ i))) *
        ∏ i, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p)
            (X (PresentationVariable.energy, i)) ^ initialExponent N q d t *
          wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p)
                  (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                      ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁,
                      signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                          ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂] (h i)) := by
    have : (∏ i, coordFamily i) * ∏ i, β i = (∏ i, (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i * wittFrobeniusSubstitution p
        (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (PresentationVariable.g, i)) ^ (stageIncrement N q d t - δ i))) *
        ∏ i, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p)
            (X (PresentationVariable.energy, i)) ^ initialExponent N q d t * wittFrobeniusSubstitution p (fun _ :
                PresentationVariable N q d × Fin d => wittOrder N q t + 1)
                (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                    (fun b j' => ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₁,
                        signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                            ((PresentationVariable.y b j' : PresentationVariable N q d), i)) j₂]
                                (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mem_submodule_mul_of_le le_sup_right (weight_at_most_mono4 (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_submodule_mul_weight_left _ hProdWeightOne hdiff)
  · have hQ : ∏ i, (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i * wittFrobeniusSubstitution p
        (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (PresentationVariable.g, i)) ^ (stageIncrement N q d t - δ i)) ∈
        weightAtMost p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
                (∑ _i : Fin d, (stageIncrement N q d t : ℝ)) :=
      prod_mem_weight_at_most_sum2 _ _ _ fun i _ => mem_weight_at_most_of_le2
          (mul_mem_weightAtMost (pow_mem_weight_le (constant_mem_weight_at_most le_rfl (M₀ :
              (PrimeCoordinates.PrimeFieldClosure p))) (δ i))
        (frobenius_X_pow_mem_weight_at_most (wittOrder N q t) _ _)) (by
          have : ((stageIncrement N q d t - δ i : ℕ) : ℝ) ≤ stageIncrement N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [hSumConstFin] at hQ
    exact relax_mul_weight_bound _ (mul_mem_submodule_mul_weight_left _ hQ hProdMem6) (le_max_left _ _)

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
