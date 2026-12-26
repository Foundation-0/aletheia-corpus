/- Reading edition
Establishes an asymptotic filter estimate under environment and parameter bundle
hypotheses from a place-weighted finite-entropy hypothesis on a finite set of integer
arrays.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import P.Zeta.A.AveragedGramBoundForLifts
public import P.Zeta.F.FilterFamilyGramIdentities
public import P.Zeta.T.TruncatedGramBound
public import P.Zeta.G.GridEntropyIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem mass_le_one : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, complementWeight v * ∑ i : Fin m,
          AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              transformVec v (liftResidueArray (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (tetrahedralNumber m : ℝ) * indicatorWeight + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : SampleDomain → weightedSimplex (uncurryFinset E) N, Uniform2 X → ∀ B : SignedDigitExpansion, B.Is X →
      -pairing2 ((simplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X) (SignedDigitExpansion.neg2 w.A.toEquivariantModel B) ≤
        5 * m * H X + 5 * κ * (tetrahedralNumber m : ℝ) * indicatorWeight +
          15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) + PrimePowerApproximation.lowDigitSum sc 5 := by
  obtain ⟨C, c, hConstants⟩ := TruncatedGramBound.exists_truncated_gram_bound
  refine ⟨C, c, ?_⟩
  intro w sc g scaleParam ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS E hreg hE R hR₁ hR₂ X hX B hB
  set negB := SignedDigitExpansion.neg2 w.A.toEquivariantModel B with hnB
  have hNegBFirstMomentZero : negB.mean2 = 0 := FilterFamilyGram.neg_firstMoment_eq_zero (w := w) B
  have hϖ : (0 : ℝ) < ϖ := by
    rw [hS.varpiEq]
    exact mul_pos (by norm_num) (mul_pos g.betaPos (Real.exp_pos _))
  have hVarpiPos : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  have hCert : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  set gradedFamilies : Fin 3 → StructuralData w (weightedSimplex (uncurryFinset E) N) := fun i =>
    StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt (uncurryFinset E) N)) with hzAux
  set gramValue := pairing2 ((TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R gradedFamilies).Y X) negB with hLowerEst2
  have hA : ((3 : ℝ) * ϖ)⁻¹ * ∑ i, pairing2 (LocalModels.normalizeTrunc R (ϖ • (gradedFamilies i).Y X)) negB ≤ gramValue := by
    have h := SaturatedLifts.avg_gram_le_gram_lift three_injective hCert hVarpiPos R gradedFamilies X negB hNegBFirstMomentZero
    have e : ((Nat.succ 2 : ℕ) : ℝ) = 3 := by norm_num
    rw [e] at h
    exact h
  have hGramNegBEqTriple : pairing2 ((simplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X) negB = 3 * gramValue := by
    have e : (simplexFamily (w := w) (uncurryFinset E) N ϖ R).Y X = (3 : ℝ≥0) • (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R gradedFamilies).Y X := rfl
    rw [e, inner_smul_left2, hLowerEst2]
    norm_num
  have hWeightedGram : ∀ i : Fin 3, (ϖ : ℝ) * ((nodeWeight (nodeChoices i) : ℝ) * pairing2 ((filterFamily (w := w) m (nodeChoices i)
      (gridLiftInt (uncurryFinset E) N)).Y X) negB) - ϖ * (m + PrimePowerApproximation.lowDigitSum sc 5 / 3) ≤ pairing2 (LocalModels.normalizeTrunc R (ϖ • (gradedFamilies i).Y X)) negB := by
    intro i
    have h := hConstants w sc g scaleParam ε Θ r κ m N ϖ i₀ kl logTwoSteps hS E hE R hR₁ hR₂ X hX B hB i
    have e : pairing2 ((StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt (uncurryFinset E) N))).Y X) negB =
        (nodeWeight (nodeChoices i) : ℝ) * pairing2 ((filterFamily (w := w) m (nodeChoices i) (gridLiftInt (uncurryFinset E) N)).Y X) negB :=
      inner_smul_left2 _ _ _
    rw [e] at h
    exact h
  have hIndexMatch : ∀ (i : Fin 3) (v : Fin 3), nodeChoices i = nodeOfIndex2 v →
      pairing2 ((filterFamily (w := w) m (nodeChoices i) (gridLiftInt (uncurryFinset E) N)).Y X) negB =
        -∑ j : Fin m, AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
          fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
            transformVec v (liftResidueArray (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) := by
    intro i v hiv
    rw [FilterFamilyGram.gram_filterFamily_eq (nodeChoices i) (gridLiftInt (uncurryFinset E) N) X hX B hB, Finset.sum_range, hiv]
    congr 1
    exact Finset.sum_congr rfl fun j _ => GridEntropyIdentities.entropy_prefixRows_eq E X hX v j
  set S : Fin 3 → ℝ := fun v => ∑ j : Fin m, AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
      fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
        transformVec v (liftResidueArray (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) with hS4
  have hZeroMatchesTwo := hIndexMatch 0 2 rfl
  have hf1 := hIndexMatch 1 1 rfl
  have hf2 := hIndexMatch 2 0 rfl
  have hc0 : ((nodeWeight (nodeChoices 0) : ℝ≥0) : ℝ) = 4 := by simp [nodeWeight, nodeChoices]
  have hc1 : ((nodeWeight (nodeChoices 1) : ℝ≥0) : ℝ) = 3 := by simp [nodeWeight, nodeChoices]
  have hLastCoeffEqThree : ((nodeWeight (nodeChoices 2) : ℝ≥0) : ℝ) = 3 := by simp [nodeWeight, nodeChoices]
  have hPointEqZero := hWeightedGram 0
  have hPointEqOne := hWeightedGram 1
  have hLastWeightedGram := hWeightedGram 2
  rw [hc0, hZeroMatchesTwo] at hPointEqZero
  rw [hc1, hf1] at hPointEqOne
  rw [hLastCoeffEqThree, hf2] at hLastWeightedGram
  rw [Fin.sum_univ_three] at hA
  have hUnitAZero : complementWeight 0 = 3 / 5 := by simp [complementWeight, A]; norm_num
  have hUnitAOne : complementWeight 1 = 3 / 5 := by simp [complementWeight, A]; norm_num
  have hSecondCoeff : complementWeight 2 = 4 / 5 := by simp [complementWeight, A]; norm_num
  rw [Fin.sum_univ_three, hUnitAZero, hUnitAOne, hSecondCoeff, ← GridEntropyIdentities.entropy_grid_eq E X hX] at hreg
  set Q : ℝ := 4 * S 2 + 3 * S 1 + 3 * S 0 with hQ
  have hsum : (ϖ : ℝ) * (-Q - (3 * m + PrimePowerApproximation.lowDigitSum sc 5)) ≤
      pairing2 (LocalModels.normalizeTrunc R (ϖ • (gradedFamilies 0).Y X)) negB + pairing2 (LocalModels.normalizeTrunc R (ϖ • (gradedFamilies 1).Y X)) negB +
        pairing2 (LocalModels.normalizeTrunc R (ϖ • (gradedFamilies 2).Y X)) negB := by
    have e : (ϖ : ℝ) * (-Q - (3 * m + PrimePowerApproximation.lowDigitSum sc 5)) =
        ((ϖ : ℝ) * (4 * -S 2) - ϖ * (m + PrimePowerApproximation.lowDigitSum sc 5 / 3)) + ((ϖ : ℝ) * (3 * -S 1) - ϖ * (m + PrimePowerApproximation.lowDigitSum sc 5 / 3)) +
          ((ϖ : ℝ) * (3 * -S 0) - ϖ * (m + PrimePowerApproximation.lowDigitSum sc 5 / 3)) := by
      rw [hQ]; ring
    rw [e]
    linarith
  have hC : (-Q - (3 * m + PrimePowerApproximation.lowDigitSum sc 5)) / 3 ≤ gramValue := by
    have e : (-Q - (3 * m + PrimePowerApproximation.lowDigitSum sc 5)) / 3 = ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + PrimePowerApproximation.lowDigitSum sc 5))) := by
      field_simp
    rw [e]
    calc ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + PrimePowerApproximation.lowDigitSum sc 5)))
        ≤ ((3 : ℝ) * ϖ)⁻¹ * (pairing2 (LocalModels.normalizeTrunc R (ϖ • (gradedFamilies 0).Y X)) negB + pairing2 (LocalModels.normalizeTrunc R (ϖ • (gradedFamilies 1).Y X)) negB +
          pairing2 (LocalModels.normalizeTrunc R (ϖ • (gradedFamilies 2).Y X)) negB) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ gramValue := hA
  have hL : 0 ≤ Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) := by
    have h := Real.log_natCast_nonneg (4 * ((m + 1) * κ))
    push_cast at h ⊢
    exact h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (3 : ℝ) * m ≤ 10 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) := by nlinarith
  rw [hGramNegBEqTriple]
  linarith

end ZetaTheory.Filter
