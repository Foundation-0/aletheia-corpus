/- Reading edition
Uses band approximant existence to relate graded-family estimates across two level-indexed
moduli families when the target moduli satisfy the dominance condition and carry window
indicator weights.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.W.WindowIndicatorFamilyProperties
public import P.Zeta.C.CubedScalingTransferConstants
public import P.Zeta.M.ModulusChangeComparisonConstants

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem window_moduli_comparison (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, radius9 * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      isModuliDominated ((g.β * sc.T) ^ c) Q' →
    ∀ J' : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q' α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (ξ : StructuralData w (ResidueBox (κ := κ) Q')) (y : StructuralData w (weightedSimplex 𝓔 N)) (δ : ℝ), Le (shiftModVector 1) ξ y δ →
    ∀ (X : SampleDomain → weightedSimplex 𝓔 N) (B : SampleDomain → ResidueBox (κ := κ) Q'), Uniform2 X → Uniform2 B →
      pairing2 (ξ.Y B) ((StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y B) - δ * Θ ^ C -
               PrimePowerApproximation.lowDigitSum sc 5 * (1 + TransferCertificate.familyNorm ξ + TransferCertificate.familyNorm y) ≤
        pairing2 (y.Y X) ((pushForward 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X) := by
  classical
  obtain ⟨C₁, c₁, hBs⟩ := WindowIndicatorFamilies.exists_constants_cubed_transfer hH
  obtain ⟨C₂, c₂, hC2⟩ := WindowIndicatorFamilies.exists_constants_modulus_change hH
  refine ⟨max (max C₁ C₂) 4, max c₁ c₂, ?_⟩
  intro w sc g hScaleBound ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound Q _ hQ hLogQ J Q' _ hQ' hLogQLe hLogQPrime J'
    ξ y δ hApprox31 X B hXNondeg7 hBAux3
  have hC₁ : C₁ ≤ max (max C₁ C₂) 4 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) 4 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hFourLe : 4 ≤ max (max C₁ C₂) 4 := le_max_right _ _
  have hBoundsSpecialized := hBs _ _ hC₁ (le_max_left c₁ c₂) w sc g hScaleBound ε Θ r κ m N ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound
    Q' hQ' hLogQLe J'
  have hMod := hC2 _ _ hC₂ (le_max_right c₁ c₂) w sc g hScaleBound ε Θ r κ m N ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound
    Q hQ hLogQ J Q' hQ' hLogQLe J'
  have hScaleAux := hScaleBound.prime_power_scale_of_bounds.1
  set G' : StructuralData w (ResidueBox (κ := κ) Q') := StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData with hG'
  set W' := pushForward (N := N) 𝓔 fun α => (J' α).toRationalApproximantFamily.toStructuralData with hW'
  set W := pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData with hW
  obtain ⟨B₀, hNondegBZero, hBetaBound4⟩ := PrimeCoordinates.exists_nondegenerate_indep (ResidueBox (κ := κ) Q') hXNondeg7.1
  have hNondegBZeroPair : Uniform2 (pair2 B₀ X) := nondegenerate_pair_iff.2 ⟨hNondegBZero, hXNondeg7, hBetaBound4⟩
  set boxMap : SampleDomain → ResidueBox (κ := κ) Q' := fun o => shiftModVector 1 (B₀ o) (X o) with hBt
  have hNondegBoxPair : Uniform2 (pair2 boxMap X) := by
    let e : ResidueBox (κ := κ) Q' × weightedSimplex 𝓔 N ≃ ResidueBox (κ := κ) Q' × weightedSimplex 𝓔 N :=
      { toFun := fun p => (shiftModVector 1 p.1 p.2, p.2)
        invFun := fun p => (shiftModVector (-1) p.1 p.2, p.2)
        left_inv := fun p => by ext α <;> simp [shiftModVector]
        right_inv := fun p => by ext α <;> simp [shiftModVector] }
    exact Uniform2.comp hNondegBZeroPair (PrimeCoordinates.uniform_fibers_equiv e)
  have hNondeg : Uniform2 boxMap := (nondegenerate_pair_iff.1 hNondegBoxPair).1
  have hIndepBox : Indep boxMap X := (nondegenerate_pair_iff.1 hNondegBoxPair).2.2
  have hDistLe : dist (ξ.Y B₀ ⊞₂ y.Y X) (ξ.Y boxMap ⊞₂ y.Y X) ≤ δ := hApprox31.2 B₀ X hNondegBZeroPair
  have hδ : 0 ≤ δ := le_trans dist_nonneg hDistLe
  set F : w.A.M.F := partitionValue w.A.toEquivariantModel B₀ with hF
  have hDistGLe : dist (G'.Y boxMap ⊞₂ F) (W'.Y X ⊞₂ F) ≤ PrimePowerApproximation.lowDigitSum sc 4 := hBoundsSpecialized B₀ X hNondegBZeroPair
  have hDistWLe : dist (W.Y X) (W'.Y X) ≤ PrimePowerApproximation.lowDigitSum sc 4 := hMod X hXNondeg7
  have hFixedPolar : InFixedPolar F := polar_partitionElement hNondegBZero.1
  have hFixed : Invariant2 B₀ F := partitionElement_fixedByStabilizer hNondegBZero.1
  have hPolar5 : InFixedPolar (ξ.Y B₀) := polar_of_firstMoment_eq_zero (A := w.A) (ξ.mean B₀ hNondegBZero)
  have hPolarSumF : InFixedPolar (ξ.Y B₀ ⊞₂ F) := by
    refine polar_of_firstMoment_eq_zero (A := w.A) ?_
    rw [Filtration2.degree_box, ξ.mean B₀ hNondegBZero, hFixedPolar.mean2, add_zero]
  have hIndep := (indep_product_formulas hBetaBound4 hPolar5 hFixedPolar hPolarSumF (ξ.fix B₀ hNondegBZero) hFixed (y.fix X hXNondeg7) (W'.fix X hXNondeg7)).2.1
  have hIndepAlt := (indep_product_formulas hBetaBound4 hPolar5 hFixedPolar hPolarSumF (ξ.fix B₀ hNondegBZero) hFixed (y.fix X hXNondeg7) (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero X)).2.1
  rw [box_zero, inner_zero_right2, add_zero] at hIndepAlt
  have hPolarBox2 : InFixedPolar (ξ.Y boxMap) := polar_of_firstMoment_eq_zero (A := w.A) (ξ.mean boxMap hNondeg)
  have hPolarG : InFixedPolar (G'.Y boxMap) := polar_of_firstMoment_eq_zero (A := w.A) (G'.mean boxMap hNondeg)
  have hPolarBoxSum : InFixedPolar (ξ.Y boxMap ⊞₂ G'.Y boxMap) := by
    refine polar_of_firstMoment_eq_zero (A := w.A) ?_
    rw [Filtration2.degree_box, ξ.mean boxMap hNondeg, G'.mean boxMap hNondeg, add_zero]
  have hIndepBox2 := (indep_product_formulas hIndepBox hPolarBox2 hPolarG hPolarBoxSum (ξ.fix boxMap hNondeg) (G'.fix boxMap hNondeg) (y.fix X hXNondeg7)
    (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero X)).2.1
  rw [box_zero, inner_zero_right2, add_zero] at hIndepBox2
  set Y := ξ.Y B₀ ⊞₂ y.Y X with hY
  have P1' : pairing2 Y (W'.Y X ⊞₂ F) = pairing2 (ξ.Y B₀) F + pairing2 (y.Y X) (W'.Y X) := by
    rw [box_comm (W'.Y X) F]
    exact hIndep
  have hInnerSub := abs_inner_sub_le_norm_mul_dist Y (G'.Y boxMap ⊞₂ F) (W'.Y X ⊞₂ F)
  rw [P1'] at hInnerSub
  have hInnerAux := inner_box_left_of_compatible Y (G'.Y boxMap) F
  have hInnerSubXi := abs_inner_sub_le_norm_mul_dist (G'.Y boxMap) Y (ξ.Y boxMap ⊞₂ y.Y X)
  rw [inner_comm (G'.Y boxMap) Y, inner_comm (G'.Y boxMap) (ξ.Y boxMap ⊞₂ y.Y X), hIndepBox2] at hInnerSubXi
  have hInnerSubW := abs_inner_sub_le_norm_mul_dist (y.Y X) (W.Y X) (W'.Y X)
  have hGramEq : pairing2 (ξ.Y boxMap) (G'.Y boxMap) = pairing2 (ξ.Y B) (G'.Y B) := WindowIndicatorFamilies.gram_eq_of_nondegenerate ξ G' boxMap B hNondeg hBAux3
  have hUnselectedEq : TransferCertificate.familyNorm ξ = norm2 (ξ.Y B₀) := TransferCertificate.unselectedFactor_eq_normFromZero ξ B₀ hNondegBZero
  have hny : TransferCertificate.familyNorm y = norm2 (y.Y X) := TransferCertificate.unselectedFactor_eq_normFromZero y X hXNondeg7
  have hNormYLe : norm2 Y ≤ TransferCertificate.familyNorm ξ + TransferCertificate.familyNorm y := by
    rw [hUnselectedEq, hny]
    exact PrimePowerApproximation.IndependentSums.norm_box_le_add (ξ.Y B₀) (y.Y X)
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hNormGLe : norm2 (G'.Y boxMap) ≤ Θ ^ (max (max C₁ C₂) 4) :=
    (WindowIndicatorFamilies.window_family_transfer_bound hScaleBound.prime_power_scale_of_bounds hS J' boxMap hNondeg).trans (pow_le_pow_right₀ hOneLeTheta hFourLe)
  have hs0 : 0 ≤ TransferCertificate.familyNorm ξ + TransferCertificate.familyNorm y := by
    rw [hUnselectedEq, hny]
    exact add_nonneg (normOf_nonneg _) (normOf_nonneg _)
  have hTNonneg : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hScaleAux
  have hDigitNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := Real.rpow_nonneg hTNonneg _
  have hLowDigitSumFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg hTNonneg _
  have hAux := WindowIndicatorFamilies.two_mul_lowDigitSum_le_succ sc hScaleAux
  have hProdLe2 : norm2 Y * dist (G'.Y boxMap ⊞₂ F) (W'.Y X ⊞₂ F) ≤ (TransferCertificate.familyNorm ξ + TransferCertificate.familyNorm y) * PrimePowerApproximation.lowDigitSum sc 4 :=
    mul_le_mul hNormYLe hDistGLe dist_nonneg hs0
  have hProdLe : norm2 (G'.Y boxMap) * dist Y (ξ.Y boxMap ⊞₂ y.Y X) ≤ Θ ^ (max (max C₁ C₂) 4) * δ :=
    mul_le_mul hNormGLe hDistLe dist_nonneg (by positivity)
  have hNormYMulDistLe : norm2 (y.Y X) * dist (W.Y X) (W'.Y X) ≤ TransferCertificate.familyNorm y * PrimePowerApproximation.lowDigitSum sc 4 := by
    rw [hny]
    exact mul_le_mul_of_nonneg_left hDistWLe (normOf_nonneg _)
  have hSumMulDoubleDigitLe : (TransferCertificate.familyNorm ξ + TransferCertificate.familyNorm y) * (2 * PrimePowerApproximation.lowDigitSum sc 4) ≤ (TransferCertificate.familyNorm ξ + TransferCertificate.familyNorm y) * PrimePowerApproximation.lowDigitSum sc 5 :=
    mul_le_mul_of_nonneg_left hAux hs0
  have hYMulDigitNonneg : 0 ≤ TransferCertificate.familyNorm y * PrimePowerApproximation.lowDigitSum sc 4 := mul_nonneg (by rw [hny]; exact normOf_nonneg _) hDigitNonneg
  have hXiMulDigitNonneg : 0 ≤ TransferCertificate.familyNorm ξ * PrimePowerApproximation.lowDigitSum sc 4 := mul_nonneg (by rw [hUnselectedEq]; exact normOf_nonneg _) hDigitNonneg
  have a1 := abs_le.1 hInnerSub
  have a3 := abs_le.1 hInnerSubXi
  have hAbsBounds := abs_le.1 hInnerSubW
  rw [← hGramEq]
  nlinarith [a1.1, a1.2, a3.1, a3.2, hAbsBounds.1, hAbsBounds.2]

end ZetaTheory.Filter
