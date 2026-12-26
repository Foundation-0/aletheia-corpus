/- Reading edition
Assuming band approximants exist, bounds the Gram pairing of a projected modular family
against zero-mean elements fixed by a coarse grid variable, under injective lifting and
size constraints on moduli.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
import P.Zeta.F.FilterParameterMonotonicity
import P.Zeta.R.RescaledScaleFilter
import P.Zeta.C.CoordinateRefinementBound
import P.Zeta.F.FixedVectorGramFromDeterminedPairs
import P.Zeta.B.BasicTensorRemoval
import P.Zeta.C.CoordinateVectorRefinement
import P.Zeta.E.EntropyBoundsForLiftedSimplices
import P.Zeta.O.OverflowProbabilityAndTransferConstants
import P.Zeta.C.ConstantsForLiftedModuliTransfer
import P.Zeta.D.DiscriminantLevelEstimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ProjectedRefinementGram

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem trace_zero_on_real_span (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : SampleDomain → weightedSimplex 𝓔 N) (D : SampleDomain → (CoordIndex2 κ m → ZMod N₁)), Uniform2 (fun o => (X₀ o, D o)) →
    ∀ u : w.A.M.F, u.mean2 = 0 → Invariant2 X₀ u →
      pairing2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => residualShiftAct (X₀ o) (D o)) u ≤
        PrimePowerApproximation.lowDigitSum sc 4 * norm2 u := by
  obtain ⟨squareConstant, cs, hS2⟩ := RescaledScaleFilter.exists_rescaled_filter hH
  obtain ⟨squareSite, cf, hNormSq⟩ := CoordinateRefinementBound.exists_refined_coordinate_bound hH
  obtain ⟨fiberConstant, cm, hM⟩ := OverflowEstimates.exists_constants_window_transfer hH
  obtain ⟨kernelTestConstant, kernelExponent, hX⟩ := LiftTransfer2.exists_constants_lift_transfer hH
  obtain ⟨ce, hE⟩ := SimplexEntropy.partitionEntropy
  refine ⟨squareConstant + squareSite + fiberConstant + kernelTestConstant, cs + cf + cm + kernelExponent + ce + 11, ?_⟩
  intro w sc g hScaleBound ε Θ r κ m N hNBound ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hMemRange hLogBound Q hQNonneg hQLower hQBound J N₁ hNOne hN₁ hN₁' X₀ D
    hXD u hu0 hu
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  obtain ⟨B', hJoint⟩ := BasicTensorRemoval.remove_basic_tensor (Q := Q) X₀ D hXD
  obtain ⟨hUX, hCoordinateAux, hJointAux, hJointProperty, hCoordinateRelation, hi₁, hi₂, hf₁, hf₂⟩ := CoordinateRefinement.coordinateVectors X₀ D B' hJoint
  have hQ' : ∀ c' : ℕ, c' ≤ cs + cf + cm + kernelExponent + ce + 11 → ∀ i, radius9 * sc.T ^ c' ≤ Q i :=
    fun c' hc' i => mul_T_pow_le_of_le sc (Nat.cast_nonneg _) hc' (hQLower i)
  have hSquareSitePowLeNOne : ((squareSite : ℝ) / ε) ^ r * sc.T ^ cf ≤ N₁ := by
    have h1 := div_eps_pow_mul_T_pow_mono (C := squareConstant + squareSite + fiberConstant + kernelTestConstant) (C' := squareSite) (c := cs + cf + cm + kernelExponent + ce + 11)
      (c' := cf + 11) (r := r) sc hS.ε_pos (by omega) (by omega)
    have h2 := hS.alphaSizeBound
    set A : ℝ := ((squareSite : ℝ) / ε) ^ r * sc.T ^ cf with hA
    have hANonneg : 0 ≤ A := by
      have := hS.ε_pos
      positivity
    have e : ((squareSite : ℝ) / ε) ^ r * sc.T ^ (cf + 11) = A * sc.T ^ 10 * sc.T := by
      rw [hA]; ring
    rw [e] at h1
    have h3 : A * sc.T ^ 10 * sc.T ≤ 2 * N₁ * sc.T ^ 10 := by linarith
    have hp : 0 < sc.T ^ 10 := by positivity
    have h4 : (A * sc.T) * sc.T ^ 10 ≤ (2 * N₁) * sc.T ^ 10 := by linarith
    have h5 : A * sc.T ≤ 2 * N₁ := le_of_mul_le_mul_right h4 hp
    have hNOneNonneg : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    nlinarith
  have hst := hS2 w sc g (hScaleBound.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 hinj radius9
    hMemRange hLogBound Q (hQ' cs (by omega)) hQBound J B' (fun o => residualShiftAct (X₀ o) (D o)) hUX
  have hMApplied := hM w sc g (hScaleBound.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 hinj radius9
    hMemRange hLogBound Q (hQ' cm (by omega)) hQBound J N₁ hN₁ hN₁' X₀ D B' hJoint
  have hNormSqApplied := (hNormSq w sc g (hScaleBound.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 hinj
    radius9 hMemRange hLogBound Q (hQ' cf (by omega)) hQBound J N₁ hN₁ hSquareSitePowLeNOne X₀ D B' hJoint).1
  obtain ⟨hx0, hxFamily, hxF, hxAux, hxProperty⟩ := hX w sc g (hScaleBound.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps
    (hS.mono (by omega) (by omega)) 𝓔 hinj radius9 hMemRange hLogBound Q (hQ' kernelExponent (by omega)) hQBound J N₁ hN₁ hN₁' X₀ D B' hJoint
  obtain ⟨hErrorAux, hErrorBound⟩ := hE (squareConstant + squareSite + fiberConstant + kernelTestConstant) sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono le_rfl (by omega)) 𝓔 hinj radius9
    hMemRange hLogBound Q hQBound
  have hd : dist (((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => residualShiftAct (X₀ o) (D o)) ⊞₂ partitionValue w.A.toEquivariantModel B') (((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y
            (fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o))) ⊞₂ partitionValue w.A.toEquivariantModel B') ≤ 2 * PrimePowerApproximation.lowDigitSum sc 2 := by
    have ht := dist_triangle (((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => residualShiftAct (X₀ o) (D o)) ⊞₂ partitionValue w.A.toEquivariantModel B')
      ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B' o) (residualShiftAct (X₀ o) (D o))) ⊞₂ partitionValue w.A.toEquivariantModel B')
      (((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y
            (fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o))) ⊞₂ partitionValue w.A.toEquivariantModel B')
    have h1 : dist (((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => residualShiftAct (X₀ o) (D o)) ⊞₂ partitionValue w.A.toEquivariantModel B')
      ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B' o) (residualShiftAct (X₀ o) (D o))) ⊞₂ partitionValue w.A.toEquivariantModel B') ≤ PrimePowerApproximation.lowDigitSum sc 2 := hst
    linarith
  have hΛ : (1 : ℝ) ≤ sc.T ^ (1 / 18 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have key := SelectedCoordinatePairs.FixedVectorGramBound.gram_fixed_le_of_determined_pair w.A hCoordinateAux hJointAux hJointProperty hCoordinateRelation hi₁ hi₂ hf₁ hf₂ (hErrorAux X₀ hCoordinateAux) (hErrorBound B' hJointProperty)
    (hErrorBound _ hCoordinateRelation) hx0 hxFamily hxF hxAux hxProperty (by linarith [errNonneg sc 2]) (errNonneg sc 1) hΛ hd hNormSqApplied u hu0 hu
  exact key.trans (mul_le_mul_of_nonneg_right (DiscriminantEstimates3.approximationBound2 sc hScaleBound.prime_power_scale_of_bounds) (normOf_nonneg u))

end ZetaTheory.Filter.ProjectedRefinementGram
