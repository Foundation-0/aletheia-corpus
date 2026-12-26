/- Reading edition
Gives a lower bound for a Gram pairing on nondegenerate configurations by 5κ·C(m+2,3)
times an entropy constant minus ε, less a small low-digit correction.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FilterWindowModuliComparison
public import P.Zeta.C.ConeLiftAssembly
public import P.Zeta.C.ConeLiftNumericEstimates
public import P.Zeta.F.FilterNumericalInequalities
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.F.FilterKernelAndPlaceTransforms

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem gram_lower_bound_entropy (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 → 0 ≤ radius9 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    (∀ (α : CoordIndex2 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.VanishingWeights sc Q₀ (windowIndicatorSum g i₀ kl logTwoSteps α))) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : SampleDomain → weightedSimplex 𝓔 N, Uniform2 X →
      5 * κ * (tetrahedralNumber m : ℝ) * (indicatorWeight - ε) - PrimePowerApproximation.lowDigitSum sc 6 ≤
        pairing2 ((truncatedSimplexFamily (w := w) 𝓔 N ϖ R).Y X) ((pushForward 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X) := by
  obtain ⟨Co, co, ho⟩ := cone_digitShift_le hH
  obtain ⟨weightWitness, hWeightCond, hw⟩ := cone_lift_le_of_capacity hH
  obtain ⟨depth, powerExponent, hDepthExpLower⟩ := window_moduli_comparison hH
  obtain ⟨cs, hs⟩ := scaled_error_five_mul_poly_le_one (depth + Co) Co
  obtain ⟨RoutingDataIndex, ci, hi⟩ := exists_window_lift hH (co + hWeightCond + powerExponent)
  refine ⟨Co + weightWitness + depth + RoutingDataIndex, co + hWeightCond + powerExponent + ci + cs, ?_⟩
  generalize hTensorRewrite : Co + weightWitness + depth + RoutingDataIndex = C
  generalize hcEq : co + hWeightCond + powerExponent + ci + cs = c
  intro w sc g hE ε Θ r κ m N hNBound ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hMemRange hLogBound hBoundSign Q hQNonneg hQLower hQBound J hFEstimate R hR1 hSqBound
    X hX
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hOneLeBetaMulT := hE.one_le_beta_mul_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hE.width_params_exist.2.2.2.1
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hOneLeBeta
  obtain ⟨R', sc', Q', hQPrimePos, hOneLeScale, hRBound, hEPrime, hω, hT, hG, hn, hQPrimePower, hQPrimeEq, hQPrimeAux, hQPrimeCond, ⟨J'⟩, ⟨K⟩, B, hB⟩ :=
    hi w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) hFEstimate radius9 hLogBound
  have hfo : isModuliDominated ((g.β * sc.T) ^ co) Q' := hQPrimePower.mono (pow_le_pow_right₀ hOneLeBetaMulT (by omega))
  have hfw : isModuliDominated ((g.β * sc.T) ^ hWeightCond) Q' := hQPrimePower.mono (pow_le_pow_right₀ hOneLeBetaMulT (by omega))
  have hQPrimePowerMono : isModuliDominated ((g.β * sc.T) ^ powerExponent) Q' := hQPrimePower.mono (pow_le_pow_right₀ hOneLeBetaMulT (by omega))
  obtain ⟨hle, hAuxLe, hAuxCond⟩ := ho w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps
    (hS.mono (by omega) (by omega)) 𝓔 hinj radius9 hMemRange hLogBound R
    (le_trans (nnreal_mul_pow_mono ϖ hOneLeTheta (by omega)) hR1) hSqBound R' hOneLeScale hRBound sc' (hEPrime.mono (by omega)) hω hT hG hn Q'
    hfo hQPrimeCond (fun i => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulT (by omega)) hBoundSign) (hQPrimeEq i)) K
  have hwit := hw w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) R'
    hOneLeScale hRBound sc' (hEPrime.mono (by omega)) hω hT hG hn Q' hfw hQPrimeCond K J' B hB
  have hDepthEstimate := hDepthExpLower w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 hinj
    radius9 hMemRange hLogBound Q (fun i => le_trans (mul_T_pow_mono sc hBoundSign (by omega)) (hQLower i)) hQBound J Q'
    (fun i => le_trans (mul_T_pow_mono sc hBoundSign (by omega)) (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hTLeBetaT _) hBoundSign) (hQPrimeEq i))) hQPrimeCond hQPrimePowerMono J' _ _ _ hle X B hX hB
  have hEpsilonKappaEstimate := twenty_five_le_kappa_choose_eps ε κ m hS.ε_pos hS.epsBound hS.hKeyEq hS.one_le_m3
  have hThetaEstimate := hs sc Θ hS.theta_ge_hundred (le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hS.baseLe2)
  have he0 := errNonneg sc 5
  have hScaleEstimate := errNonneg sc 6
  have e1 := mul_le_mul_of_nonneg_left hAuxLe he0
  have e2 := mul_le_mul_of_nonneg_left hAuxCond he0
  ring_nf at hDepthEstimate hwit hEpsilonKappaEstimate hThetaEstimate e1 e2 ⊢
  linarith

end ZetaTheory.Filter
