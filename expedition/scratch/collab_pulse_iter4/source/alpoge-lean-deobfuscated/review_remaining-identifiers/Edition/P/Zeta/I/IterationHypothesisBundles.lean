/- Reading edition
Defines the hypothesis bundles for one iteration stage, with parameter choices such as
truncation threshold Θ^(−10), tower bound ⌈Θ^(4c)·Θ^20⌉, scaled height 2hΘ^10, capped
spacing and a square-root logarithmic ratio.
-/

module
public import P.Zeta.T.TruncationAndScalingSteps
public import P.Zeta.I.IteratedTruncationScaling
public import P.Zeta.S.ScalingSharedIntervalExpansions
public import P.Zeta.P.ProfileConstructionInputStatements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound.IterationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.ProfileFamilyConstruction

structure IterationHypotheses (c₂ : ℝ) (c : ℕ) (Θ : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ) : Prop where
  hThetaLarge4 : 10 ^ 9 ≤ Θ
  mLeN : m ≤ sc.n
  joinShiftedUnit : UnitIntervalModel η f
  stage_identity : ∀ ℓ k, f ℓ k ≤ m
  power_bound : ∀ s ≤ m, e s ≤ e' s
  one_le_initial : e' 0 = e 0
  scaleCondition : Θ ^ c₂ ≤ 2 ^ G
  stepGap : ∀ s < m, e s + G + 1 ≤ e (s + 1)
  floor : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2
  hErrorScaleBound : ∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ
  hRhoLeTheta2 : ρ ≤ Θ
  hENonneg4 : 0 ≤ E
  E_le_of_singletons : E ≤ Θ
  hEpsilonBound2 : ε ≤ Θ ^ (-c₂)
  hONonneg2 : 0 ≤ o
  hOLeInvSqrt : o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2
  hLogPowLe3 : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)
  hLogPowLower : ∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)
  lamLower : 2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo
  lo_le : lo ≤ 3 * Θ
  u_bound : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  hDeltaNonneg4 : 0 ≤ δ
  hULower7 : 2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U
  hZcNonneg : 0 ≤ zc
  hScaleCondition5 : zc ≤ lo
  hWindow2 : HasUniformWeightApproximations w sc h η m 0 (topScaleIndex η) lo (U + 30 * Real.log sc.T) zc
  env : ScaleBounds7 c Θ sc h η (Fintype.card Λ * (m + 1))
  hMLePow : (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)

def smallWeight (Θ : ℝ) : ℝ≥0 := (Θ ^ (-(10 : ℝ))).toNNReal
def thetaPowerCeil (supportedSet : ℕ) (Θ : ℝ) : ℕ := ⌈(Θ ^ 4) ^ supportedSet * Θ ^ 20⌉₊
def scaledHeight3 (h Θ : ℝ) : ℝ := 2 * h * Θ ^ 10
def jointJetMatrix (supportedSet : ℕ) (h Θ : ℝ) : ℝ≥0 := (scaledHeight3 h Θ / thetaPowerCeil supportedSet Θ).toNNReal
def succIndexVector (k : ℕ) : Fin k → ℤ := fun v => (v : ℤ) + 1
def hAdjacentPair (sc : InfiniteDepthScaling) (G k : ℕ) : ℝ := min (2 ^ G / (2 * k)) sc.T
def sqrtLogRatio (J : ℝ) : ℝ := Real.sqrt (10 * Real.log J / J)

structure IterationDerivedData (supportedSet degree10 cS : ℕ) (c₁ Θ : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U zc : ℝ) (L : List ℕ) : Prop where
  initialData : TruncationStepHypotheses supportedSet (Θ ^ 4) w sc h η m f (smallWeight Θ) (succIndexVector (thetaPowerCeil supportedSet Θ)) (thetaPowerCeil supportedSet Θ) (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))
    (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (scaledHeight3 h Θ) (jointJetMatrix supportedSet h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)
  hRestriction5 : ScalingStepHypotheses degree10 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)
  hG : 2 * (thetaPowerCeil supportedSet Θ : ℝ) * hAdjacentPair sc G (thetaPowerCeil supportedSet Θ) ≤ 2 ^ G
  hNonneg40 : 0 ≤ h
  etaPos : 0 < η
  one_le_initial : 1 ≤ e 0
  width_params_exist : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ (e' α : ℝ) + 2 ≤ Θ + 2
  coe_sub_two_mul_of_le : 1 / 2 + 2 * L.sum * (smallWeight Θ : ℝ) ≤ 1
  hCoeSub : ((1 - 2 * L.sum * smallWeight Θ : ℝ≥0) : ℝ) = 1 - 2 * L.sum * (smallWeight Θ : ℝ)
  hDBound11 : stageDegreeBound2 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((e' s : ℝ) - e s) +
      shiftedWeightSum η m f m) + L.sum * truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ)
      (Θ ^ (-c₁) / 4) (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  hRBound9 : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4
  hOBound3 : o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (jointJetMatrix supportedSet h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4
  hErrorBound8 : ε + L.sum * ((Θ ^ 4) ^ supportedSet * (Real.sqrt (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4
  hUBound2 : (Θ + 2) * Real.log 2 + (Real.log (thetaPowerCeil supportedSet Θ) + (70 + supportedSet) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (degree10 + 30) * Real.log sc.T) + (L.sum * (Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U
  D_nonneg : 0 ≤ stageDegreeBound2 h η m f e E
  errNonneg2 : 0 ≤ truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ) (Θ ^ (-c₁) / 4)
      (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (jointJetMatrix supportedSet h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ supportedSet * (Real.sqrt (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (thetaPowerCeil supportedSet Θ) + (70 + supportedSet) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (degree10 + 30) * Real.log sc.T
  hWeightsWithinBounds : ∀ α, (shiftedWeightSystem m f α).withinBounds m 0 (topScaleIndex η)
  hScaledWeightsWithinBounds : ∀ α, (scaleWeights2 (1 - 2 * L.sum * smallWeight Θ : ℝ≥0) (shiftedWeightSystem m f) α).withinBounds m 0 (topScaleIndex η)
  hLogPowLower2 : ∀ s ≤ m, zc ≤ Real.log (2 ^ e' s)
  logBound5 : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ (Θ + 2) * Real.log 2 + 1
  hU2 : ∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  hLoMargin : lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  costBound : stageDegreeBound2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((e' s : ℝ) - e s) +
      L.sum * truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ) (Θ ^ (-c₁) / 4)
        (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  hRescale3 : ∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * smallWeight Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (stageDegreeBound2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((e' s : ℝ) - e s) +
      L.sum * truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ) (Θ ^ (-c₁) / 4)
        (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      stageDegreeBound2 h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (jointJetMatrix supportedSet h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ supportedSet * (Real.sqrt (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (thetaPowerCeil supportedSet Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (jointJetMatrix supportedSet h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)

end ZetaTheory.MatrixExpBound.IterationAssembly
