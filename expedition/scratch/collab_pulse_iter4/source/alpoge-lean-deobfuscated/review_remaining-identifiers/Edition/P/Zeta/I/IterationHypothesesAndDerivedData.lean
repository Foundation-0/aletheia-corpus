/- Reading edition
Packages the iteration hypotheses, defines thresholds, heights and spacings, and shows
that suitable constants turn the hypotheses into derived parameter data for each step.
-/

module
public import P.Zeta.T.TruncationAndScalingSteps
public import P.Zeta.I.IteratedTruncationScaling
public import P.Zeta.S.ScalingSharedIntervalExpansions
public import P.Zeta.P.ProfileConstructionInputStatements
public import P.Zeta.I.IterationHypothesisVerification
public import P.Zeta.I.IterationBudgetBounds
public import P.Zeta.N.NormalizingFactorArithmetic
public import P.Zeta.S.StageExpansionBasics

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound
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

theorem exists_constants_derived_data (supportedSet degree10 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supportedSet + 20 : ℝ) ≤ c₁) : ∃ (c₂ : ℝ) (c : ℕ), ∀ {Θ : ℝ} {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ},
    1 ≤ m → IterationHypotheses c₂ c Θ w sc h η m f e e' G E ρ o ε lo U δ zc → (∀ S ∈ L, 1 ≤ S ∧ S ≤ m) →
    L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) →
    IterationDerivedData supportedSet degree10 cS c₁ Θ w sc h η m f e e' G E ρ o ε lo U zc L := by
  refine ⟨(IterationAssembly.scaledParameterBound supportedSet degree10 cS c₁ : ℝ), IterationAssembly.scaledParameterBound supportedSet degree10 cS c₁, ?_⟩
  intro Θ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc L hm H hL hN
  have H' : IterationAssembly.IterationHypotheses (IterationAssembly.scaledParameterBound supportedSet degree10 cS c₁ : ℝ) (IterationAssembly.scaledParameterBound supportedSet degree10 cS c₁) Θ w sc h η m f e e' G
      E ρ o ε lo U δ zc :=
    ⟨IterationHypotheses.hThetaLarge4 H, IterationHypotheses.mLeN H, IterationHypotheses.joinShiftedUnit H, IterationHypotheses.stage_identity H, IterationHypotheses.power_bound H,
      IterationHypotheses.one_le_initial H, IterationHypotheses.scaleCondition H, IterationHypotheses.stepGap H, IterationHypotheses.floor H, IterationHypotheses.hErrorScaleBound H,
      IterationHypotheses.hRhoLeTheta2 H, IterationHypotheses.hENonneg4 H, IterationHypotheses.E_le_of_singletons H, IterationHypotheses.hEpsilonBound2 H, IterationHypotheses.hONonneg2 H,
      IterationHypotheses.hOLeInvSqrt H, IterationHypotheses.hLogPowLe3 H, IterationHypotheses.hLogPowLower H, IterationHypotheses.lamLower H, IterationHypotheses.lo_le H,
      IterationHypotheses.u_bound H, IterationHypotheses.hDeltaNonneg4 H, IterationHypotheses.hULower7 H, IterationHypotheses.hZcNonneg H, IterationHypotheses.hScaleCondition5 H,
      IterationHypotheses.hWindow2 H, IterationHypotheses.env H, IterationHypotheses.hMLePow H⟩
  have hc : 10 ^ 6 * (supportedSet + degree10 + cS + ⌈c₁⌉₊ + 1) ≤ IterationAssembly.scaledParameterBound supportedSet degree10 cS c₁ := le_rfl
  have hc' : 10 ^ 6 * (supportedSet + 1) ≤ IterationAssembly.scaledParameterBound supportedSet degree10 cS c₁ :=
    le_trans (Nat.mul_le_mul_left (10 ^ 6) (by omega)) hc
  have F := IterationAssembly.numericFacts_of_hypotheses supportedSet _ hc' hm H' hL hN
  obtain ⟨hG, hD, hR, hO, hE, hU, hD0, hK, hD1, hSizeEstimate, hFinalEstimate⟩ :=
    IterationAssembly.iteration_budget_bounds supportedSet degree10 cS c₁ hc₁ _ hc hm H' hL hN F
  obtain ⟨hFLeft, hFRight⟩ := IterationAssembly.both_hypotheses_of_iteration supportedSet degree10 cS c₁ hc₁ _ hc hm H' hL hN F
  have hFAux := IterationAssembly.kappa_final_parameters supportedSet degree10 cS c₁ hc₁ _ hc hm H' hL hN F
  have hOneLeT : (1 : ℝ) ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans F.hundred_le_T
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hEightLeTheta : (8 : ℝ) ≤ Θ := le_trans (by norm_num) F.hThetaLarge4
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ : (smallWeight Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    unfold smallWeight
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hThetaPos.le _), Real.rpow_neg hThetaPos.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hEightThetaLeThetaPowTen : 8 * Θ ≤ Θ ^ 10 := by
    have hEightLeThetaPowNine : 8 ≤ Θ ^ 9 := hEightLeTheta.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 8 * Θ ≤ Θ ^ 9 * Θ := mul_le_mul_of_nonneg_right hEightLeThetaPowNine hThetaPos.le
      _ = Θ ^ 10 := by ring
  have hTwiceSumMulThetaLeHalf : 2 * (L.sum : ℝ) * (smallWeight Θ : ℝ) ≤ 1 / 2 := by
    rw [hθ, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hThetaPos 10)]
    linarith [F.hNLeTwoTheta]
  have hcoe : ((2 * (L.sum : ℝ≥0) * smallWeight Θ : ℝ≥0) : ℝ) = 2 * (L.sum : ℝ) * (smallWeight Θ : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  have hle : 2 * (L.sum : ℝ≥0) * smallWeight Θ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hcoe, NNReal.coe_one]
    linarith
  have hRescaleOne : scaleWeights2 (1 : ℝ≥0) (shiftedWeightSystem m f) = shiftedWeightSystem m f := by
    funext β j k
    simp [scaleWeights2]
  refine
    { initialData := hFLeft
      hRestriction5 := hFRight
      hG := hG
      hNonneg40 := ?_
      etaPos := F.etaPos
      one_le_initial := F.heZero
      width_params_exist := ?_
      coe_sub_two_mul_of_le := by linarith
      hCoeSub := by rw [NNReal.coe_sub hle, hcoe, NNReal.coe_one]
      hDBound11 := hD
      hRBound9 := hR
      hOBound3 := hO
      hErrorBound8 := hE
      hUBound2 := hU
      D_nonneg := hD0
      errNonneg2 := hK
      hWeightsWithinBounds := fun α => by
        simpa [hRescaleOne] using StageBasics.scaledShiftedWeight_withinBounds F.etaPos (A := 1) le_rfl H.joinShiftedUnit H.stage_identity α
      hScaledWeightsWithinBounds := fun α => StageBasics.scaledShiftedWeight_withinBounds F.etaPos tsub_le_self H.joinShiftedUnit H.stage_identity α
      hLogPowLower2 := ?_
      logBound5 := ?_
      hU2 := hSizeEstimate
      hLoMargin := hFinalEstimate
      costBound := hD1
      hRescale3 := hFAux }
  · have h0 := F.T_pow 0 (Nat.zero_le _)
    rw [pow_zero] at h0
    linarith
  · intro α hα
    have h1 : (e 0 : ℝ) ≤ e α := by exact_mod_cast (F.stage_bounds α hα).1
    have h2 := F.hErrorScaleBound α hα
    constructor
    · linarith
    · linarith
  · intro s hs
    have h1 := H.hLogPowLower s hs
    have h2 : Real.log (2 ^ e s) ≤ Real.log (2 ^ e' s) :=
      Real.log_le_log (by positivity) (pow_le_pow_right₀ (by norm_num) (F.stage_bounds s hs).2)
    have h3 : 0 ≤ (IterationAssembly.scaledParameterBound supportedSet degree10 cS c₁ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogTNonneg
    linarith
  · intro s hs
    rw [Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_right (F.hErrorScaleBound s hs) hLogTwoPos.le
    linarith

end ZetaTheory.MatrixExpBound
