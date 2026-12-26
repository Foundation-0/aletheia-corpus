/- Reading edition
Defines scaled indicator weights, hypotheses for a paired transfer stage, admissible
integer shifts, transferred weights, and the associated quantitative bound.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

def scaledIndicatorWeights (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → WeightSystem := scaleWeights2 A fun α => WeightSystem.indicatorBelow (f α)

structure satisfiesStageHypotheses (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (e : PairDecomposition Pl Rest σ) (f : σ → ℤ → ℕ)
    (A : ℝ≥0) (q : σ → ℕ) (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0) : Prop where
  prime_power_scale_of_bounds : PrimePowerApproximation.isAdmissible2 sc
  etaPos : 0 < η
  hHalfLeA : 1 / 2 ≤ A
  a_le_one : A ≤ 1
  stage_identity : ∀ α j, f α j ≤ m
  mLeN : m ≤ sc.n
  pairStepBounds : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1
  ok : ∀ α, (scaledIndicatorWeights A f α).withinBounds m k₀ k₁
  kZeroNonneg : 0 ≤ k₀
  ratio : Real.exp (k₁ * η) ≤ 1.9
  admissibleScale_weightTarget : e.AdmissibleScale a q
  q_pow_two : ∀ α, ∃ j : ℕ, q α = 2 ^ j
  aPrime_le_add : a ≤ 2
  kLowerBound : 3 ≤ k
  hKLe11 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  hLogWidth : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  t_pos : 0 < t
  logBalancedWordCount_eq_sum : lam = k * (t : ℝ)
  hScaleBound32 : 16 * h ≤ lam
  heightBound7 : (t : ℝ) ≤ h
  pairRatioLowerBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)
  lowerBound7 : 4 ≤ J
  min_le : J ≤ sc.T
  hVarpiNonneg : 0 ≤ ϖ
  hWidthSq : ϖ ^ 2 = 10 * Real.log J / J

def AdmissibleWeight (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn : ℝ) (wi : ℤ) : Prop :=
  0 ≤ wi ∧ (wi : ℝ) ≤ Hn ∧ ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0

def transferredIndicatorWeights (e : PairDecomposition Pl Rest σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → WeightSystem :=
  e.transferPairedWeights (scaledIndicatorWeights A f) f (PairDecomposition.squareInterp h η lam)

def stageTransferBound {σ Pl Rest : Type} [Fintype σ] [Fintype Pl] (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ)
    (e : PairDecomposition Pl Rest σ) (f : σ → ℤ → ℕ) (A : ℝ≥0) (a k c : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) : ℝ :=
  A * h * (∑ π, ((WeightSystem.indicatorBelow (f (e.up π))).wt η m k₀ k₁ - (WeightSystem.indicatorBelow (f (e.lo π))).wt η m k₀ k₁)) *
      Real.log a +
    Fintype.card σ * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)))

end ZetaTheory.WeightedStepFiberCompatibility
