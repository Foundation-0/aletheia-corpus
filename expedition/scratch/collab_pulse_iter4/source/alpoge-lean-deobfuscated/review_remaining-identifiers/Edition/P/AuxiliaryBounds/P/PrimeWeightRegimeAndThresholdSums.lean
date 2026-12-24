/- Reading edition
Defines quantitative growth and grid conditions, proves they persist under decreasing the
exponent to at least ten, and introduces modulus constraints and weighted threshold sums.
-/

module
public import P.AuxiliaryBounds.T.TilingProfilesAndDepthRatios
public import P.AuxiliaryBounds.R.RampDefectProfileHypothesis
public import P.ZeroEstimates.W.WeightedIterateProfileBounds
public import P.ZeroEstimates.Q.QuadraticBarrierIterateContraction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open ZeroEstimates.RectangleRepresentation

structure RegimeParams (κ : ℕ) (ω : PrimeWeights2) (g : ExtendedGridPoint) (L m h k Y : ℕ) (ℓ S G wd : ℝ) : Prop where
  growth_scale : GrowthScale ω S G
  m_ge : (10 : ℝ) ^ 6 ≤ m
  hBaseBound9 : 200 ≤ ℓ
  hEllSqBound : (200 * ℓ) ^ κ ≤ m
  hKappaBound10 : 10 ≤ κ
  hMPowLe3 : (m : ℝ) ^ (40 * κ) ≤ S
  hLogBound32 : Real.log S ≤ ℓ
  hLogLeBound : Real.log G ≤ ℓ
  hLogPrimeLe2 : ∀ P ∈ ω.S, Real.log P ≤ ℓ
  thin : ω.InDyadicRange Y (S ^ κ)⁻¹
  hXLo : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ Y
  hXLeLambda : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ ω.Λ
  hPowFourLe : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G
  hSPowLeBeta2 : (S * g.levelScale2 L) ^ κ ≤ g.β
  hSkLe : S ^ κ ≤ k
  hMWdLe : 2 * (m * wd) ≤ k * g.scaledLevel2 L
  hKMSqLe : 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ g.levelScale2 L
  hMSqWdLe : 6 * ((m : ℝ) ^ 2 * wd) ≤ g.levelScale2 L * g.scaledLevel2 L
  hKPowLe : (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
  hLowerLe : g.scaledLevel2 L * (m : ℝ) ^ (40 * κ + 2) ≤ wd
  top_le : 4 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η)
  etaLe2 : g.η ≤ ((m : ℝ) ^ 40)⁻¹
  hAOne8 : (m : ℝ) ^ 6 ≤ 2 ^ h
  hCastBound3 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6
  hLBound10 : 1 ≤ L

theorem RegimeParams.mono {κ κ' : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : RegimeParams κ' ω g L m h k Y ℓ S G wd) (hκ : 10 ≤ κ) (hκκ' : κ ≤ κ') :
    RegimeParams κ ω g L m h k Y ℓ S G wd := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm1) hR.hMPowLe3
  have hpr : (1 : ℝ) ≤ g.levelScale2 L := by
    unfold ExtendedGridPoint.levelScale2
    exact Real.one_le_exp (by have := g.eta_pos; positivity)
  have hOneLeK : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hR.hSkLe
  have hOneLeBeta : (1 : ℝ) ≤ g.β :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 hpr)) hR.hSPowLeBeta2
  have hj1 : (1 : ℝ) ≤ g.scaledLevel2 L := by
    unfold ExtendedGridPoint.scaledLevel2
    exact one_le_mul_of_one_le_of_one_le hOneLeBeta hpr
  have hOneLeWd : (1 : ℝ) ≤ wd :=
    le_trans (one_le_mul_of_one_le_of_one_le hj1 (one_le_pow₀ hm1)) hR.hLowerLe
  have hb1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hOneLeWd
    nlinarith
  have hℓ : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.hBaseBound9]
  have hsk : S ^ κ ≤ S ^ κ' := pow_le_pow_right₀ hS1 hκκ'
  have hSPowKappaPos : 0 < S ^ κ := by positivity
  have hThin := hR.thin
  unfold PrimeWeights2.InDyadicRange at hThin
  refine
    { growth_scale := hR.growth_scale
      m_ge := hR.m_ge
      hBaseBound9 := hR.hBaseBound9
      hEllSqBound := (pow_le_pow_right₀ hℓ hκκ').trans hR.hEllSqBound
      hKappaBound10 := hκ
      hMPowLe3 := (pow_le_pow_right₀ hm1 (by omega)).trans hR.hMPowLe3
      hLogBound32 := hR.hLogBound32
      hLogLeBound := hR.hLogLeBound
      hLogPrimeLe2 := hR.hLogPrimeLe2
      thin := ?_
      hXLo := (pow_le_pow_right₀ hb1 hκκ').trans hR.hXLo
      hXLeLambda := (pow_le_pow_right₀ hb1 hκκ').trans hR.hXLeLambda
      hPowFourLe := hR.hPowFourLe
      hSPowLeBeta2 := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hS1 hpr) hκκ').trans hR.hSPowLeBeta2
      hSkLe := hsk.trans hR.hSkLe
      hMWdLe := hR.hMWdLe
      hKMSqLe := hR.hKMSqLe
      hMSqWdLe := hR.hMSqWdLe
      hKPowLe := (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hOneLeK hS1) hκκ') (by positivity)).trans
        hR.hKPowLe
      hLowerLe := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (by omega))
        (by linarith)).trans hR.hLowerLe
      top_le := hR.top_le
      etaLe2 := hR.etaLe2
      hAOne8 := hR.hAOne8
      hCastBound3 := hR.hCastBound3
      hLBound10 := hR.hLBound10 }
  unfold PrimeWeights2.InDyadicRange
  intro P hP
  obtain ⟨h1, h2⟩ := hThin P hP
  refine ⟨h1, h2.trans ?_⟩
  gcongr

def IsAdmissibleModulus (κ : ℕ) (ω : PrimeWeights2) (m : ℕ) (ℓ S wd : ℝ) (n q : ℕ) : Prop :=
  (∀ P ∈ ω.S, (P : ℝ) ^ n * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ q) ∧ Real.log q ≤ m * ℓ ^ 2

def thresholdScale (m : ℕ) (wd r : ℝ) (B : ℕ) : ℝ :=
  bandGain B * rectangleScale (blockParam m) * r * wd / (2 * B)

def weightedThresholdSum (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 (blockParam m), Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B *
    ThresholdIteration.thresholdIterate (rampDefectProfile k (thresholdScale m wd r B) μ) (1 / (2 * ((B : ℝ) + 5))) (sampleCount B) i

end ZeroEstimates
