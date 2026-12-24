/- Reading edition
Combines scalar budget inequalities with approximation hypotheses to bound the Gram
pairing of two vanishing-weight realizations below by cross energy minus an
entropy-controlled error when integer lifts mostly add.
-/

module
public import P.AuxiliaryBounds.V.VanishingWeightPairDistance
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.W.WeightedPrimeRationalSumApproximation
public import P.AuxiliaryBounds.F.FieldRationalNearPartitions
public import P.AuxiliaryBounds.C.CrossEnergyParameterInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L}

private theorem ratio_le_quarter_of_scale {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (heProduct2 : 1 ≤ e * r)
    (hΛ : r ^ 20 ≤ Λ) (hN : N ≤ 10 ^ 5 * r ^ 7) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have hK : r ^ 16 / 96 ≤ 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) := by
    have h1 : 1 / 4 * (e ^ 2 / (24 * r ^ 2) * Λ) = (e * r) ^ 2 * Λ / (96 * r ^ 4) := by
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hDistConeLe : 1 ≤ (e * r) ^ 2 := one_le_pow₀ heProduct2
    have h2 : r ^ 20 ≤ (e * r) ^ 2 * Λ :=
      calc r ^ 20 ≤ 1 * Λ := by linarith
        _ ≤ (e * r) ^ 2 * Λ := mul_le_mul_of_nonneg_right hDistConeLe hLambdaPos.le
    have h3 : r ^ 16 * (96 * r ^ 4) = 96 * r ^ 20 := by ring
    nlinarith only [h2, h3]
  have h3 : 10 ^ 5 * r ^ 7 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have hTenPowLeRNinth : (10 : ℝ) ^ 36 ≤ r ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ r ^ 9 := pow_le_pow_left₀ (by norm_num) hr _
    have : r ^ 16 = r ^ 7 * r ^ 9 := by ring
    rw [this]
    nlinarith [pow_pos hr0 7]
  linarith

private theorem aux_budget_le_scale_pow_seven {d c G logScale6 e r : ℝ} (hr : 10 ^ 4 ≤ r) (he : 0 < e) (hinv : 1 / e ≤ r)
    (hdr : d ≤ r) (hc0 : 0 ≤ c) (hCLeR : c ≤ r) (hGNonneg : 0 ≤ G) (hGLeR : G ≤ r) (hGLeRSq : G ≤ r ^ 2)
    (hLogScaleNonneg2 : 0 ≤ logScale6) (hLogScaleLeSq : logScale6 ≤ r ^ 2) :
    d * (G + (G + c * (G + 1) + 10 * c * (G + logScale6 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) ≤ 10 ^ 5 * r ^ 7 := by
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have hLogRUpper : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have hLogRNonneg : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  have hA1 : c * (G + 1) ≤ r * (r + 1) := mul_le_mul hCLeR (by linarith) (by linarith) hr0.le
  have hCMulGSumBound : c * (G + logScale6 + 1) ≤ r * (3 * r ^ 2) := mul_le_mul hCLeR (by linarith) (by linarith) hr0.le
  have hA2 : 10 * c * (G + logScale6 + 1) * Real.log (r ^ 2) ≤ 60 * r ^ 4 := by
    have h1 := mul_le_mul hCMulGSumBound hLogRUpper hLogRNonneg (by positivity)
    have e1 : 10 * c * (G + logScale6 + 1) * Real.log (r ^ 2) = 10 * (c * (G + logScale6 + 1) * Real.log (r ^ 2)) := by ring
    have e2 : r * (3 * r ^ 2) * (2 * r) = 6 * r ^ 4 := by ring
    linarith
  have hScaledRSqBound : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 18 * r ^ 6 := by
    have hScaledRSqFactor : c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) = 18 * r ^ 4 * (c * (1 / e)) := by
      field_simp
      ring
    have h1 : c * (1 / e) ≤ r * r := mul_le_mul hCLeR hinv (by positivity) hr0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * r ^ 4)
    have hRFourthMulSqEq : 18 * r ^ 4 * (r * r) = 18 * r ^ 6 := by ring
    linarith
  have hp1 : r ≤ r ^ 6 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hp2 : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hRFourthLeSixth : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have t1 : 0 ≤ c * (G + 1) := mul_nonneg hc0 (by linarith)
  have t2 : 0 ≤ 10 * c * (G + logScale6 + 1) * Real.log (r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by linarith)) hLogRNonneg
  have hScaledRSqNonneg : 0 ≤ c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) :=
    mul_nonneg (mul_nonneg hc0 (by positivity)) (by positivity)
  have hTotalNonneg : 0 ≤ G + (G + c * (G + 1) + 10 * c * (G + logScale6 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) := by linarith
  have hA : G + (G + c * (G + 1) + 10 * c * (G + logScale6 + 1) * Real.log (r ^ 2)) +
      c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e) ≤ 100 * r ^ 6 := by
    have hRMulSuccEq : r * (r + 1) = r ^ 2 + r := by ring
    linarith
  calc _ ≤ r * (G + (G + c * (G + 1) + 10 * c * (G + logScale6 + 1) * Real.log (r ^ 2)) +
        c * (3 * r ^ 2) * (2 * (3 * r ^ 2) / e)) := mul_le_mul_of_nonneg_right hdr hTotalNonneg
    _ ≤ r * (100 * r ^ 6) := mul_le_mul_of_nonneg_left hA hr0.le
    _ = 100 * r ^ 7 := by ring
    _ ≤ 10 ^ 5 * r ^ 7 := by have := pow_pos hr0 7; linarith

set_option maxHeartbeats 800000 in
private theorem Setup2.crossEnergy_sub_le_gram_of_approx {q hU2 : ℕ} [NeZero q] [NeZero hU2] {b a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q b)
    (hc : w.supportedSet ≤ sc.T) (frameData5 : w.VanishingWeights sc β hU2 a) {Z X : SampleDomain → ResidueVector w.D q} {U₀ : SampleDomain → ResidueVector w.D hU2}
    (hZU : Uniform2 (pair2 Z U₀)) (hX : Uniform2 X) {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4)
    (hAddErrorLe : prob (fun o => w.galoisIntegerLift β X o ≠ w.galoisIntegerLift β Z o + w.galoisIntegerLift β U₀ o) ≤ τ₀)
    (hStepDistLe : ∀ {hPrimeMem4 approxPoint5 wz : w.W.M.F}, dist hPrimeMem4 (frameData5.Y U₀) ≤ sc.e →
      dist wz (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) ≤ 3 * sc.e → ∀ {P : Nat.Primes}, P ∈ sc.ω.S →
      (∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (w.galoisIntegerLift β X) →
        dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n b E) ≤ sc.e) →
      (∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (w.galoisIntegerLift β U₀) →
        dist (w.reduce2 P (frameData5.Y U₀)) (w.toBase5.cone2 P sc.n a E) ≤ sc.e) →
      dist (w.reduce2 P wz) (w.reduce2 P hPrimeMem4 ⊞₂ w.reduce2 P approxPoint5) ≤ sc.e →
      dist (w.reduce2 P approxPoint5) (partitionValue (w.A.res P) Z) ≤ sc.e →
      dist (w.reduce2 P (J.Y X)) (w.reduce2 P (frameData5.Y U₀ ⊞₂ partitionValue w.W Z)) ^ 2 ≤
        norm2 (J.Y X) ^ 2 + norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) ^ 2 - 2 * crossEnergy sc.n b a +
          2 * (sc.e * norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) +
            (7 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) * (norm2 (J.Y X) + sc.e))) :
    crossEnergy sc.n b a - 1000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      pairing2 (J.Y X) (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) := by
  obtain ⟨hZNondeg, hUNondeg, -⟩ := nondegenerate_pair_iff.1 hZU
  have hZLocal : Loc Z := hZNondeg.1
  have hω : w.Support2 sc.ω := J.supported4
  have he := sc.tPowInvPos
  have hT := sc.hundred_le_T
  have hScaleSpec := sc.threshold_le_half
  have hτ := sc.eps_pos
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tLe
    have hDistConeLe : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) hDistConeLe (by norm_num)
    have hEDivTLeE : sc.e / sc.T ≤ sc.e := div_le_self he.le (by linarith)
    linarith
  have hTauZeroNonneg : 0 ≤ τ₀ := (FiniteProbability.prob_nonneg _).trans hAddErrorLe
  set sqrtT := √sc.T with hSqrtTDef
  have hSqrtTSq : sqrtT ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have hTenLeSqrtT : 10 ≤ sqrtT := by
    rw [hSqrtTDef, show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ := entropyScale (2 * τ₀ + 2 * sc.τ) sc.T with hPhiDef3
  have hPhiNonneg : 0 ≤ φ := Real.sqrt_nonneg _
  have hPhiLeTwoSqrtT : φ ≤ 2 * sqrtT := by
    have hb := Real.binEntropy_le_log_two (p := 2 * τ₀ + 2 * sc.τ)
    have hl := Real.log_two_lt_d9
    have h4 : Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T ≤ (2 * sqrtT) ^ 2 := by
      have : (2 * τ₀ + 2 * sc.τ) * sc.T ≤ 1 * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    rw [hPhiDef3, entropyScale]
    calc √(Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T) ≤ √((2 * sqrtT) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = 2 * sqrtT := Real.sqrt_sq (by linarith)
  set x := J.Y X with hxDef3
  set z := frameData5.Y U₀ ⊞₂ partitionValue w.W Z with hzDef2
  have hx2 : norm2 x ≤ 2 * sqrtT := J.norm_le_of_boundedBy w hX
  have hYNormLeTwoSqrtT : norm2 (frameData5.Y U₀) ≤ 2 * sqrtT := frameData5.norm_le_of_boundedBy w hUNondeg
  have hHZLeT : H Z ≤ sc.T := by
    rw [Uniform2.H hZNondeg, w.card_copy_sum, Nat.cast_pow, Real.log_pow]
    exact J.q_le
  have hf : norm2 (partitionValue w.W Z) ≤ sqrtT := by
    rw [← Real.sqrt_sq (show 0 ≤ norm2 (partitionValue w.W Z) from dist_nonneg), normFromZero_partitionElement_sq hZLocal]
    exact Real.sqrt_le_sqrt hHZLeT
  have hz3 : norm2 z ≤ 3 * sqrtT := by
    have h := MetricCone2.dist_box_eq_of_compatible (frameData5.Y U₀) (partitionValue w.W Z) 0 0
    rw [MetricCone2.box_zero] at h
    show dist z 0 ≤ _
    unfold norm2 at hYNormLeTwoSqrtT hf
    linarith
  have hx0 : 0 ≤ norm2 x := dist_nonneg
  have hZNormNonneg : 0 ≤ norm2 z := dist_nonneg
  obtain ⟨hr, hRBound, hGLeRSq, hLogScaleLeSq, hBf, hδ, hHundredLe⟩ := ratio_parameter_bounds (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [hHZLeT, hScaleSpec, hT]
  have hGLeScaledG : sc.G ≤ sc.G / sc.e / 100 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ he]
    nlinarith only [he1, hScaleSpec, hT]
  have hCLeScaledG : w.supportedSet ≤ sc.G / sc.e / 100 := hc.trans (hScaleSpec.trans hGLeScaledG)
  have hCNonneg : 0 ≤ w.supportedSet := le_trans (Nat.cast_nonneg _) w.card_index_le_scale
  have hCMulGSuccBound : w.supportedSet * (sc.G + 1) ≤ (sc.G / sc.e) ^ 2 := by
    have h1 : w.supportedSet * (sc.G + 1) ≤ sc.G / sc.e / 100 * (sc.G / sc.e / 100 + 1) :=
      mul_le_mul hCLeScaledG (by linarith) (by linarith) (by linarith)
    nlinarith only [h1, hr]
  have hCLeRatioSq : w.supportedSet ≤ (sc.G / sc.e) ^ 2 := by nlinarith only [hCLeScaledG, hr]
  obtain ⟨approxPoint5, hyf, hYAux, hYEstimate⟩ := ZeroEstimates.Field.Quantitative2.exists_rat_near_partition w hZLocal (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨hPrimeMem4, hya, hda⟩ := frameData5.approx U₀ hUNondeg
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.card_le2
  obtain ⟨wz, hwz, hDistLe22, hWzEstimate⟩ := ZeroEstimates.Field.Quantitative2.exists_rat_box_sum_approx w sc.ω hω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) hHundredLe hCLeRatioSq
    hδ (by linarith) hGLeRSq hLogScaleLeSq hGLeRSq hCMulGSuccBound hΛ hya hyf
  have hWzDist : dist wz z ≤ 3 * sc.e := by
    have h := MetricCone2.dist_box_eq_of_compatible hPrimeMem4 approxPoint5 (frameData5.Y U₀) (partitionValue w.W Z)
    linarith [dist_triangle wz (hPrimeMem4 ⊞₂ approxPoint5) z]
  have hZSpec : w.PathApproximation z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + w.supportedSet * (sc.G + 1) + 10 * w.supportedSet * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, hWzDist⟩
  set ρ := sc.e * norm2 z + (7 * sc.e + 4 * φ) * (norm2 x + sc.e) with hRhoDef2
  set Q := norm2 x ^ 2 + norm2 z ^ 2 - 2 * crossEnergy sc.n b a + 2 * ρ with hQEq2
  have hN := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (J.names X hX) (frameData5.names U₀ hUNondeg)) hWzEstimate
  have hForallP : ∀ P ∈ sc.ω.S, ((∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (w.galoisIntegerLift β X) →
      dist (w.reduce2 P x) (w.toBase5.cone2 P sc.n b E) ≤ sc.e) ∧ (∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.nearResidues P sc.n sc.τ E (w.galoisIntegerLift β U₀) → dist (w.reduce2 P (frameData5.Y U₀)) (w.toBase5.cone2 P sc.n a E) ≤ sc.e)) ∧
      (dist (w.reduce2 P wz) (w.reduce2 P hPrimeMem4 ⊞₂ w.reduce2 P approxPoint5) ≤ sc.e ∧
        dist hPrimeMem4 approxPoint5 ≤ dist (w.reduce2 P hPrimeMem4) (w.reduce2 P approxPoint5) + sc.e) →
      dist (w.reduce2 P x) (w.reduce2 P z) ^ 2 ≤ Q := fun P hP h =>
    hStepDistLe hda hWzDist hP h.1.1 h.1.2 h.2.1 (hYEstimate P (hω hP))
  have hN' : sc.ω.ForMostGoodPrimes (sc.e + sc.e + sc.e) fun P => dist (w.reduce2 P x) (w.reduce2 P z) ≤ √Q :=
    PrimeWeights2.ForMostGoodPrimes.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (hForallP P hP h)
  have hQNonneg : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω hN (by linarith)
    have := hForallP P hP hPQ
    nlinarith [sq_nonneg (dist (w.reduce2 P x) (w.reduce2 P z))]
  set r := sc.G / sc.e with hrDef
  have hr0 : 0 < r := by linarith
  have h1r : 1 ≤ r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have hLogRUpper : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have hLogRNonneg : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set logScale6 := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with hLogTermDef
  have hLogScaleNonneg2 : 0 ≤ logScale6 := by
    have : 0 ≤ Real.log r := Real.log_nonneg h1r
    rw [hLogTermDef]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + logScale6 + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have hGLeR : sc.G ≤ r := by linarith
  have hCLeR2 : w.supportedSet ≤ r := by linarith
  have hdr : (Fintype.card w.D : ℝ) ≤ r := w.card_index_le_scale.trans hCLeR2
  have hEstimate := aux_budget_le_scale_pow_seven hr he hinv hdr hCNonneg hCLeR2 (by linarith) hGLeR hGLeRSq hLogScaleNonneg2 hLogScaleLeSq
  have hRPowTwentyLeLambda : r ^ 20 ≤ sc.ω.Λ := sc.card_le2
  have hRatioEstimate := ratio_le_quarter_of_scale he hr hRBound hRPowTwentyLeLambda hEstimate
  have hd := w.dist_le_of_reductions_close (J.approx X hX) hZSpec he hS hS' hK sc.ω hω hN' (by linarith)
  have hSqrtErrorEq : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [hSqrtErrorEq] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have hGNonneg := crossEnergy_nonneg sc.n b a
  have hEMulZNormLe : sc.e * norm2 z ≤ sc.e * (3 * sqrtT) := mul_le_mul_of_nonneg_left hz3 he.le
  have hScaledXNormLe : (7 * sc.e + 4 * φ) * (norm2 x + sc.e) ≤ (7 * sc.e + 4 * φ) * (2 * sqrtT + sc.e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hρ : ρ ≤ 17 * (sc.e * sqrtT) + 7 * sc.e ^ 2 + 8 * (φ * sqrtT) + 4 * (sc.e * φ) := by
    have : (7 * sc.e + 4 * φ) * (2 * sqrtT + sc.e) =
        14 * (sc.e * sqrtT) + 7 * sc.e ^ 2 + 8 * (φ * sqrtT) + 4 * (sc.e * φ) := by ring
    linarith
  have hEMulSqrtTLe : sc.e * sqrtT ≤ sqrtT / 100 := by nlinarith only [he1, hTenLeSqrtT]
  have hESqLeEMulSqrtT : sc.e ^ 2 ≤ sc.e * sqrtT := by nlinarith only [he, he1, hTenLeSqrtT]
  have hEMulPhiLe : sc.e * φ ≤ φ * sqrtT := by nlinarith only [he1, hTenLeSqrtT, hPhiNonneg]
  have hPhiMulSqrtTLe : φ * sqrtT ≤ 2 * sqrtT ^ 2 := by nlinarith only [hPhiLeTwoSqrtT, hTenLeSqrtT]
  have hSqrtTLeSqDivTen : sqrtT ≤ sqrtT ^ 2 / 10 := by nlinarith only [hTenLeSqrtT]
  have hXNormSqBound : norm2 x ^ 2 ≤ 4 * sqrtT ^ 2 := by nlinarith only [hx2, hx0]
  have hZNormSqBound : norm2 z ^ 2 ≤ 9 * sqrtT ^ 2 := by nlinarith only [hz3, hZNormNonneg]
  have hQLeSevenSqrtTSq : Q ≤ (7 * sqrtT) ^ 2 := by
    rw [hQEq2]
    nlinarith only [hXNormSqBound, hZNormSqBound, hρ, hGNonneg, hEMulSqrtTLe, hESqLeEMulSqrtT, hEMulPhiLe, hPhiMulSqrtTLe, hSqrtTLeSqDivTen, hTenLeSqrtT]
  have hsq : √Q ≤ 7 * sqrtT := (Real.sqrt_le_sqrt hQLeSevenSqrtTSq).trans_eq (Real.sqrt_sq (by linarith))
  have hDistSqBound : dist x z ^ 2 ≤ (√Q + 17 * sc.e) ^ 2 := pow_le_pow_left₀ dist_nonneg hd' 2
  have hSqrtQAddErrorSq : (√Q + 17 * sc.e) ^ 2 = Q + 34 * (sc.e * √Q) + 289 * sc.e ^ 2 := by
    have := Real.sq_sqrt hQNonneg
    nlinarith only [this]
  have hEMulSqrtQLe : sc.e * √Q ≤ 7 * (sc.e * sqrtT) := by nlinarith only [hsq, he]
  have hip : pairing2 x z = (norm2 x ^ 2 + norm2 z ^ 2 - dist x z ^ 2) / 2 := rfl
  rw [hip]
  have hgoal : 1000 * sqrtT * (sc.e + φ) = 1000 * (sc.e * sqrtT) + 1000 * (φ * sqrtT) := by ring
  rw [hgoal]
  have hEMulSqrtTNonneg : 0 ≤ sc.e * sqrtT := by positivity
  have hPhiMulSqrtTNonneg : 0 ≤ φ * sqrtT := mul_nonneg hPhiNonneg (by linarith)
  linarith only [hQEq2, hDistSqBound, hSqrtQAddErrorSq, hEMulSqrtQLe, hρ, hESqLeEMulSqrtT, hEMulPhiLe, hEMulSqrtTNonneg, hPhiMulSqrtTNonneg]

theorem Setup2.crossEnergy_sub_le_gram {q hU2 : ℕ} [NeZero q] [NeZero hU2] {b a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q b)
    (hc : w.supportedSet ≤ sc.T) (frameData5 : w.VanishingWeights sc β hU2 a) {Z X : SampleDomain → ResidueVector w.D q} {U₀ : SampleDomain → ResidueVector w.D hU2}
    (hZU : Uniform2 (pair2 Z U₀)) (hX : Uniform2 X) {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4)
    (hAddErrorLe : prob (fun o => w.galoisIntegerLift β X o ≠ w.galoisIntegerLift β Z o + w.galoisIntegerLift β U₀ o) ≤ τ₀) :
    crossEnergy sc.n b a - 1000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      pairing2 (J.Y X) (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) := by
  exact w.crossEnergy_sub_le_gram_of_approx J hc frameData5 hZU hX hTauBound7 hAddErrorLe @fun _ _ _ hda hDistLe22 _ hP h1 h2 h3 h4 =>
    w.approximation_bound_of_lift_add_error J frameData5 hZU hX ((FiniteProbability.prob_nonneg _).trans hAddErrorLe) hTauBound7 hAddErrorLe hda hDistLe22 hP h1 h2 h3 h4

end ZeroEstimates.Field.Quantitative2
