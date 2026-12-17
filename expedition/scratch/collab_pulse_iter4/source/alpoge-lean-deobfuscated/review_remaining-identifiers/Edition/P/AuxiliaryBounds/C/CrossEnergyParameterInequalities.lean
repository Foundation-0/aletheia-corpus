/- Reading edition
Proves that cross energy is nonnegative and gives elementary ratio bounds for G/e and
count-to-scale ratios. It bounds the Gram pairing of an approximant with a sum from below
by the cross energy minus an entropy error.
-/

module
public import P.AuxiliaryBounds.E.EntropyBoundsForApproximateLiftAddition
public import P.AuxiliaryBounds.D.DegreeControlledRationalBoxSums
public import P.AuxiliaryBounds.R.RationalNearPartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2) {sc : InfiniteDepthScaling}

theorem crossEnergy_nonneg (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ crossEnergy n a b :=
  Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) (le_of_lt hμ)

theorem count_ratio_le_quarter {e r Λ N : ℝ} (he : 0 < e) (hr : 10 ^ 4 ≤ r) (heProduct2 : 1 ≤ e * r) (hΛ : r ^ 20 ≤ Λ)
    (hN : N ≤ 10 ^ 5 * r ^ 5) : N / (e ^ 2 / (24 * r ^ 2) * Λ) ≤ 1 / 4 := by
  have hr0 : 0 < r := by linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  rw [div_le_iff₀ (by positivity)]
  have hTenPow44LeRPow11 : (10 : ℝ) ^ 44 ≤ r ^ 11 := by
    calc (10 : ℝ) ^ 44 = (10 ^ 4) ^ 11 := by norm_num
      _ ≤ r ^ 11 := pow_le_pow_left₀ (by norm_num) hr _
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
  have h3 : 10 ^ 5 * r ^ 5 ≤ r ^ 16 / 96 := by
    rw [le_div_iff₀ (by norm_num)]
    have : r ^ 16 = r ^ 5 * r ^ 11 := by ring
    rw [this]
    nlinarith [pow_pos hr0 5]
  linarith

theorem ratio_parameter_bounds {G e : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) :
    10 ^ 4 ≤ G / e ∧ 1 ≤ e * (G / e) ∧ G ≤ (G / e) ^ 2 ∧ 20 * G * (1 + Real.log (G / e)) ≤ (G / e) ^ 2 ∧
      2000 * (G + 1) ≤ (G / e) ^ 2 ∧ 1 / (G / e) ^ 2 ≤ e ∧ 100 ≤ (G / e) ^ 2 := by
  have heProduct2 : e * (G / e) = G := by field_simp
  set r := G / e
  have hr : 10 ^ 4 ≤ r := by
    have : 10 ^ 4 * e ≤ G := by linarith
    calc (10 : ℝ) ^ 4 = 10 ^ 4 * e / e := by field_simp
      _ ≤ G / e := div_le_div_of_nonneg_right this he.le
  have hr0 : 0 < r := by linarith
  have hGLeRDivHundred : G ≤ r / 100 := by
    have := mul_le_mul_of_nonneg_right he1 hr0.le
    linarith
  have hRLeSqDivTenPowFour : r ≤ r ^ 2 / 10 ^ 4 := by nlinarith only [hr, hr0]
  have hLogRUpper : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
  have hLogRNonneg : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hR : 20 * G * (1 + Real.log r) ≤ 20 * (r / 100) * (2 * r) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨hr, by rw [heProduct2]; linarith, by nlinarith only [hGLeRDivHundred, hRLeSqDivTenPowFour, hr], by nlinarith only [hR, hr], ?_, ?_,
    by nlinarith only [hr]⟩
  · nlinarith only [hGLeRDivHundred, hRLeSqDivTenPowFour, hr]
  · rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ e * r := by rw [heProduct2]; linarith
    nlinarith only [this, hr]

theorem Setup2.crossEnergy_sub_le_gram {q hU2 : ℕ} [NeZero q] [NeZero hU2] {b a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q b)
    (frameData5 : w.VanishingWeights sc hU2 a) {Z X : SampleDomain → ZMod q} {U₀ : SampleDomain → ZMod hU2} (hZU : Uniform2 (pair2 Z U₀)) (hX : Uniform2 X)
    {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4) (hAddErrorLe : prob (fun ω => lift2 X ω ≠ lift2 Z ω + lift2 U₀ ω) ≤ τ₀) :
    crossEnergy sc.n b a - 1000 * √sc.T * (sc.e + entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      pairing2 (J.Y X) (frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z) := by
  obtain ⟨hZNondeg, hUNondeg, -⟩ := nondegenerate_pair_iff.1 hZU
  have hZLoc : Loc Z := hZNondeg.1
  have hTauZeroNonneg : 0 ≤ τ₀ := (FiniteProbability.prob_nonneg _).trans hAddErrorLe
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
  set z := frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z with hzDef2
  have hx2 : norm2 x ≤ 2 * sqrtT := J.norm_le_of_boundedBy w hX
  have hYNormLeTwoSqrtT : norm2 (frameData5.Y U₀) ≤ 2 * sqrtT := frameData5.norm_le_of_boundedBy w hUNondeg
  have hHZLeT : H Z ≤ sc.T := by
    rw [Uniform2.H hZNondeg, ZMod.card]
    exact J.q_le
  have hf : norm2 (partitionValue w.A.toEquivariantModel Z) ≤ sqrtT := by
    rw [← Real.sqrt_sq (show 0 ≤ norm2 (partitionValue w.A.toEquivariantModel Z) from dist_nonneg), normFromZero_partitionElement_sq hZLoc]
    exact Real.sqrt_le_sqrt hHZLeT
  have hz3 : norm2 z ≤ 3 * sqrtT := by
    have h := MetricCone2.dist_box_eq_of_compatible (frameData5.Y U₀) (partitionValue w.A.toEquivariantModel Z) 0 0
    rw [MetricCone2.box_zero] at h
    show dist z 0 ≤ _
    unfold norm2 at hYNormLeTwoSqrtT hf
    linarith
  have hx0 : 0 ≤ norm2 x := dist_nonneg
  have hZNormNonneg : 0 ≤ norm2 z := dist_nonneg
  obtain ⟨hr, hRBound, hDeltaBound, hTenBound, hBf, hδ, hHundredLe⟩ := ratio_parameter_bounds (by linarith : 100 ≤ sc.G) he he1
  have hHG : H Z ≤ sc.G ^ 2 := by nlinarith only [hHZLeT, hScaleSpec, hT]
  obtain ⟨hYBox, hyf, hYAux, hYBound⟩ := exists_rat_near_partition w.additionLawsExistIff hZLoc (σ := sc.G) (δ := sc.e) (by linarith) he
    (by linarith) hHG
  obtain ⟨approxPoint, hya, hda⟩ := frameData5.approx U₀ hUNondeg
  have hΛ : ((sc.G / sc.e) ^ 2) ^ 10 ≤ sc.ω.Λ := by rw [← pow_mul]; exact sc.card_le2
  obtain ⟨wz, hwz, hWzAux, hWzBound⟩ := exists_rat_box_sum_approx w.additionLawsExistIff sc.ω (S := (sc.G / sc.e) ^ 2) (δ := sc.e) hHundredLe hδ
    (by linarith) hDeltaBound hTenBound hDeltaBound hBf hΛ hya hyf
  have hWzDistLe : dist wz z ≤ 3 * sc.e := by
    have h := MetricCone2.dist_box_eq_of_compatible approxPoint hYBox (frameData5.Y U₀) (partitionValue w.A.toEquivariantModel Z)
    linarith [dist_triangle wz (approxPoint ⊞₂ hYBox) z]
  have hZSpec : w.PathApproximation z (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + sc.e)
      (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + 20 * sc.G * (1 + Real.log (sc.G / sc.e)) + 1) *
        Real.log ((sc.G / sc.e) ^ 2)) (3 * sc.e) := ⟨wz, hwz, hWzDistLe⟩
  set ρ := sc.e * norm2 z + (7 * sc.e + 4 * φ) * (norm2 x + sc.e) with hRhoDef2
  set Q := norm2 x ^ 2 + norm2 z ^ 2 - 2 * crossEnergy sc.n b a + 2 * ρ with hQEq2
  have hN := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (J.names X hX) (frameData5.names U₀ hUNondeg)) hWzBound
  have hPrimeSpec : ∀ P ∈ sc.ω.S, ((∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 X) →
      dist (w.A.restrictValue P x) (w.cone2 P sc.n b E) ≤ sc.e) ∧ (∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 U₀) →
      dist (w.A.restrictValue P (frameData5.Y U₀)) (w.cone2 P sc.n a E) ≤ sc.e)) ∧
      (dist (w.A.restrictValue P wz) (w.A.restrictValue P approxPoint ⊞₂ w.A.restrictValue P hYBox) ≤ sc.e ∧
        dist approxPoint hYBox ≤ dist (w.A.restrictValue P approxPoint) (w.A.restrictValue P hYBox) + sc.e) →
      dist (w.A.restrictValue P x) (w.A.restrictValue P z) ^ 2 ≤ Q := fun P hP h =>
    w.approximation_bound_of_lift_add_error J frameData5 hZU hX hTauZeroNonneg hTauBound7 hAddErrorLe hda hWzDistLe hP h.1.1 h.1.2 h.2.1 (hYBound P)
  have hN' : sc.ω.ForMostGoodPrimes (sc.e + sc.e + sc.e) fun P => dist (w.A.restrictValue P x) (w.A.restrictValue P z) ≤ √Q :=
    PrimeWeights2.ForMostGoodPrimes.mono sc.ω hN le_rfl fun P hP h => Real.le_sqrt_of_sq_le (hPrimeSpec P hP h)
  have hQNonneg : 0 ≤ Q := by
    obtain ⟨P, hP, hPQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω hN (by linarith)
    have := hPrimeSpec P hP hPQ
    nlinarith [sq_nonneg (dist (w.A.restrictValue P x) (w.A.restrictValue P z))]
  set r := sc.G / sc.e with hrDef
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith only [hr]
  have hLogRUpper : Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hr0
    push_cast
    linarith
  have hLogRNonneg : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hr1
  set logCost := 20 * sc.G * (1 + Real.log (sc.G / sc.e)) with hLogTermDef
  have hS : sc.G + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hS' : sc.G + logCost + sc.e + 2 * sc.e ≤ 3 * r ^ 2 := by linarith
  have hK : 0 < sc.e ^ 2 / (24 * r ^ 2) := by positivity
  have hinv : 1 / sc.e ≤ r := by rw [div_le_iff₀ he]; linarith
  have hTotalCostBound : sc.G + (sc.G + 2000 * (sc.G + 1) + 10 ^ 4 * (sc.G + logCost + 1) * Real.log (r ^ 2)) +
      2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) ≤ 10 ^ 5 * r ^ 5 := by
    have h1 : 10 ^ 4 * (sc.G + logCost + 1) * Real.log (r ^ 2) ≤ 10 ^ 4 * (3 * r ^ 2) * (2 * r) :=
      mul_le_mul (by linarith) hLogRUpper hLogRNonneg (by positivity)
    have h2 : 2000 * (3 * r ^ 2) * (2 * (3 * r ^ 2) / sc.e) = 36000 * r ^ 4 * (1 / sc.e) := by
      field_simp
      ring
    have h3 : r ^ 4 * (1 / sc.e) ≤ r ^ 4 * r := mul_le_mul_of_nonneg_left hinv (by positivity)
    have h4 : r ^ 2 ≤ r ^ 5 / 10 ^ 12 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 12 ≤ r ^ 3 := by
        calc (10 : ℝ) ^ 12 = (10 ^ 4) ^ 3 := by norm_num
          _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, hr1]
    have h5 : r ^ 3 ≤ r ^ 5 / 10 ^ 8 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (10 : ℝ) ^ 8 ≤ r ^ 2 := by
        calc (10 : ℝ) ^ 8 = (10 ^ 4) ^ 2 := by norm_num
          _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      nlinarith only [this, pow_pos hr0 3]
    have hCubicIdentity : 10 ^ 4 * (3 * r ^ 2) * (2 * r) = 60000 * r ^ 3 := by ring
    have h7 : r ^ 4 * r = r ^ 5 := by ring
    linarith
  have hR20LeLambda : r ^ 20 ≤ sc.ω.Λ := sc.card_le2
  have hLambdaAux2 := count_ratio_le_quarter he hr hRBound hR20LeLambda hTotalCostBound
  have hd := w.dist_le_of_reductions_close (J.approx X hX) hZSpec he hS hS' hK sc.ω hN' (by linarith)
  have hSqrtErrorEq : √(8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2))) = sc.e := by
    rw [show 8 * (3 * r ^ 2) * (sc.e ^ 2 / (24 * r ^ 2)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [hSqrtErrorEq] at hd
  have hd' : dist x z ≤ √Q + 17 * sc.e := by linarith
  have hBAux := crossEnergy_nonneg sc.n b a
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
    nlinarith only [hXNormSqBound, hZNormSqBound, hρ, hBAux, hEMulSqrtTLe, hESqLeEMulSqrtT, hEMulPhiLe, hPhiMulSqrtTLe, hSqrtTLeSqDivTen, hTenLeSqrtT]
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
  linarith [hQEq2, hDistSqBound, hSqrtQAddErrorSq, hEMulSqrtQLe, hρ, hESqLeEMulSqrtT, hEMulPhiLe]

end ZeroEstimates
