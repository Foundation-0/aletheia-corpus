/- Reading edition
Proves an elementary cubic scaling inequality and then shows that a box sum of
approximants over two disjointly indexed families is a good combined point under size
bounds.
-/

module
public import P.AuxiliaryBounds.G.GoodCombinedPointsOverNumberRings
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
import P.AuxiliaryBounds.G.GaloisTwistedApproximantCombinations
import P.AuxiliaryBounds.B.BoxSumMomentsAndScaleRatio
import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
import P.AuxiliaryBounds.T.ThresholdCutOfDigitSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.GoodPointAssembly2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem div_cube_le_lambda (sc : InfiniteDepthScaling) {X : ℝ} (hXNonneg10 : 0 ≤ X) (hX : X ≤ 1728 * sc.G ^ 6) :
    X / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
  have hT := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by
    rw [div_le_iff₀ (by linarith)]; linarith)
  have hG : (100 : ℝ) ≤ sc.G := hT.trans hTLeG
  have hΛ := sc.card_le2
  rw [div_pow] at hΛ
  refine le_trans ?_ hΛ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hEPowLe : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le he1
  have hConstLeG : (1728 * 216 : ℝ) ≤ sc.G ^ 14 :=
    calc (1728 * 216 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
  have h1 : X * sc.e ^ 17 ≤ 1728 * sc.G ^ 6 := (mul_le_of_le_one_right hXNonneg10 hEPowLe).trans hX
  have hGPowNonneg2 : 0 ≤ sc.G ^ 6 := by positivity
  have h2 : X * sc.e ^ 17 * 216 ≤ sc.G ^ 6 * sc.G ^ 14 := by nlinarith
  have hECubeNonneg : 0 ≤ sc.e ^ 3 / 216 := by positivity
  calc X * sc.e ^ 20 = (X * sc.e ^ 17 * 216) * (sc.e ^ 3 / 216) := by ring
    _ ≤ (sc.G ^ 6 * sc.G ^ 14) * (sc.e ^ 3 / 216) := mul_le_mul_of_nonneg_right h2 hECubeNonneg
    _ = sc.G ^ 20 * (sc.e / 6) ^ 3 := by ring

set_option maxHeartbeats 800000 in
theorem is_good_combined_point_of_sum (w : Setup2 L) {sc : InfiniteDepthScaling} {ν : Type} [Fintype ν] [DecidableEq ν] {ι₁ ι₂ : Type}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) {N : ℕ} (hs : s₁.card + s₂.card ≤ N) (hN : 1 ≤ N)
    (e₁ : ι₁ → ν × (L ≃ₐ[ℚ] L)) (e₂ : ι₂ → ν × (L ≃ₐ[ℚ] L))
    (he₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, e₁ i = e₁ j → i = j) (he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e₂ i = e₂ j → i = j)
    (hDisjointIdx : ∀ i ∈ s₁, ∀ j ∈ s₂, e₁ i ≠ e₂ j) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha0 : ∀ α, (∀ i ∈ s₁, e₁ i ≠ α) → (∀ j ∈ s₂, e₂ j ≠ α) → a α = 0) (ha : ∀ α, IsDecreasingProfile sc.n (a α))
    {q₁ : ι₁ → ℕ} [∀ i, NeZero (q₁ i)] {q₂ : ι₂ → ℕ} [∀ i, NeZero (q₂ i)] {G₀ e₀ ε₀ : ℝ}
    (J₁ : ∀ i, w.RationalApproximantFamily sc.ω (e₁ i).2 (q₁ i) sc.n (a (e₁ i)) G₀ G₀ e₀ sc.τ ε₀)
    (J₂ : ∀ j, w.RationalApproximantFamily sc.ω (e₂ j).2 (q₂ j) sc.n (a (e₂ j)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.Support2 sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z₁ : ∀ i, SampleDomain → ResidueVector w.D (q₁ i)) (hZOneCondition : ∀ i ∈ s₁, Uniform2 (Z₁ i))
    (Z₂ : ∀ j, SampleDomain → ResidueVector w.D (q₂ j)) (hNondeg30 : ∀ j ∈ s₂, Uniform2 (Z₂ j)) (V : ν → SampleDomain → 𝓞 L)
    (hV₁ : ∀ i ∈ s₁, V (e₁ i).1 = w.galoisIntegerLift 1 (Z₁ i)) (hV₂ : ∀ j ∈ s₂, V (e₂ j).1 = w.galoisIntegerLift 1 (Z₂ j))
    (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (hOneLeE4 : 3600 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (hLogRatioLeT : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.supportedSet * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G) :
    w.IsGoodCombinedPoint sc a V ((coneSum s₁ fun i => (J₁ i).Y (Z₁ i)) ⊞₂ coneSum s₂ fun j => (J₂ j).Y (Z₂ j)) := by
  rename_i unusedInst _ _
  clear unusedInst
  classical
  have hT := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hc1 : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD.trans hdc
  have hc0 : 0 ≤ w.supportedSet := by linarith
  have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPos : (0 : ℝ) < N := by linarith
  have hGZeroPos : (0 : ℝ) < G₀ := by linarith
  have hs₁ : s₁.card ≤ N := le_trans (Nat.le_add_right _ _) hs
  have hs₂ : s₂.card ≤ N := le_trans (Nat.le_add_left _ _) hs
  obtain ⟨K, hKDef⟩ : ∃ K : ℝ, K = w.supportedSet * (N : ℝ) ^ 2 * sc.T * G₀ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKDef]; positivity
  have hOneLeNT : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le hOneLeN (by linarith)
  have hNGLeK : (N : ℝ) * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 * sc.T :=
      calc (N : ℝ) = N * 1 := (mul_one _).symm
        _ ≤ N * (N * sc.T) := mul_le_mul_of_nonneg_left hOneLeNT hNPos.le
        _ = N ^ 2 * sc.T := by ring
    have h2 : (N : ℝ) ^ 2 * sc.T ≤ w.supportedSet * (N ^ 2 * sc.T) := le_mul_of_one_le_left (by positivity) hc1
    calc (N : ℝ) * G₀ ≤ (N ^ 2 * sc.T) * G₀ := mul_le_mul_of_nonneg_right h1 hGZeroPos.le
      _ ≤ (w.supportedSet * (N ^ 2 * sc.T)) * G₀ := mul_le_mul_of_nonneg_right h2 hGZeroPos.le
      _ = K := by rw [hKDef]; ring
  have hHundredK : 100 * K ≤ sc.G := by
    obtain ⟨Y, hYDef⟩ : ∃ Y : ℝ, Y = w.supportedSet * ((N : ℝ) + 2) ^ 2 * sc.T := ⟨_, rfl⟩
    have hOneLeY : 1 ≤ Y := by
      rw [hYDef]
      have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 h1) (by linarith)
    have hKLeYG : K ≤ Y * G₀ := by
      rw [hKDef, hYDef]
      have h1 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : w.supportedSet * (N : ℝ) ^ 2 * sc.T ≤ w.supportedSet * ((N : ℝ) + 2) ^ 2 * sc.T := by gcongr
      exact mul_le_mul_of_nonneg_right h2 hGZeroPos.le
    have e2 : (50 * w.supportedSet * ((N : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ = 2500 * Y ^ 2 * G₀ := by rw [hYDef]; ring
    rw [e2] at hG
    have hYLeSq : Y ≤ Y ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hOneLeY
    have h3 := mul_le_mul_of_nonneg_right hYLeSq hGZeroPos.le
    have h4 : 0 ≤ Y * G₀ := by positivity
    linarith
  have hFiftyLe : 50 * w.supportedSet * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    have e : 50 * w.supportedSet * (N : ℝ) ^ 2 * sc.T * G₀ = 50 * K := by rw [hKDef]; ring
    rw [e]; linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have heZeroLeMul : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le hOneLeN
  have heZeroLeOne : e₀ ≤ 1 := by linarith
  obtain ⟨S, hSEq2⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSEq2]; positivity
  have hSLeThreeNG : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [hSEq2]
    linarith
  have hS1 : 3 ≤ S := by
    have h := mul_le_mul hOneLeN (by linarith : (3 : ℝ) ≤ G₀ + 2) (by norm_num) hNPos.le
    rw [hSEq2]; linarith
  have hRatioLeSixNG : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀]; linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hLogNLeT : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log hNPos hN'
        _ = sc.T := Real.log_exp _
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos hRatioLeSixNG
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) hNPos).ne' (div_pos hGZeroPos he₀).ne',
            Real.log_mul (by norm_num) hNPos.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨boxInput, hBoxDef⟩ : ∃ boxInput : ℝ, boxInput = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hBoxDef] at hLogNonneg hL
  obtain ⟨heightBound, hHeightBoundEq⟩ : ∃ heightBound : ℝ, heightBound = N * G₀ + w.supportedSet * N * S * boxInput := ⟨_, rfl⟩
  have hSLBound : S * boxInput ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul hSLeThreeNG hL hLogNonneg (by positivity)
  have hProdNonneg : 0 ≤ w.supportedSet * N * (S * boxInput) := mul_nonneg (by positivity) (mul_nonneg hS0 hLogNonneg)
  have hHeightBoundNonneg : 0 ≤ heightBound := by
    rw [hHeightBoundEq]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have e : w.supportedSet * N * S * boxInput = w.supportedSet * N * (S * boxInput) := by ring
    linarith
  have hHeightLe : heightBound ≤ 10 * K := by
    have h1 : w.supportedSet * (N : ℝ) * (S * boxInput) ≤ w.supportedSet * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left hSLBound (by positivity)
    have h5 : w.supportedSet * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * K := by rw [hKDef]; ring
    have h6 : w.supportedSet * N * S * boxInput = w.supportedSet * N * (S * boxInput) := by ring
    rw [hHeightBoundEq, h6]
    linarith
  have hGNonneg : 0 ≤ sc.G := by linarith
  have hHeightLeG : heightBound ≤ sc.G := by linarith
  have hSLeG : S ≤ sc.G := by linarith
  have hNLeG : (N : ℝ) ≤ sc.G := by
    have h := le_mul_of_one_le_right hNPos.le hG₀
    linarith
  have hConstLeK : w.supportedSet ≤ K := by
    have h1 : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeN) (by linarith)) hG₀
    have e : K = w.supportedSet * (N ^ 2 * sc.T * G₀) := by rw [hKDef]; ring
    rw [e]; exact le_mul_of_one_le_right hc0 h1
  have hCardDLeG : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have hHeightRatioBound : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.supportedSet * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    rw [← hBoxDef, ← hHeightBoundEq]
    refine div_cube_le_lambda sc (by positivity) ?_
    have hNCubeLeGCube : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) hNLeG 3
    have hSNCubeLe : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul hSLeG hNCubeLeGCube (by positivity) hGNonneg
    have hTripleLe : S * N ^ 3 * heightBound ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul hSNCubeLe hHeightLeG hHeightBoundNonneg (by positivity)
    have hX : (Fintype.card w.D : ℝ) * (S * N ^ 3 * heightBound) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul hCardDLeG hTripleLe (by positivity) hGNonneg
    have hGPowNonneg2 : 0 ≤ sc.G ^ 6 := by positivity
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * heightBound) = 8 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * heightBound)) := by
      ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) = sc.G ^ 6 := by ring
    rw [e1]; rw [e2] at hX
    linarith
  obtain ⟨combinerOne, hCombinerOne⟩ := w.weighted_box_sum_path_approx s₁ hs₁ hN (fun i => (J₁ i).Y (Z₁ i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J₁ i).outputNode _ (hZOneCondition i hi)).mean2) (fun i hi => (J₁ i).approx _ (hZOneCondition i hi)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ heZeroLeOne (by positivity) hSEq2 hHeightRatioBound
  obtain ⟨combinerTwo, hCombinerTwo⟩ := w.weighted_box_sum_path_approx s₂ hs₂ hN (fun j => (J₂ j).Y (Z₂ j)) (fun _ => 1) sc.ω hω
    (fun j hj => ((J₂ j).outputNode _ (hNondeg30 j hj)).mean2) (fun j hj => (J₂ j).approx _ (hNondeg30 j hj)) (fun _ _ => le_rfl)
    hG₀ (by linarith) he₀ heZeroLeOne (by positivity) hSEq2 hHeightRatioBound
  simp only [one_smul] at combinerOne hCombinerOne combinerTwo hCombinerTwo
  rw [← hBoxDef, ← hHeightBoundEq] at combinerOne combinerTwo
  have hm₁ := w.firstMoment_boxSum_eq_zero s₁ _ fun i hi => ((J₁ i).outputNode _ (hZOneCondition i hi)).mean2
  have hm₂ := w.firstMoment_boxSum_eq_zero s₂ _ fun j hj => ((J₂ j).outputNode _ (hNondeg30 j hj)).mean2
  set x₁ := coneSum s₁ fun i => (J₁ i).Y (Z₁ i) with hx₁
  set x₂ := coneSum s₂ fun j => (J₂ j).Y (Z₂ j) with hx₂
  have hScaleLeOne : 20 * (N : ℝ) * e₀ ≤ 1 := by linarith
  have hScalePos : 0 < 20 * (N : ℝ) * e₀ := by positivity
  obtain ⟨weightedMax, hWeightedMaxDef⟩ : ∃ weightedMax : ℝ, weightedMax = 2 * (2 * S + 2) := ⟨_, rfl⟩
  have hOneLeNG : (1 : ℝ) ≤ N * G₀ := one_le_mul_of_one_le_of_one_le hOneLeN hG₀
  have hWMaxLe : weightedMax ≤ 16 * (N * G₀) := by rw [hWeightedMaxDef]; linarith
  have hWMaxPos : 0 < weightedMax := by rw [hWeightedMaxDef]; linarith
  obtain ⟨logRatio, hLogRatioDef⟩ : ∃ logRatio : ℝ, logRatio = Real.log (2 * weightedMax / (20 * N * e₀)) := ⟨_, rfl⟩
  have hLogRatioNonneg : 0 ≤ logRatio := by
    rw [hLogRatioDef]
    exact Real.log_nonneg (by rw [le_div_iff₀ hScalePos]; linarith)
  have hLogRatioLe : logRatio ≤ 2 * sc.T := by
    have hArgLe : 2 * weightedMax / (20 * N * e₀) ≤ 2 * (G₀ / e₀) := by
      rw [div_le_iff₀ hScalePos]
      have e : 2 * (G₀ / e₀) * (20 * N * e₀) = 40 * (N * G₀) := by field_simp; ring
      rw [e]; linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl : Real.log (2 * weightedMax / (20 * N * e₀)) ≤ Real.log (2 * (G₀ / e₀)) :=
      Real.log_le_log (by positivity) hArgLe
    rw [Real.log_mul (by norm_num) (div_pos hGZeroPos he₀).ne'] at hl
    rw [hLogRatioDef]; linarith
  obtain ⟨combinedHeight, hCombinedDef⟩ : ∃ combinedHeight : ℝ, combinedHeight = 2 * heightBound + w.supportedSet * 2 * weightedMax * logRatio := ⟨_, rfl⟩
  have hConstNTGLeK : w.supportedSet * N * sc.T * G₀ ≤ K := by
    have h1 : (N : ℝ) ≤ N ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hNPos.le hOneLeN
    rw [hKDef]
    have h2 : w.supportedSet * N * sc.T * G₀ = (N : ℝ) * (w.supportedSet * sc.T * G₀) := by ring
    have h3 : w.supportedSet * (N : ℝ) ^ 2 * sc.T * G₀ = (N : ℝ) ^ 2 * (w.supportedSet * sc.T * G₀) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hCombinedNonneg : 0 ≤ combinedHeight := by rw [hCombinedDef]; positivity
  have hCombinedLeG : combinedHeight ≤ sc.G := by
    have h1 : w.supportedSet * 2 * weightedMax * logRatio ≤ w.supportedSet * 2 * (16 * (N * G₀)) * (2 * sc.T) := by
      have hConstTwoNonneg : 0 ≤ w.supportedSet * 2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hWMaxLe hConstTwoNonneg) hLogRatioLe hLogRatioNonneg (by positivity)
    have e : w.supportedSet * 2 * (16 * (N * G₀)) * (2 * sc.T) = 64 * (w.supportedSet * N * sc.T * G₀) := by ring
    rw [hCombinedDef]; linarith
  have hTwoWMaxLeG : 2 * weightedMax ≤ sc.G := by linarith
  have hCardBound : (Fintype.card w.D : ℝ) * (8 * weightedMax * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * heightBound +
      w.supportedSet * ((2 : ℕ) : ℝ) * weightedMax * Real.log (2 * weightedMax / (20 * N * e₀)))) / (sc.e / 6) ^ 3 ≤ sc.ω.Λ := by
    push_cast
    rw [← hLogRatioDef, ← hCombinedDef]
    refine div_cube_le_lambda sc (by positivity) ?_
    have hSB : weightedMax * combinedHeight ≤ sc.G * sc.G := mul_le_mul (by linarith) hCombinedLeG hCombinedNonneg hGNonneg
    have hX : (Fintype.card w.D : ℝ) * (weightedMax * combinedHeight) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul hCardDLeG hSB (by positivity) hGNonneg
    have hGCubeLe : sc.G * (sc.G * sc.G) ≤ sc.G ^ 6 := by
      have h1 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
      have e : sc.G ^ 6 = sc.G ^ 3 * sc.G ^ 3 := by ring
      rw [e, show sc.G * (sc.G * sc.G) = sc.G ^ 3 by ring]
      exact le_mul_of_one_le_right (by positivity) h1
    have e1 : (Fintype.card w.D : ℝ) * (8 * weightedMax * 2 ^ 3 * combinedHeight) = 64 * ((Fintype.card w.D : ℝ) * (weightedMax * combinedHeight)) := by ring
    rw [e1]
    have hGPowNonneg2 : 0 ≤ sc.G ^ 6 := by positivity
    linarith
  have hWMaxEq : weightedMax = ((2 : ℕ) : ℝ) * (2 * S + 2) := by rw [hWeightedMaxDef]; norm_num
  obtain ⟨pairCombiner, hPairCombiner⟩ := w.weighted_box_sum_path_approx (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num)
    ![x₁, x₂] (fun _ => 1) sc.ω hω (R₀ := 2 * S) (B₀ := heightBound) (e₀ := 20 * N * e₀) (e₁ := sc.e / 6)
    (fun k _ => by fin_cases k; exacts [hm₁, hm₂]) (fun k _ => by fin_cases k; exacts [combinerOne, combinerTwo])
    (fun _ _ => le_rfl) (by linarith) hHeightBoundNonneg hScalePos hScaleLeOne (by positivity) hWMaxEq hCardBound
  simp only [one_smul] at pairCombiner hPairCombiner
  have hBoxSumPair : (coneSum Finset.univ fun k : Fin 2 => ![x₁, x₂] k) = x₁ ⊞₂ x₂ := by
    rw [DigitPartitions.finsetBoxSum_split_pair]; rfl
  rw [hBoxSumPair] at pairCombiner
  refine ⟨?_, Setup2.PathApproximation.mono w pairCombiner hTwoWMaxLeG (by push_cast; rw [← hLogRatioDef]; linarith) (by push_cast; linarith), ?_⟩
  · have h := w.firstMoment_boxSum_eq_zero (Finset.univ : Finset (Fin 2)) ![x₁, x₂]
      (fun k _ => by fin_cases k; exacts [hm₁, hm₂])
    rwa [hBoxSumPair] at h
  have hSumOne := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := sc.ω) s₁ (fun _ => ε₀)
    (fun i P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (fun o => lift2 (w.galoisConjugateBasis (e₁ i).2) (Z₁ i o)) →
      dist (w.reduce2 P ((J₁ i).Y (Z₁ i))) (w.toBase5.cone2 P sc.n (a (e₁ i)) E) ≤ e₀)
    fun i hi => (J₁ i).names (Z₁ i) (hZOneCondition i hi)
  have hSumTwo := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := sc.ω) s₂ (fun _ => ε₀)
    (fun j P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (fun o => lift2 (w.galoisConjugateBasis (e₂ j).2) (Z₂ j o)) →
      dist (w.reduce2 P ((J₂ j).Y (Z₂ j))) (w.toBase5.cone2 P sc.n (a (e₂ j)) E) ≤ e₀)
    fun j hj => (J₂ j).names (Z₂ j) (hNondeg30 j hj)
  simp only [Finset.sum_const, nsmul_eq_mul] at hSumOne hSumTwo
  have hc₁ : (s₁.card : ℝ) * ε₀ + (s₂.card : ℝ) * ε₀ ≤ N * ε₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hε₀
  have hErrSum : ((s₁.card : ℝ) * ε₀ + s₂.card * ε₀) + ((sc.e / 6 + sc.e / 6) + sc.e / 6) ≤ 1 / 10 := by
    linarith only [hc₁, hε]
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hSumOne hSumTwo)
    (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hCombinerOne hCombinerTwo) hPairCombiner)) hErrSum ?_
  rintro P _ ⟨⟨hn₁, hn₂⟩, ⟨hp₁, hp₂⟩, hp⟩ E hE
  have hENondeg : ∀ i, Uniform2 (E i) := fun i => ZeroEstimates.nondegenerate_apply_of_nondegenerate2 hE.1 i
  have hMismatchOne : ∀ i ∈ s₁, prob (fun o => E (e₁ i) o ≠ w.primePowerReduction P sc.n (lift2 (w.galoisConjugateBasis (e₁ i).2) (Z₁ i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e₁ i).1 (e₁ i).2
    rw [hV₁ i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.primePowerReduction P sc.n) (w.galoisIntegerLift_eq_smul (e₁ i).2 (Z₁ i) o)
  have hMismatchTwo : ∀ j ∈ s₂, prob (fun o => E (e₂ j) o ≠ w.primePowerReduction P sc.n (lift2 (w.galoisConjugateBasis (e₂ j).2) (Z₂ j o))) ≤ sc.τ := by
    intro j hj
    have h1 := hE.2 (e₂ j).1 (e₂ j).2
    rw [hV₂ j hj] at h1
    convert h1 using 4 with o
    exact congrArg (w.primePowerReduction P sc.n) (w.galoisIntegerLift_eq_smul (e₂ j).2 (Z₂ j) o)
  let a₁ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ i ∈ s₁, e₁ i = α then a α else 0
  let a₂ : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun α => if ∃ j ∈ s₂, e₂ j = α then a α else 0
  have ha₁ : ∀ α, IsDecreasingProfile sc.n (a₁ α) := fun α => by
    by_cases h : ∃ i ∈ s₁, e₁ i = α
    · rw [show a₁ α = a α from if_pos h]; exact ha α
    · rw [show a₁ α = 0 from if_neg h]; exact ZeroEstimates.Cone.Threshold.isDecreasingProfile_zero sc.n
  have ha₂ : ∀ α, IsDecreasingProfile sc.n (a₂ α) := fun α => by
    by_cases h : ∃ j ∈ s₂, e₂ j = α
    · rw [show a₂ α = a α from if_pos h]; exact ha α
    · rw [show a₂ α = 0 from if_neg h]; exact ZeroEstimates.Cone.Threshold.isDecreasingProfile_zero sc.n
  have hsplit : a = a₁ + a₂ := by
    funext α
    rw [Pi.add_apply]
    by_cases h1 : ∃ i ∈ s₁, e₁ i = α
    · have h2 : ¬ ∃ j ∈ s₂, e₂ j = α := by
        rintro ⟨j, hj, hj'⟩
        obtain ⟨i, hi, hi'⟩ := h1
        exact hDisjointIdx i hi j hj (hi'.trans hj'.symm)
      rw [show a₁ α = a α from if_pos h1, show a₂ α = 0 from if_neg h2, add_zero]
    · rw [show a₁ α = 0 from if_neg h1, zero_add]
      by_cases h2 : ∃ j ∈ s₂, e₂ j = α
      · rw [show a₂ α = a α from if_pos h2]
      · rw [show a₂ α = 0 from if_neg h2]
        exact ha0 α (fun i hi h => h1 ⟨i, hi, h⟩) (fun j hj h => h2 ⟨j, hj, h⟩)
  have hBoxSumEq : (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i)) =
      (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a₁ i) (E i)) ⊞₂
        coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a₂ i) (E i) := by
    by_cases h7 : 7 ≤ (P : ℕ)
    · have h := ZeroEstimates.Setup2.dimScaleRel w.toBase5 P h7 ha₁ ha₂ hE.1
      rw [hsplit]; exact h
    · have hz : ∀ b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0,
          (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (b i) (E i)) = 0 := fun b =>
        DigitPartitions.finsetBoxSum_eq_zero fun i _ => by simp [ZeroEstimates.Setup2.cone2, h7]
      rw [hz, hz, hz, box_zero]
  have hT₁ : (coneSum s₁ fun i => w.toBase5.cone2 P sc.n (a (e₁ i)) (E (e₁ i))) =
      coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a₁ i) (E i) :=
    (DigitPartitions.finsetBoxSum_congr fun i hi => by rw [show a₁ (e₁ i) = a (e₁ i) from if_pos ⟨i, hi, rfl⟩]).trans
      (w.boxSum_cone_reindex_eq_univ P sc.n a₁ ha₁ E hE.1 s₁ e₁ he₁ fun α hα =>
        if_neg (by rintro ⟨i, hi, h⟩; exact hα i hi h))
  have hT₂ : (coneSum s₂ fun j => w.toBase5.cone2 P sc.n (a (e₂ j)) (E (e₂ j))) =
      coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a₂ i) (E i) :=
    (DigitPartitions.finsetBoxSum_congr fun j hj => by rw [show a₂ (e₂ j) = a (e₂ j) from if_pos ⟨j, hj, rfl⟩]).trans
      (w.boxSum_cone_reindex_eq_univ P sc.n a₂ ha₂ E hE.1 s₂ e₂ he₂ fun α hα =>
        if_neg (by rintro ⟨j, hj, h⟩; exact hα j hj h))
  set T₁ := coneSum s₁ fun i => w.toBase5.cone2 P sc.n (a (e₁ i)) (E (e₁ i)) with hT1Def
  set T₂ := coneSum s₂ fun j => w.toBase5.cone2 P sc.n (a (e₂ j)) (E (e₂ j)) with hT2Def
  have hfin : (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i)) = T₁ ⊞₂ T₂ := by
    rw [hBoxSumEq, ← hT₁, ← hT₂]
  have hd₁ : dist (w.reduce2 P x₁) T₁ ≤ 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by
    calc dist (w.reduce2 P x₁) T₁ ≤ dist (w.reduce2 P x₁) (coneSum s₁ fun i => w.reduce2 P ((J₁ i).Y (Z₁ i))) +
          dist (coneSum s₁ fun i => w.reduce2 P ((J₁ i).Y (Z₁ i))) T₁ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ i ∈ s₁, dist (w.reduce2 P ((J₁ i).Y (Z₁ i))) (w.toBase5.cone2 P sc.n (a (e₁ i)) (E (e₁ i))) :=
        add_le_add hp₁ (dist_finset_box_sum_le_sum_dist _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ i ∈ s₁, e₀ := by
        gcongr with i hi
        exact hn₁ i hi (E (e₁ i)) ⟨hENondeg (e₁ i), hMismatchOne i hi⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₁.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hd₂ : dist (w.reduce2 P x₂) T₂ ≤ 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by
    calc dist (w.reduce2 P x₂) T₂ ≤ dist (w.reduce2 P x₂) (coneSum s₂ fun j => w.reduce2 P ((J₂ j).Y (Z₂ j))) +
          dist (coneSum s₂ fun j => w.reduce2 P ((J₂ j).Y (Z₂ j))) T₂ := dist_triangle _ _ _
      _ ≤ (20 * N * e₀ + sc.e / 6) +
          ∑ j ∈ s₂, dist (w.reduce2 P ((J₂ j).Y (Z₂ j))) (w.toBase5.cone2 P sc.n (a (e₂ j)) (E (e₂ j))) :=
        add_le_add hp₂ (dist_finset_box_sum_le_sum_dist _ _ _)
      _ ≤ (20 * N * e₀ + sc.e / 6) + ∑ j ∈ s₂, e₀ := by
        gcongr with j hj
        exact hn₂ j hj (E (e₂ j)) ⟨hENondeg (e₂ j), hMismatchTwo j hj⟩
      _ = 20 * N * e₀ + sc.e / 6 + s₂.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hDistDecomp : dist (w.reduce2 P (x₁ ⊞₂ x₂)) (w.reduce2 P x₁ ⊞₂ w.reduce2 P x₂) ≤ 20 * 2 * (20 * N * e₀) + sc.e / 6 := by
    have h := hp
    rw [hBoxSumPair, DigitPartitions.finsetBoxSum_split_pair] at h
    push_cast at h
    exact h
  have hcard : (s₁.card : ℝ) * e₀ + s₂.card * e₀ ≤ N * e₀ := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) he₀.le
  have h3 := dist_box_eq_of_compatible (w.reduce2 P x₁) (w.reduce2 P x₂) T₁ T₂
  have h4 := dist_triangle (w.reduce2 P (x₁ ⊞₂ x₂)) (w.reduce2 P x₁ ⊞₂ w.reduce2 P x₂) (T₁ ⊞₂ T₂)
  have h5 : dist (w.reduce2 P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) ≤ sc.e := by
    linarith only [hDistDecomp, hd₁, hd₂, h3, h4, hcard, hOneLeE4, hNe]
  calc _ = dist (w.reduce2 P (x₁ ⊞₂ x₂)) (T₁ ⊞₂ T₂) := congrArg (dist (w.reduce2 P (x₁ ⊞₂ x₂))) hfin
    _ ≤ sc.e := h5

end ZeroEstimates.Field.Quantitative2.GoodPointAssembly2
