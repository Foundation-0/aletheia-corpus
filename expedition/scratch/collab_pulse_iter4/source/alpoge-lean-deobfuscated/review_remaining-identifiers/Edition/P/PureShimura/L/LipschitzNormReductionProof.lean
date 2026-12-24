/- Reading edition
Combines model dimension formulas, numerical domain bounds and local chart existence to
prove the explicit Lipschitz weighted norm statement.
-/

import P.PureShimura.H.HolomorphicMatrixEntriesAndChartVolume
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.N.NumericalDomainAndReductionBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open MeasureTheory Metric
set_option maxHeartbeats 1000000 in
theorem lipschitz_norm_reduction_holds : LipschitzNormReduction := by
  intro hCastEq hBounds hExtra n
  obtain ⟨c₀, hc₀, hN⟩ := hBounds n
  obtain ⟨c₁, hc₁, hC⟩ := hExtra n
  refine ⟨c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1, ?_⟩
  intro D hDSpec t k f r hRA hTArg hf hk hr hBounded x hx y hy hClose
  have hCastSum : ((c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1 : ℕ) : ℝ) = (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by push_cast; ring
  rw [hCastSum]
  have hyX : y ∈ D.X := hy.1
  have hxX : x ∈ D.X := hx.1
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc1One : (1 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have hc0One : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
  have h3 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
  have hnx : norm2 D k f x ≤ 1 := hBounded x hx
  have hny : norm2 D k f y ≤ 1 := hBounded y hy
  have hWeightNonnegX : 0 ≤ norm2 D k f x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hWeightNonnegY : 0 ≤ norm2 D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  by_cases hOneLeMul3 : 1 ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r
  · exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  push Not at hOneLeMul3
  have hOneLeConst : (1 : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
    have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    linarith
  have hOneLeConstK : (1 : ℝ) ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k := one_le_mul_of_one_le_of_one_le hOneLeConst hkOne
  have hr1 : r < 1 := by
    calc r = 1 * r := (one_mul r).symm
      _ ≤ (((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k) * r := mul_le_mul_of_nonneg_right hOneLeConstK hr
      _ < 1 := hOneLeMul3
  have hc1krLt : (c₁ : ℝ) * k * r < 1 := by
    have hc1LeConst : (c₁ : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
      have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
      have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
      linarith
    calc (c₁ : ℝ) * k * r ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1LeConst hkPos.le) hr
      _ < 1 := hOneLeMul3
  have hSqLe : r ^ 2 ≤ k * r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ ≤ k * r := mul_le_mul_of_nonneg_right hkOne hr
  have hrr1 : r ^ 2 ≤ r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ = r := one_mul r
  have hInv : IsAdmissible14 D t y := ⟨hRA, hTArg, hy.2, hyX⟩
  obtain ⟨d, -, -, β, χ, hch⟩ := hC D hDSpec t y hInv
  have hDistLe : domainSeparation D y x ≤ r ^ 2 := hClose.2
  have hDistNonneg2 : 0 ≤ domainSeparation D y x := domainPair_nonneg D hyX _
  have hsym : domainSeparation D y x = domainSeparation D x y := ((hCastEq D y hyX).2.2.1 x hxX).2.2.1
  have hc1DistLt : (c₁ : ℝ) * domainSeparation D y x < 1 := by
    have e1 : (c₁ : ℝ) * domainSeparation D y x ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left hDistLe (by positivity)
    have e2 := mul_le_mul_of_nonneg_left hSqLe (by positivity : (0 : ℝ) ≤ c₁)
    linarith
  obtain ⟨a₀, ha₀, hxa⟩ := hch.jet_block_map_eq_top.2 x hx hc1DistLt
  have hChiZero : χ 0 = y := hch.jet_block_map_eq_top.1
  have hZeroMem : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) 1 := mem_ball_self one_pos
  have hPtZero := hch.pt 0 hZeroMem
  have hPtA0 := hch.pt a₀ ha₀
  have hA0SqLe : ‖a₀‖ ^ 2 ≤ c₁ * domainSeparation D x y := by
    have := ((hPtA0.2.2) 0 hZeroMem).1
    rwa [sub_zero, hxa, hChiZero] at this
  have hA0Le : ‖a₀‖ ≤ c₁ * r := by
    have h2 : ‖a₀‖ ^ 2 ≤ ((c₁ : ℝ) * r) ^ 2 := by
      rw [← hsym] at hA0SqLe
      calc ‖a₀‖ ^ 2 ≤ c₁ * domainSeparation D y x := hA0SqLe
        _ ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left hDistLe (by positivity)
        _ = 1 * (c₁ * r ^ 2) := (one_mul _).symm
        _ ≤ c₁ * (c₁ * r ^ 2) := mul_le_mul_of_nonneg_right hc1One (by positivity)
        _ = ((c₁ : ℝ) * r) ^ 2 := by ring
    calc ‖a₀‖ = √(‖a₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(((c₁ : ℝ) * r) ^ 2) := Real.sqrt_le_sqrt h2
      _ = c₁ * r := Real.sqrt_sq (by positivity)
  have hNonvanish : ∀ x' ∈ D.X, D.idx5 (tensor2 D y) x' ≠ 0 := fun x' hx' => ((hCastEq D y hyX).2.2.1 x' hx').2.1
  have hg : 0 < EntrywiseAnalyticAt.blockMinGram D y := by
    show 0 < ‖D.idx5 (tensor2 D y) y‖
    exact norm_pos_iff.2 (hNonvanish y hyX)
  obtain ⟨φ, hPhiDiff, hφ⟩ := ((hCastEq D y hyX).1 f).1 hf
  obtain ⟨ψ, hPsiDiff, hψ⟩ := ((hCastEq D y hyX).1 (fun x' => D.idx5 (tensor2 D y) x')).1 (isHolomorphic_matrixPointMap D (tensor2 D y))
  set s : ℂ := ((√(EntrywiseAnalyticAt.blockMinGram D y ^ k) : ℝ) : ℂ) with hs
  set F : (Fin d → ℂ) → ℂ := fun b => φ (β b) * ψ (β b) ^ k / s with hFDef
  have hFEq : ∀ b ∈ ball (0 : Fin d → ℂ) 1, F b = f (χ b) * D.idx5 (tensor2 D y) (χ b) ^ k / s := by
    intro b hb
    have hpb := hch.pt b hb
    have hChiMem3 : χ b ∈ D.X := hpb.1.1
    rw [hFDef]
    simp only
    rw [← hpb.2.1, ← hφ _ hChiMem3, ← hψ _ hChiMem3]
  have hmaps : Set.MapsTo β (ball 0 1) (D.co y '' D.X) := fun b hb => ⟨χ b, (hch.pt b hb).1.1, (hch.pt b hb).2.1⟩
  have hFDiff : DifferentiableOn ℂ F (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun b => φ (β b)) (ball 0 1) := hPhiDiff.comp β.differentiable.differentiableOn hmaps
    have h2 : DifferentiableOn ℂ (fun b => ψ (β b)) (ball 0 1) := hPsiDiff.comp β.differentiable.differentiableOn hmaps
    have h3 : DifferentiableOn ℂ (fun b => φ (β b) * ψ (β b) ^ k) (ball 0 1) := h1.mul (h2.pow k)
    rw [hFDef]
    simp only [div_eq_mul_inv]
    exact h3.mul_const s⁻¹
  have hFormulaOnBall : ∀ b ∈ ball (0 : Fin d → ℂ) 1, norm2 D k f (χ b) = ‖F b‖ * √(rho2 D (χ b) y ^ k) := by
    intro b hb
    rw [hFEq b hb]
    exact normalized_norm_eq D k f (χ b) y (hNonvanish _ (hch.pt b hb).1.1) hg
  have hInvKLeOne : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkPos]; exact hkOne
  have hInvKPos : (0 : ℝ) < 1 / k := by positivity
  have hNormBoundSmallBall : ∀ b ∈ ball (0 : Fin d → ℂ) (1 / k), ‖F b‖ ≤ 3 ^ c₀ := by
    intro b hb
    have hb1 : b ∈ ball (0 : Fin d → ℂ) 1 := ball_subset_ball hInvKLeOne hb
    have hpb := hch.pt b hb1
    have hChiMem3 : χ b ∈ D.X := hpb.1.1
    have hnb : norm2 D k f (χ b) ≤ 1 := hBounded _ hpb.1
    have hNormLtInvK : ‖b‖ < 1 / k := by rwa [mem_ball, dist_zero_right] at hb
    have hDistLeInvK : domainSeparation D y (χ b) ≤ 1 / k := by
      have h := (hPtZero.2.2 b hb1).2
      rw [hChiZero, zero_sub, norm_neg] at h
      have hNormLeOne : ‖b‖ ≤ 1 := le_trans hNormLtInvK.le hInvKLeOne
      calc domainSeparation D y (χ b) ≤ ‖b‖ ^ 2 := h
        _ = ‖b‖ * ‖b‖ := sq _
        _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left hNormLeOne (norm_nonneg _)
        _ = ‖b‖ := mul_one _
        _ ≤ 1 / k := hNormLtInvK.le
    have hDistNonneg : 0 ≤ domainSeparation D y (χ b) := domainPair_nonneg D hyX _
    obtain ⟨hRhoPos, -, hRhoSpec12, -⟩ := hN D hDSpec (χ b) hChiMem3 y hyX
    have hk' : 1 ≤ rho2 D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (rho2 D (χ b) y * (1 + domainSeparation D y (χ b)) ^ c₀) ^ k := one_le_pow₀ hRhoSpec12
        _ = rho2 D (χ b) y ^ k * (1 + domainSeparation D y (χ b)) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
        _ ≤ rho2 D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by gcongr
    have hE := one_add_inv_pow_le_three_pow c₀ k hk
    rw [hFormulaOnBall b hb1] at hnb
    have hRhoPowPos : 0 < rho2 D (χ b) y ^ k := pow_pos hRhoPos k
    have hsq : ‖F b‖ ^ 2 * rho2 D (χ b) y ^ k ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (by positivity) hnb
      rwa [mul_pow, Real.sq_sqrt hRhoPowPos.le] at h
    have hBasePowNonneg : (0 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hk' (sq_nonneg ‖F b‖)
    have e2 := mul_le_mul_of_nonneg_right hsq hBasePowNonneg
    have hThreePowLeSq : (3 : ℝ) ^ c₀ ≤ (3 ^ c₀ : ℝ) ^ 2 := le_self_pow₀ h3 two_ne_zero
    have hNormSqLe : ‖F b‖ ^ 2 ≤ (3 ^ c₀ : ℝ) ^ 2 := by linarith
    calc ‖F b‖ = √(‖F b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((3 ^ c₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt hNormSqLe
      _ = 3 ^ c₀ := Real.sqrt_sq (by positivity)
  have hFDiffOn : DifferentiableOn ℂ F (ball 0 (1 / k)) := hFDiff.mono (ball_subset_ball hInvKLeOne)
  have hFMapsTo : Set.MapsTo F (ball 0 (1 / k)) (closedBall (F 0) (2 * 3 ^ c₀)) := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) (1 / k) := mem_ball_self hInvKPos
    calc ‖F b - F 0‖ ≤ ‖F b‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 3 ^ c₀ + 3 ^ c₀ := add_le_add (hNormBoundSmallBall b hb) (hNormBoundSmallBall 0 h0)
      _ = 2 * 3 ^ c₀ := by ring
  have hA0Mem : a₀ ∈ ball (0 : Fin d → ℂ) (1 / k) := by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ hkPos]
    calc ‖a₀‖ * k ≤ c₁ * r * k := mul_le_mul_of_nonneg_right hA0Le hkPos.le
      _ = c₁ * k * r := by ring
      _ < 1 := hc1krLt
  have hDistLe2 := dist_le_div_mul_dist_of_mapsTo_ball hFDiffOn hFMapsTo hA0Mem
  rw [dist_zero_right, dist_eq_norm, div_div_eq_mul_div, div_one] at hDistLe2
  have hxv : norm2 D k f x = ‖F a₀‖ * √(rho2 D x y ^ k) := by rw [← hxa]; exact hFormulaOnBall a₀ ha₀
  have hRhoSelf : rho2 D y y = 1 := by
    show EntrywiseAnalyticAt.blockMinGram D y * EntrywiseAnalyticAt.blockMinGram D y / ‖D.idx5 (tensor2 D y) y‖ ^ 2 = 1
    have e : EntrywiseAnalyticAt.blockMinGram D y = ‖D.idx5 (tensor2 D y) y‖ := rfl
    rw [← e]; field_simp
  have hyv : norm2 D k f y = ‖F 0‖ := by
    rw [← hChiZero, hFormulaOnBall 0 hZeroMem, hChiZero, hRhoSelf, one_pow, Real.sqrt_one, mul_one]
  obtain ⟨hRhoPos, hRhoBound, hRhoSpec12, -⟩ := hN D hDSpec x hxX y hyX
  have hRhoLeOne : rho2 D x y ≤ 1 := by
    have : 0 ≤ domainSeparation D y x / c₀ := div_nonneg hDistNonneg2 (Nat.cast_nonneg _)
    calc rho2 D x y = rho2 D x y * 1 := (mul_one _).symm
      _ ≤ rho2 D x y * (1 + domainSeparation D y x / c₀) := mul_le_mul_of_nonneg_left (by linarith) hRhoPos.le
      _ ≤ 1 := hRhoBound
  set P := √(rho2 D x y ^ k) with hP
  have hu0 : 0 ≤ rho2 D x y ^ k := pow_nonneg hRhoPos.le k
  have hu1 : rho2 D x y ^ k ≤ 1 := pow_le_one₀ hRhoPos.le hRhoLeOne
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hP1 : P ≤ 1 := Real.sqrt_le_one.2 hu1
  have hRhoPowLe : rho2 D x y ^ k ≤ P := by
    have := Real.mul_self_sqrt hu0
    rw [← hP] at this
    calc rho2 D x y ^ k = P * P := this.symm
      _ ≤ P * 1 := mul_le_mul_of_nonneg_left hP1 hP0
      _ = P := mul_one P
  have hRhoPowLower : 1 / (1 + domainSeparation D y x) ^ (c₀ * k) ≤ rho2 D x y ^ k := by
    have h1 : (1 : ℝ) ≤ rho2 D x y ^ k * (1 + domainSeparation D y x) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (rho2 D x y * (1 + domainSeparation D y x) ^ c₀) ^ k := one_le_pow₀ hRhoSpec12
        _ = rho2 D x y ^ k * (1 + domainSeparation D y x) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
    rw [div_le_iff₀ (by positivity)]
    exact h1
  have hPowIneq := one_sub_mul_le_inv_pow (c₀ * k) hDistNonneg2
  push_cast at hPowIneq
  have h1P : 1 - P ≤ c₀ * k * r := by
    have : (c₀ : ℝ) * k * domainSeparation D y x ≤ c₀ * k * r := by
      have : domainSeparation D y x ≤ r := le_trans hDistLe hrr1
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hF0 : ‖F 0‖ ≤ 1 := by rw [← hyv]; exact hny
  have hNormF0Nonneg : 0 ≤ ‖F 0‖ := norm_nonneg _
  have hw := abs_norm_sub_norm_le (F a₀) (F 0)
  rw [abs_le] at hw
  rw [hxv, hyv]
  have hw0 : 0 ≤ ‖F a₀ - F 0‖ := norm_nonneg _
  have hfin : ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * c₁ * k * r := by
    calc ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * k * ‖a₀‖ := hDistLe2
      _ ≤ 2 * 3 ^ c₀ * k * (c₁ * r) := by gcongr
      _ = 2 * 3 ^ c₀ * c₁ * k * r := by ring
  have hKrNonneg : 0 ≤ (k : ℝ) * r := by positivity
  rw [abs_le]
  have hC1KrNonneg : (0 : ℝ) ≤ c₁ * (k * r) := mul_nonneg (Nat.cast_nonneg _) hKrNonneg
  have hC0KrNonneg : (0 : ℝ) ≤ c₀ * (k * r) := mul_nonneg (Nat.cast_nonneg _) hKrNonneg
  constructor
  · linarith [hC1KrNonneg, hC0KrNonneg, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ‖F 0‖) (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ + (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg hNormF0Nonneg (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]
  · linarith [hC1KrNonneg, hC0KrNonneg, mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ - (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg hNormF0Nonneg (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]
end PureShimura2.SubdataAndModularForms
