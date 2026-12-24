/- Reading edition
Derives metric estimates and rules for composing approximations under
renaming. Bounds arithmetic shear errors, transfers disjoint scales
and proves paired shear identities for layered chain power sums.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.I.InfiniteDepthScalingLawAssembly
import P.Arithmetic.W.WindowWeightEstimateAssembly
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination

theorem representation_metric_reduction : metricEstimatesReduction := by
  intro hMost hInitial hDistBound hLowerBoundAux hYStep A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.mu_nonneg
  have hKParam := hK.exceptionalPrimeBound_le_mu
  have hSqrtNonneg : 0 ≤ K.S.translateWitt := Real.sqrt_nonneg _
  have hQBound2 := hK.threshold_le_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.hundred_mul_pow_le_pow (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.one_le_lam_pow 59
    push_cast at h₁
    linarith
  have hWeightedSumLtCard : (c : ℝ) * K.μ + c' * K.μ + K.S.levelBounds3 < K.S.card := by
    refine hK.lt_card_of_le ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.levelBounds3 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hSumLeQPow : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num))
  have hLowY := (hYStep K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') hSumLeQPow)
  have hLowYPrime := (hYStep K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) hSumLeQPow)
  have hπ := hK.piBound2.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.WittRepresentable Z w d x f j m →
      K.S.IsWittRepresentation Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (hMost K.S).mono hx.2 le_rfl fun P hP hR => (hDistBound K.S P Z w d x f _ hP hR).controlled_approx_of_same_point x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := hLowerBoundAux K.S Z w a b y y' e e' _ _ _ hF hLowY hLowYPrime (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') hWeightedSumLtCard
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (hInitial K.S a b).2.2⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels

private theorem is_adapted_refl_zero2 {σ : Type} [Fintype σ] (Z : σ → IntegerObservable) : IsAdapted Z Z 0 := by
  simp [IsAdapted, PrimeCoordinates.prob]

private theorem loc_map_family {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IntegerObservable)
    (hDataZ : ∀ α, PrimeCoordinates.Loc (Z α)) (β : τ) : PrimeCoordinates.Loc (map_mem2 φ Z β) :=
  (PrimeCoordinates.Loc.stack hDataZ).comp fun v => φ v β

theorem single_step_contraction_reduction : singleStepContractionStatement2 := by
  intro X _ _ _ σ _ Z pt hDataZ
  obtain ⟨-, -, -, -, hFifthPiece, -, -, -, -, hTenthPiece, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
      hLocal4, hInput,
    -, -, -, -, -⟩ := E.InfiniteDepthScaling.infinite_depth_scaling_laws.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact is_adapted_refl_zero2 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : IsAdapted (renameFamily2 g (renameFamily2 g' Z)) (renameFamily2 g (map_mem2 φ' Z)) p' :=
        hTenthPiece _ _ _ g (fun α => (hDataZ α).rename2 g') (loc_map_family φ' Z hDataZ) hg'
      have h2 : IsAdapted (map_mem2 φ' (renameFamily2 g Z)) (map_mem2 φ' (map_mem2 φ Z)) p :=
        hFifthPiece (renameFamily2 g Z) (map_mem2 φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact hInput _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ hDelta ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • hDelta) hDelta ≤ dist (g • hDelta) (g • pt) + (dist (g • pt) pt + dist pt hDelta) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist hDelta pt + (dist (g • pt) pt + dist pt hDelta) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt hDelta := by rw [dist_comm hDelta pt]; linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

namespace ArithmeticShearEstimate

variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n}

theorem sqrt_shear_errors_le_third (hK : K.Admissible6) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.invLogPow 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.invLogPow 60 / 3 := by
  obtain ⟨hKGe2, -⟩ := hK.nodes
  obtain ⟨hRankLe8, hRankBound9, -, hKCondition⟩ := hK.hCardBound4
  have hQ := hK.hundred_le_Q
  have hQPowerBound := hK.prime_pow_real_pos 60
  have hQPowerLeK : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast hKGe2
  have hOneLeK17 : (1 : ℝ) ≤ K.k := (hK.one_le_lam_pow 122).trans hQPowerLeK
  have he := hK.errorBound_pos 60
  have hRhoNonneg9 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.invLogPow 60 ^ 2 := by
    have hSqrtSq := Real.sq_sqrt hRhoNonneg9
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.inv_sq_pos
  have hKAux14 := hK.eta_le_one
  have hThirdNonneg : 0 ≤ K.k * K.invLogPow 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨hThirdNonneg, ?_⟩, Real.sqrt_le_iff.2 ⟨hThirdNonneg, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.invLogPow 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have hLamEq : K.lam = (K.Q : ℝ) ^ 60 * K.invLogPow 60 := by
      rw [hK.Q_pow_mul_invLogPow (a := 60) (i := 0) (j := 60) rfl, ValueContext.Admissible6.invLogPow_zero]
    have hnk := hK.n_mul_kappa_le2
    rw [hLamEq] at hnk
    have hQPowerFactor : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have hScaledQLeSq : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have hLamSqNonneg : 0 ≤ ((K.Q : ℝ) ^ 60 * K.invLogPow 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.invLogPow 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.invLogPow 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.invLogPow 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.invLogPow 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.invLogPow 60 ^ 2 := by rw [hQPowerFactor]
        _ ≤ K.k * K.invLogPow 60 ^ 2 := by gcongr
    have hKNonneg : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.invLogPow 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.invLogPow 60 / 3) ^ 2 := by ring

theorem aux_le_mu (hK : K.Admissible6) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, hKRhoLeNat, -, -, -, -, -, hNodes⟩ := hK.nodes
  have hKRhoLe : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast hKRhoLeNat
  push_cast at hKRhoLe
  have hη := K.S.inv_sq_pos
  have hKAux14 := hK.eta_le_one
  have hD := hK.D_pos2
  have hLow3 := hK.low.2.2.1
  have hKParam := hK.levelBounds3.2.2
  have hHundredLeQPow : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.hundred_mul_pow_le_pow (i := 0) (j := 20) (by norm_num)
  have hRhoNonneg9 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.mu_nonneg
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hRankLe8, hRankBound9, -⟩ := hK.hCardBound4
      exact_mod_cast le_trans hRankBound9 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_Q_pow 45)) hRankLe8)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have hScaledRhoDLeEtaMu : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right hHundredLeQPow (mul_nonneg hRhoNonneg9 hD.le)).trans hKParam
  have hEtaMuLeMu : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ hKAux14
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have hIndexJ := hK.j_pos
      nlinarith
    nlinarith
  linarith

end ArithmeticShearEstimate

open ArithmeticShearEstimate in
theorem arithmetic_shear_estimate_reduction : muBoundReduction := by
  intro primeFilter _ hMoveAgreeOn fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc hPowNeZero hDegreeCutoff hinj hNLeMul hSubseq
    hrep hframe hMapEq
  obtain ⟨hfin, hSubseqCondition, hD3⟩ := hSubseq
  obtain ⟨hKGe2, hKRhoLeNat, hFactorD, hNodeBound, -, hNodeAux, hNodeSpec, hNodes⟩ := hK.nodes
  have hOneLeK17 : 1 ≤ K.k := le_trans (hK.one_le_Q_pow 122) hKGe2
  have hDInvariant : ∀ v, A.D (g v • y) = A.D y := fun v => A.D_modularAction (g v) hfin
  obtain ⟨C⟩ := K.S.additionLawsExistIff.saturated_of_lift_base.exists_of_lt_card K.k K.ρ₀ K.k N (fun v => g v • y) hinj hNLeMul hOneLeK17
    fun v => ⟨hfin.modularAction (g v), FiltrationApproximation.isIntegerStep_actOn hSubseqCondition (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [hDInvariant]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have hIndexJ := hK.eventually_one_le_J
  have hKSpec := hK.D_pos2
  have hLow3 := hK.low.2.2.1
  have hOneLeRho : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.rho_one_le_and_coe
  have hKRhoLe : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hKRhoLeNat
  have hKRhoZeroNonneg : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have hKDMulLe : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left hD3 (Nat.cast_nonneg _)).trans hFactorD
  have hKLeJ : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hRankLe8, hRankBound9, -⟩ := hK.hCardBound4
      exact_mod_cast le_trans hRankBound9 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_Q_pow 45)) hRankLe8)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.additionLawsExistIff.saturated_of_lift_base.height C s hsN
    refine ⟨hf, hl.mono (hKRhoLeNat.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * logHouse s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ hKRhoZeroNonneg hKRhoLe 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * degreeErrorConstant A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have hRhoLeSq : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have hJNonneg : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right hRhoLeSq hJNonneg]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (hOneLeRho.trans hRhoLeSq) hJNonneg]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have hSectionSpec : K.S.ForMostGoodPrimes ((1 : ℕ) * K.μ) fun P => IsFrameAtPrime P w' ∧ ∀ v, K.S.IsFrameApproximationAtPrime P Z
        (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.CoordPolynomial)) w') a (g v • y) (K.invLogPow 60)
          ((99 : ℕ) * K.π) :=
      (primeFilter K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (hMoveAgreeOn K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (hMapEq v).1 (hMapEq v).2⟩
    have hAlphaGammaInj : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h hPowNeZero
      · exact absurd h.symm hPowNeZero
      · rfl
    have hDiffSumLe : ∑ _β : Unit, (weightedLevelMass n K.S.κ (fun j => a (α, j)) - weightedLevelMass n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (ArithmeticCore.E.WindowWeightTheory.window_weight_estimates.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.kappa_nonneg3 hDegreeCutoff).2
    have hX : ∑ v, A.D (g v • y) + boxErrorTerm K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : logHouse s + K.k + 1 ≤ 5 * K.J := by linarith
    have hFibre := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.invLogPow 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) hAlphaGammaInj (fun _ => hDegreeCutoff) hDiffSumLe hsN hNodeBound hX hT
      hSectionSpec
    obtain ⟨hη₁, hη₂⟩ := sqrt_shear_errors_le_third hK
    have hm := aux_le_mu hK
    refine (primeFilter K.S).mono hFibre ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.invLogPow 60 := mul_nonneg (Nat.cast_nonneg _) (hK.errorBound_pos 60).le
      linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.PrimeCoordinates
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)

namespace DisjointScaleTransfer

private theorem weight_bound_sum_self_zero {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    weightDist S (sumWeightVector a a) 0 = √2 * weightDist S a 0 := by
  unfold weightDist blockMinGramForm
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sumWeightVector, blockMinGram]
  ring

end DisjointScaleTransfer

theorem disjoint_scale_transfer_reduction : heightTransferConsequence := by
  intro hSlopeInput transfer hSlopeStep hBaseStep hFiltrationLaws A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c hDataZ hy hc
  obtain ⟨yWitness, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, hWittLaw, hGlue, -, -, -, hWittComp, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  choose I hI using hDataZ.1
  obtain ⟨V, I', hdisj, hV⟩ := hWittLaw (Finset.univ.biUnion I) z
  have hGlued : JointLawApproximation (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := hGlue Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      hDataZ (fun _ => le_rfl) (by simp [prob])
    simpa using h
  have hLocV : ∀ β, Loc (V β) := fun β => hGlued.1 (.inr β)
  obtain ⟨g, hoff⟩ := hWittComp Z V 0 hDataZ.1 hLocV (by rw [hV.2]; exact hDataZ.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have hPowLe : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num)
    omega
  have additionLawsExistIff := hFiltrationLaws K hK
  have hGY : K.HasScaledBounds c (g • y) := (additionLawsExistIff.mv g y yWitness.1).2.2.1 c yWitness
  have ht := transfer K.S y (g • y) (additionLawsExistIff.low c y yWitness hQ) (additionLawsExistIff.low c (g • y) hGY hQ)
  refine ⟨g, V, hGlued, ⟨?_, ?_⟩, DisjointScaleTransfer.weight_bound_sum_self_zero K.S a⟩
  · have h := additionLawsExistIff.box c c y (g • y) yWitness hGY (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (hSlopeInput K.S).mono ((hSlopeInput K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.exceptionalPrimeBound_le_mu, hK.mu_nonneg]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.IsFrameApproximationAtPrime P V w a (g • y) e (i * K.π) := by
        simpa using (hSlopeStep K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 hDataZ.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := hBaseStep K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.translateWitt hP hDataZ.1 hLocV hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.threshold_le_one])⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι]
  {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem exists_front_chain_index (hR : LayeredChainIndexLaws K dep τ) (β : SignedDigitExpansion dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), scaledCeiling K τ (G.SignedDigitExpansion.slot β) = (i : ℕ) + 1 ∧
      base_proof K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.SignedDigitExpansion.slot β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.tagBounds (G.SignedDigitExpansion.slot β)).2.1
  unfold scaledCeiling at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem chain_power_sum_at_front (u : ℤ) (β : SignedDigitExpansion dep) {i : Fin (K.Q ^ 13 + 1)}
    (hIndex9 : scaledCeiling K τ (G.SignedDigitExpansion.slot β) = (i : ℕ) + 1) (hb : base_proof K dep τ (β, false) = .inl (β, i))
    (w : LayeredIndex K dep → ℤ) :
    chainPowerSum K dep τ u w (base_proof K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (chainIndex K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, chainPowerSum, hIndex9, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [chainIndex, Nat.sub_zero]

section DecidableSection2
variable [DecidableEq ι]

private theorem base_layer_shear_chain (y : ι → K.C → ℤ) (v : LayeredIndex K dep × K.C → ℤ) (x : ChainLayerIndex K dep)
    (c : K.C) :
    baseLayerShear K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [baseLayerShear, addEmptyColumnMultiples]

private theorem base_layer_shear_false (y : ι → K.C → ℤ) (v : LayeredIndex K dep × K.C → ℤ)
    (β : SignedDigitExpansion dep) (c : K.C) :
    baseLayerShear K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.SignedDigitExpansion.slot β) c * v (.inr (β, true), ∅) := by
  simp [baseLayerShear, addEmptyColumnMultiples]

private theorem base_layer_shear_true (y : ι → K.C → ℤ) (v : LayeredIndex K dep × K.C → ℤ)
    (β : SignedDigitExpansion dep) (c : K.C) :
    baseLayerShear K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [baseLayerShear, addEmptyColumnMultiples]

private theorem front_shear_restrict_eq_paired (hR : LayeredChainIndexLaws K dep τ) (z : ι → K.C → ℤ)
    (v : LayeredIndex K dep × K.C → ℤ) :
    zShear K dep τ z v ∘ Prod.map (base_proof K dep τ) id =
      pairedCoordinateShear K dep z (v ∘ Prod.map (base_proof K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, zShear, pairedCoordinateShear, addEmptyColumnMultiples, hR.injective8.eq_iff]
  rfl

private theorem chain_power_sum_base_shear_restrict (hR : LayeredChainIndexLaws K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : LayeredIndex K dep × K.C → ℤ) :
    hSumEstimate4 (chainPowerSum K dep τ u) (baseLayerShear K dep y v) ∘ Prod.map (base_proof K dep τ) id =
      pairedCoordinateShear K dep (fun l I => y l I * u ^ scaledCeiling K τ l)
        (hSumEstimate4 (chainPowerSum K dep τ u) v ∘ Prod.map (base_proof K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, hIndex9, hb⟩ := exists_front_chain_index hR β
    have hsum : ∀ β' : SignedDigitExpansion dep, ((β', false) : IsPlaneNorm dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, hSumEstimate4, pairedCoordinateShear, addEmptyColumnMultiples, hsum]
    rw [chain_power_sum_at_front u β hIndex9 hb, chain_power_sum_at_front u β hIndex9 hb]
    simp only [chainIndex, base_layer_shear_chain, base_layer_shear_false, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hIndex9]
    simp only [base_proof, chainPowerSum]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, hSumEstimate4, pairedCoordinateShear, addEmptyColumnMultiples, base_proof, chainPowerSum, base_layer_shear_true]
    simp

end DecidableSection2

private theorem chain_power_sum_front_decomposition (hR : LayeredChainIndexLaws K dep τ) (u : ℤ) (β : SignedDigitExpansion dep) :
    ∃ f : (ChainLayerIndex K dep → ℤ) → ℤ, ∀ v, chainPowerSum K dep τ u v (base_proof K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ scaledCeiling K τ (G.SignedDigitExpansion.slot β) * v (.inr (β, false)) := by
  obtain ⟨i, hIndex9, hb⟩ := exists_front_chain_index hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [chain_power_sum_at_front u β hIndex9 hb, hIndex9]
  rfl

theorem layered_chain_shear_reduction : chainShearLawsReduction := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : LayeredChainIndexLaws K dep τ := hR K dep τ hN hS
  exact ⟨front_shear_restrict_eq_paired h, fun y v x c => base_layer_shear_chain y v x c, chain_power_sum_base_shear_restrict h,
    chain_power_sum_front_decomposition h⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
