/- Reading edition
Combines dyadic modulus comparisons and approximation estimates to transfer valuation
domination from scaled indicators to transferred weights on a shorter interval with
explicit error.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.S.ShearStageParameterBounds
public import P.Zeta.S.ShearedStackApproximation
public import P.Zeta.S.ShearValuationDomination
public import P.Zeta.S.ShearApproximationStability
public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.T.TransferredIndicatorWeightBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

namespace DyadicStageTransfer

private theorem controlled_approx_trans {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' y'' : StructuralData w Γ} {d d' : ℝ} (h : ControlledApprox y y' d)
    (h' : ControlledApprox y' y'' d') : ControlledApprox y y'' (d + d') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem controlled_approx_mono {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {d d' : ℝ} (h : ControlledApprox y y' d)
    (hd : d ≤ d') : ControlledApprox y y' d' :=
  fun X hX => (h X hX).trans hd

private theorem filtered_shifted_mono {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R R' o o' : ℝ} (h : HasUniformBoundedApproximation y R o)
    (hR : R ≤ R') (ho : o ≤ o') : HasUniformBoundedApproximation y R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd.trans ho⟩

private theorem dyadic_moduli_within_factor_two {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {q : σ → ℕ} (hqPowTwo : ∀ α, ∃ j : ℕ, q α = 2 ^ j) [∀ α, NeZero (e.scaledModuli 2 q α)] (α : σ) :
    (q α : ℝ) ≤ 2 * (e.scaledModuli 2 q α : ℝ) ∧ (e.scaledModuli 2 q α : ℝ) ≤ 2 * (q α : ℝ) := by
  have hNeZero := NeZero.ne (e.scaledModuli 2 q α)
  have hQNonneg : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
  rcases hs : e.symm α with ⟨π, i⟩ | i
  · simp only [PairDecomposition.scaledModuli, hs] at hNeZero ⊢
    split_ifs at hNeZero ⊢ with hi
    · push_cast
      constructor <;> linarith
    · obtain ⟨j, hj⟩ := hqPowTwo α
      have h2 : 2 ∣ q α := by
        rcases j with _ | j
        · simp [hj] at hNeZero
        · exact ⟨2 ^ j, by rw [hj, pow_succ]; ring⟩
      obtain ⟨r, hr⟩ := h2
      rw [hr, Nat.mul_div_cancel_left r (by norm_num)]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      push_cast
      constructor <;> linarith
  · simp only [PairDecomposition.scaledModuli, hs]
    constructor <;> linarith

private theorem dyadic_log_moduli_within_log_two {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (hqPowTwo : ∀ α, ∃ j : ℕ, q α = 2 ^ j)
    [∀ α, NeZero (e.scaledModuli 2 q α)] (α : σ) :
    Real.log (q α) ≤ Real.log (e.scaledModuli 2 q α) + Real.log 2 ∧
      Real.log (e.scaledModuli 2 q α) ≤ Real.log (q α) + Real.log 2 := by
  obtain ⟨h1, h2⟩ := dyadic_moduli_within_factor_two e hqPowTwo α
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hqa : (0 : ℝ) < e.scaledModuli 2 q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.scaledModuli 2 q α))
  constructor
  · have := Real.log_le_log hq h1
    rw [Real.log_mul two_ne_zero hqa.ne'] at this
    linarith
  · have := Real.log_le_log hqa h2
    rw [Real.log_mul two_ne_zero hq.ne'] at this
    linarith

private theorem dyadic_stage_transfer_bound_nonneg {σ Pl Rest : Type} [Fintype σ] [Fintype Pl] {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ}
    {k₀ k₁ : ℤ} {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {k c : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0}
    (hSizeBound29 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j) (hη : 0 < η) (hh : 0 ≤ h) (hΘ : 0 ≤ Θ) (hLamLowerBound : 0 ≤ lam)
    (hε : 0 ≤ ε) (hT : 0 ≤ sc.T) : 0 ≤ stageTransferBound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t := by
  unfold stageTransferBound
  have hwt : 0 ≤ ∑ π, ((WeightSystem.indicatorBelow (f (e.up π))).wt η m k₀ k₁ - (WeightSystem.indicatorBelow (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold WeightSystem.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    have hExpDiffNonneg : 0 ≤ Real.exp ((i + 1) * η) - Real.exp (i * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
    refine mul_le_mul_of_nonneg_right ?_ hExpDiffNonneg
    unfold WeightSystem.indicatorBelow
    have := hSizeBound29 π i
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  have hLogTwoNonneg : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ (A : ℝ) * h * (∑ π, ((WeightSystem.indicatorBelow (f (e.up π))).wt η m k₀ k₁ -
      (WeightSystem.indicatorBelow (f (e.lo π))).wt η m k₀ k₁)) * Real.log ((2 : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hwt) hLogTwoNonneg
  have hb : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + (t : ℝ) +
      Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
    have := mul_nonneg hLamLowerBound (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ))
      (Real.rpow_nonneg hη.le (1 / 4 : ℝ))) (Real.sqrt_nonneg (o₁ sc)))
    have := mul_nonneg (add_nonneg hLamLowerBound hh) (Real.rpow_nonneg hT (-(1 / 300 : ℝ)))
    have := Real.sqrt_nonneg (k * lam * h * ϖ)
    have := t.coe_nonneg
    linarith
  have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card σ)) (pow_nonneg hΘ c)) hb
  exact add_nonneg h1 h2

private theorem fifty_inv_sqrt_le_stage_error {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) : 50 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hFiftyLeRoot : (50 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h1 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ = 50 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ ≤ sc.T ^ ((4 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)) (by positivity)
    rw [h1] at h2
    have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
    rwa [h4] at h2
  have hsplit : o₁ sc = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ ((1 / 2 : ℝ) - 1 / 243) := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_add hTPos4]
    norm_num
  have hmono : sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ ((1 / 2 : ℝ) - 1 / 243) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  rw [hsplit]
  have hX : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hTPos4.le _
  nlinarith

private theorem combined_shift_error_le_stage_error {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {o deltaR M t : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ)))
    (hδ : deltaR ≤ (sc.T)⁻¹) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) (ht : sc.T ≤ t) :
    4 * (o + 3 * deltaR + (M + 3) / sc.T) + 10 / t ≤ o₁ sc := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hX := fifty_inv_sqrt_le_stage_error hT
  have hinv : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hRatioBound : (M + 3) / sc.T ≤ 4 * sc.T ^ (-(1 / 2 : ℝ)) := by
    have hOneLeRoot : 1 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT5 (by norm_num)
    have h1 : (M + 3) / sc.T ≤ 4 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hTPos4.le)
    rw [← Real.rpow_add hTPos4] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)) (by norm_num))
  have hScalarCondition : 0 < t := by linarith
  have hTenDivLe : 10 / t ≤ 10 * (sc.T)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hTPos4 ht) (by norm_num)
  have hRpowNonneg : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hTPos4.le _
  linarith

end DyadicStageTransfer

open DyadicStageTransfer

theorem move_dyadic_transfer (hS : ZeroEstimates.BandApproximantExists) : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.scaledModuli 2 q α)] {D R o ε S S₁ deltaR : ℝ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    ScaleBounds7 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (e.scaledModuli 2 q α) ≤ z) →
    (∀ α, Real.log (q α) ≤ z) → 1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    TransferCertificate.ApproxRegime S S₁ deltaR → deltaR ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + stageTransferBound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.scaledModuli 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : HasLocalProductExpansion w sc h η (scaledIndicatorWeights A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), AdmissibleWeight 2 ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6) ∧
        ∃ s₁ : HasLocalProductExpansion w sc h η (transferredIndicatorWeights e h η lam A f) (e.scaledModuli 2 q)
            (D + stageTransferBound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
            (R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 50 * deltaR + 10 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc),
          s₁.y = e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget s.y ∧
          ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaledIndicatorWeights A f)) s.y lo U δ →
            PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f)) s₁.y lo (U - Real.log Hn - 20 * Real.log sc.T)
              (δ + 100 * (o + 3 * deltaR) + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₄, h₄⟩ := dominates_valuation_transformed_shear
  obtain ⟨constFive, h₅⟩ := controlled_approx_sheared_stack hS
  obtain ⟨c₆, h₆⟩ := transformed_shear_stage_bounds hS
  refine ⟨c₄ + constFive + c₆ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl Rest _ _ _ _ e f A q _ _ D R o ε S S₁ deltaR k ν Hn J ϖ lam t hH hE ht hSup
    hLogLower11 hqa hqz hZCastSucc2 hParameterAux2 hmLeTheta hEAux9 hErrorAux3 hApproxAux hRadiusLe7 hδr hRLeS hCoordAux3 hD0 hDataEq hErrorNonneg18 hoLeInvPow hε0 hkAux4 hLogQAux2 hScaleHyp2 hUT hRG hLeTheta hM1
    hParamBound3 h5 hLoCubeLe hSPowBound2 s
  have hScaleOk := hE.prime_power_scale_of_bounds
  have hMillionLeT : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hScaleOk.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hMillionLeT
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) hMillionLeT
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hLogTNonneg : 0 ≤ Real.log sc.T := by linarith
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num) (le_trans (by norm_num) hMillionLeT)
  have hOneLeTheta : 1 ≤ Θ := hOneLeLogT.trans hE.log_square_le_of_size
  have hc₄ : c₄ ≤ c₄ + constFive + c₆ + 1 := by omega
  have hC5LeSum : constFive ≤ c₄ + constFive + c₆ + 1 := by omega
  have hC6LeSum : c₆ ≤ c₄ + constFive + c₆ + 1 := by omega
  have hLogMulMono : ∀ c' ≤ c₄ + constFive + c₆ + 1, (c' : ℝ) * Real.log sc.T ≤ ((c₄ + constFive + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T :=
    fun c' hc' => mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hLogTNonneg
  have hTPowLeSmallT : ∀ c' ≤ c₄ + constFive + c₆ + 1, sc.T ^ c' ≤ (t : ℝ) := fun c' hc' => (pow_le_pow_right₀ hOneLeT5 hc').trans ht
  have hThetaPowMono : ∀ c' ≤ c₄ + constFive + c₆ + 1, Θ ^ c' ≤ Θ ^ (c₄ + constFive + c₆ + 1) := fun c' hc' => pow_le_pow_right₀ hOneLeTheta hc'
  have hTLeSmallT : sc.T ≤ (t : ℝ) := (le_self_pow₀ hOneLeT5 (by omega)).trans ht
  have hScalarCondition : (0 : ℝ) < t := by linarith
  have hOneLeH : 1 ≤ h := hOneLeT5.trans (hTLeSmallT.trans hH.heightBound7)
  have hHNonneg : 0 ≤ h := by linarith
  have hLamNonneg : 0 ≤ lam := by linarith [hH.hScaleBound32]
  have hHnFact := hH.hVarpiNonneg
  have hOneLeHn : 1 ≤ Hn := by
    have hk := hH.kLowerBound
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by omega⟩
    have hOneLeNuZero : (1 : ℝ) ≤ (ν ⟨0, by omega⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have hLogHnNonneg : 0 ≤ Real.log Hn := Real.log_nonneg hOneLeHn
  have hOneLeCardSigma : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have hOneLeSqrtCard : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    have := Real.sqrt_le_sqrt hOneLeCardSigma
    rwa [Real.sqrt_one] at this
  have hOneLeS1 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) hRadiusLe7.hBase3
  have hLogS1Nonneg : 0 ≤ Real.log S₁ := Real.log_nonneg hOneLeS1
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (le_trans (by norm_num) hRadiusLe7.hHundredLe7)
  have hSqrtLogNonneg : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) hLogS1Nonneg
  have hAlphaBound := fun α => dyadic_log_moduli_within_log_two e hH.q_pow_two α
  have hCardSigmaLeTRoot : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hZCastSucc2) hParameterAux2
  have hCoeffLogTNonneg : 0 ≤ ((c₄ + constFive + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogTNonneg
  have hG : sc.T ≤ sc.G := sc.threshold_le_half
  have hHLeG : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right hHNonneg hOneLeT5
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c₄ + constFive + c₆ + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT5) (by omega)
    exact h1.trans (h2.trans hE.scaleCondition)
  have hHundredLeG : (100 : ℝ) ≤ sc.G := le_trans (le_trans (by norm_num) hMillionLeT) hG
  have hErrorTermLe : stageTransferBound sc h η m k₀ k₁ e f A 2 k c₆ Θ lam ε ϖ t ≤
      stageTransferBound sc h η m k₀ k₁ e f A 2 k (c₄ + constFive + c₆ + 1) Θ lam ε ϖ t :=
    stage_transfer_bound_mono_exponent hC6LeSum hOneLeTheta hLamNonneg hε0 hHnFact hHNonneg
  have hErrorTermNonneg : 0 ≤ stageTransferBound sc h η m k₀ k₁ e f A 2 k (c₄ + constFive + c₆ + 1) Θ lam ε ϖ t :=
    dyadic_stage_transfer_bound_nonneg (fun π j => (hH.pairStepBounds π j).1) hH.etaPos hHNonneg (by linarith) hLamNonneg hε0 hTPos4.le
  have hProdNonneg : 0 ≤ 100 * S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogSNonneg
  have hDLeS : D ≤ S / 10 ^ 10 := by linarith
  have hRS : R ≤ S₁ / 2 := by linarith
  have hkThetaVarpiLeOne : (k : ℝ) * Θ ^ c₆ * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hThetaPowMono c₆ hC6LeSum) (Nat.cast_nonneg k)) hHnFact) hParamBound3
  obtain ⟨wi, R', hWiAux, hRPrimeLower, hRPrimeUpper, hwAux⟩ := h₆ hH (ScaleBounds7.mono hC6LeSum hE) (hTPowLeSmallT c₆ hC6LeSum) hSup hScaleHyp2 hLogQAux2
    (fun α => ⟨by linarith [hLogLower11 α, (hAlphaBound α).1, hLogMulMono c₆ hC6LeSum], hqz α, hqa α⟩) hZCastSucc2 hParameterAux2 hmLeTheta hEAux9 hErrorAux3 hApproxAux hRadiusLe7 hδr
    hRLeS hCoordAux3 hD0 (le_trans (by linarith) hDataEq) hLeTheta hM1 (fun v v' => by omega) hErrorNonneg18 hoLeInvPow hε0 hkAux4 hkThetaVarpiLeOne
    (fun α => ⟨by linarith [(h5 α).1, hLogMulMono c₆ hC6LeSum], by linarith [(h5 α).2, hLogMulMono c₆ hC6LeSum]⟩) hLoCubeLe
    (fun α => by linarith [hSPowBound2 α, hLogMulMono c₆ hC6LeSum]) hUT s
  have hcell : ∀ α, ∃ ζ : CellStableFamily w sc (e.scaledModuli 2 q α) (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro α
    exact (hSup _ (transferred_weights_within_bounds hH α)).2 (e.scaledModuli 2 q α)
      (by linarith [hLogLower11 α, (hAlphaBound α).1])
      (by linarith [hLogQAux2 α, (hAlphaBound α).2])
  choose ζ' hζ' using hcell
  have hLeCeilAddTwo : (t : ℝ) * sc.G ^ 5 + 2 ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have hCeilAddTwoLeGPow : ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) ≤ sc.G ^ 7 := by
    have hx : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
    have h1 := Nat.ceil_lt_add_one hx
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 :=
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 :=
            mul_le_mul_of_nonneg_right ((hH.heightBound7).trans hHLeG) (by positivity)
        _ = sc.G ^ 6 := by ring
    have h3 : 100 ≤ sc.G ^ 6 := le_trans hHundredLeG (le_self_pow₀ (by linarith) (by norm_num))
    have h5 : sc.G ^ 6 * 2 ≤ sc.G ^ 7 := by
      rw [show sc.G ^ 7 = sc.G ^ 6 * sc.G by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast
    linarith only [h1, h2, h3, h5]
  have hRPrimeLeCeil : R' ≤ ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 := by
    have h1 : (R' : ℝ) ≤ (t : ℝ) * sc.G ^ 5 := by
      refine hRPrimeUpper.trans (mul_le_mul_of_nonneg_left ?_ hScalarCondition.le)
      linarith
    have h2 : (R' : ℝ) ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := h1.trans (by linarith only [hLeCeilAddTwo])
    exact_mod_cast h2
  have hrange : R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ hScalarCondition]
    linarith only [hRPrimeLower, hScalarCondition]
  have hCopyColoring : ∀ v, HasUniformBoundedApproximation (e.transformedFamily2 (ν v) s.y) (R' / t) (o + 3 * deltaR) := fun v =>
    filtered_shifted_mono (filtered_shifted_of_witt_inputs (witt_inputs_shear_reweight e (ν v) hRadiusLe7 hqz hZCastSucc2 hCoordAux3 hRS hDLeS s.rat)) hrange le_rfl
  have hCeilDivBound : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t := by
    rw [le_div_iff₀ hScalarCondition]
    have hM : (Fintype.card σ : ℝ) ≤ sc.G :=
      hCardSigmaLeTRoot.trans ((Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]; exact hG))
    have hTwoLeGSq : 2 ≤ sc.G ^ 2 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have hTwoLeGCube : 2 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have hGCardLeGSq : sc.G * Fintype.card σ ≤ sc.G ^ 2 :=
      calc sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left hM (by linarith)
        _ = sc.G ^ 2 := by ring
    have hSqrtCardLeCard : Real.sqrt (Fintype.card σ) ≤ (Fintype.card σ : ℝ) :=
      calc Real.sqrt (Fintype.card σ) = Real.sqrt (Fintype.card σ) * 1 := by ring
        _ ≤ Real.sqrt (Fintype.card σ) * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left hOneLeSqrtCard (Real.sqrt_nonneg _)
        _ = Fintype.card σ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hLogTLeG : Real.log sc.T ≤ sc.G := by linarith [Real.log_le_sub_one_of_pos hTPos4]
    have hSqrtCardLogTLeGSq : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (hSqrtCardLeCard.trans hM) hLogTLeG hLogTNonneg (by linarith)
    have hGCubeLower : 62 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have hGFifthBound : 61 * sc.G ^ 2 + 1 ≤ sc.G ^ 5 := by
      have hMulGCube := mul_le_mul_of_nonneg_left hGCubeLower (by positivity : (0 : ℝ) ≤ sc.G ^ 2)
      have hPowMulEq : sc.G ^ 2 * sc.G ^ 3 = sc.G ^ 5 := by ring
      have hPowerLowerBound : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [hMulGCube, hPowMulEq, hTwoLeGSq]
    have h7 : (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) * (t : ℝ) ≤
        sc.G ^ 5 * t := by
      refine mul_le_mul_of_nonneg_right ?_ hScalarCondition.le
      have hPowerLowerBound : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [hGCardLeGSq, hGFifthBound, hSqrtCardLogTLeGSq, hPowerLowerBound]
    linarith only [h7, hLeCeilAddTwo]
  have hDeltaRNonneg : 0 ≤ deltaR := (div_nonneg zero_le_one (by linarith)).trans hRadiusLe7.lo_le2
  have hCardDivTNonneg : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := div_nonneg (by positivity) hTPos4.le
  have hCopyStack : ∀ v, HasUniformBoundedApproximation (e.transformedFamily2 (ν v) (StructuralData.stack fun α => (s.ζ α).toStructuralData))
      ((((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t) (o + 3 * deltaR + (Fintype.card σ + 3) / sc.T) := fun v =>
    filtered_shifted_mono (filtered_shifted_shear_stack e s.ζ s.good (ν v) hScaleOk hCardSigmaLeTRoot) hCeilDivBound (by linarith)
  have hNodeEstimate := controlled_approx_transformed_shear hH.inj hH.admissibleScale_weightTarget wi (by have := hH.kLowerBound; omega) hWiAux.2.2 hH.t_pos hRPrimeLeCeil
    (fun v => filtered_shifted_mono (hCopyColoring v) le_rfl (by linarith)) hCopyStack s.controlled_approx_of_same_point
  have hScaleEstimate3 := h₅ hH (ScaleBounds7.mono hC5LeSum hE) (hTPowLeSmallT constFive hC5LeSum) hmLeTheta hSup hWiAux hLeCeilAddTwo hCeilAddTwoLeGPow
    (fun α => ⟨by linarith [hLogLower11 α, hLogMulMono constFive hC5LeSum, Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [hLogLower11 α, (hAlphaBound α).1, hLogMulMono constFive hC5LeSum], hqz α, hqa α⟩) hParameterAux2 hScaleHyp2 hLogQAux2
    (fun α => ⟨by linarith [(h5 α).1, hLogMulMono constFive hC5LeSum], by linarith [(h5 α).2, hLogMulMono constFive hC5LeSum]⟩) hLoCubeLe
    (fun α => by linarith [hSPowBound2 α, hLogMulMono constFive hC5LeSum]) hUT hM1 s.ζ ζ' s.good hζ'
  have hAuxBound2 := combined_shift_error_le_stage_error hScaleOk hoLeInvPow hδr hCardSigmaLeTRoot hTLeSmallT
  have hThetaPowBound : Θ ^ constFive * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) ≤
      Θ ^ (c₄ + constFive + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hThetaPowMono constFive hC5LeSum)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) (Real.rpow_nonneg hH.etaPos.le _)) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)
  have hO1Nonneg : 0 ≤ o₁ sc := Real.rpow_nonneg hTPos4.le _
  have hno := mul_le_mul_of_nonneg_left hOneLeSqrtCard hO1Nonneg
  have hControlledApprox : ControlledApprox (e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget s.y) (StructuralData.stack fun α => (ζ' α).toStructuralData)
      ((ε + Θ ^ (c₄ + constFive + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    refine controlled_approx_mono (controlled_approx_trans hNodeEstimate hScaleEstimate3) ?_
    linarith only [hThetaPowBound, hAuxBound2, hno]
  refine ⟨wi, R', hWiAux, hRPrimeLower, hRPrimeUpper.trans (mul_le_mul_of_nonneg_left (by linarith) hScalarCondition.le),
    ⟨ζ', hζ', e.transformedShearFamily hH.inj wi t R' hH.admissibleScale_weightTarget s.y, pathApprox_mono hwAux le_rfl (by linarith) le_rfl, hControlledApprox⟩, rfl,
    fun δ hδ => ?_⟩
  exact h₄ hH (ScaleBounds7.mono hc₄ hE) (hTPowLeSmallT c₄ hc₄) hmLeTheta hSup hWiAux hqz hParameterAux2 hScaleHyp2 hUT hLogQAux2 s.y hCopyColoring hδ

end ZetaTheory.WeightedStepFiberCompatibility

end
