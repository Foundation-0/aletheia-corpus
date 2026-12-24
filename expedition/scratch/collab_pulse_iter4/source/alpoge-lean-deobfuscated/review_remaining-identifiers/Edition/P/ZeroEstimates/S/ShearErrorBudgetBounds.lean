/- Reading edition
From the transfer hypotheses, bounds squared norms of the data points, the square root of
a bounded projection, and the shear error budget, each by a fixed power of the base
parameters.
-/

module
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.P.ProfileTransferCostAndHypotheses
public import P.ZeroEstimates.T.TransferSelfPairingBounds
public import P.ZeroEstimates.E.ExpansionFiberNormLowerBound
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.S.SupportExtensionAndDegreeBounds
public import P.ZeroEstimates.L.LargeParameterPowerAndErrorBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.SupportEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

open Classical in
theorem fibreInterp_pairedCone_dist_sq_le {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hGood12 : w.HasBalancedWitness c sc g)
    (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : LocalModels.Data2 w.W.M k} {R B : ℝ}
    (hI : TransferHypotheses w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B transfer16.j transfer16.τ transfer16.b k transfer16.V cN D) :
    (∀ v, (k : ℝ) ^ 2 * norm2 (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * transfer16.weightScale3 + g.β ^ 2 * sc.T ^ 30) ∧
    (k : ℝ) ^ 2 * transfer16.weightScale3 - 2 * k * transfer16.D₁ - g.β ^ 2 * sc.T ^ 30 ≤ norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 ∧
    D.supportFiltration.degree4 ≤ k * transfer16.D₁ + g.β ^ 2 * sc.T ^ 30 ∧
    3 * norm2 (D.supportFiltration.eval2 (0, 1)) ≤ g.β ^ 2 * sc.T ^ 30 ∧
    Real.sqrt transfer16.weightScale3 ≤ g.β * sc.T ^ 3 ∧
    shearErrorBudget (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤ g.β ^ 2 * sc.T ^ 30 := by
  classical
  obtain ⟨⟨-, hW⟩, -⟩ := hGood12
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hW.2.2.1
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have hTPos : (0 : ℝ) < sc.T := by linarith only [hT]
  have hTPowThousandLeBeta : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hTPowLeBeta
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowThousandLeBeta
  have hBetaPos : 0 < g.β := by linarith only [hOneLeBeta]
  have hOneLeTPow60 : 1 ≤ sc.T ^ 60 := one_le_pow₀ hOneLeT
  have hkLt : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have hTPowSixtyLeK : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have hkLeTPow61 : (k : ℝ) ≤ sc.T ^ 61 := by
    have hTPow61Eq : sc.T ^ 61 = sc.T * sc.T ^ 60 := by ring
    nlinarith only [hkLt, hTPow61Eq, hT, hOneLeTPow60]
  have hOneLeK : (1 : ℝ) ≤ k := hOneLeTPow60.trans hTPowSixtyLeK
  have hAutCardEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank (F := ℚ) (E := L), Setup2.card_index_eq_finrank2]
  have hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, hAutCardEqCardD, Nat.cast_mul, mul_comm]
    exact transfer16.card
  obtain ⟨witness, -⟩ := ApproximationBounds5.aux_bound_and_card_small (card := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) (k := k)
    hT hTPowThousandLeBeta hkLeTPow61 hcard (by positivity) le_rfl
  obtain ⟨zPoint, hProp, hzBound⟩ := transfer_hyp_bounds hI
  have hApproxCtl := genericFiber_norm_sq_lower_bound2 hI
  have hProjDef : transfer16.weightScale3 = selfPairingSum sc.n transfer16.b := rfl
  have hD1Def2 : transfer16.D₁ = positiveProfileGap sc.n (transfer16.b (none, transfer16.τ)) (transfer16.b (some (.inr transfer16.j), transfer16.τ)) := rfl
  rw [hProjDef, hD1Def2]
  have hErrNonneg : 0 ≤ shearErrorBound (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold shearErrorBound entropyScale
    positivity
  have hMainBound : 100 * (k : ℝ) ^ 2 * (g.β * (sc.T ^ 190)⁻¹ + 3) * (g.β * sc.T ^ 2) * sc.T +
      10 * (g.β * sc.T ^ 2) ^ 2 * sc.T + 1 ≤
      shearErrorBudget (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
        (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold shearErrorBudget
    linarith only [hErrNonneg]
  set E := shearErrorBudget (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
    (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k with hE
  set weightScale3 := selfPairingSum sc.n transfer16.b with hSDef3
  set D₁ := positiveProfileGap sc.n (transfer16.b (none, transfer16.τ)) (transfer16.b (some (.inr transfer16.j), transfer16.τ)) with hD1Def
  set e₁ := g.β * (sc.T ^ 190)⁻¹ with he1Def
  set scaleBound2 := g.β * sc.T ^ 2 with hScaleEq21
  set s := √weightScale3 with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = weightScale3 := Real.sq_sqrt zPoint
  have hE1Nonneg : 0 ≤ e₁ := by positivity
  have hOneLeTPow190 : 1 ≤ sc.T ^ 190 := one_le_pow₀ hOneLeT
  have hE1LeBeta : e₁ ≤ g.β := by
    rw [he1Def]
    calc g.β * (sc.T ^ 190)⁻¹ ≤ g.β * 1 := by gcongr; exact inv_le_one_of_one_le₀ hOneLeTPow190
      _ = g.β := mul_one _
  have hOneLeTSq : 1 ≤ sc.T ^ 2 := one_le_pow₀ hOneLeT
  have hScaleNonneg : 0 ≤ scaleBound2 := by positivity
  have hE1LeScale : e₁ ≤ scaleBound2 := by
    rw [hScaleEq21]; nlinarith only [hE1LeBeta, hOneLeTSq, hBetaPos]
  have hOneLeScaleT : 1 ≤ scaleBound2 * sc.T := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeTSq) hOneLeT
  have hkSqNonneg : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hKLeKSq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hOneLeK]
  have hProdNonneg : 0 ≤ (k : ℝ) ^ 2 * scaleBound2 * sc.T := by positivity
  have hSumSqLe : (s + e₁) ^ 2 ≤ weightScale3 + 3 * scaleBound2 * sc.T * e₁ := by
    have h3 : s * e₁ ≤ scaleBound2 * sc.T * e₁ := mul_le_mul_of_nonneg_right hProp hE1Nonneg
    have h4 : e₁ * e₁ ≤ scaleBound2 * e₁ := mul_le_mul_of_nonneg_right hE1LeScale hE1Nonneg
    have h5 : scaleBound2 * e₁ * 1 ≤ scaleBound2 * e₁ * sc.T := mul_le_mul_of_nonneg_left hOneLeT (mul_nonneg hScaleNonneg hE1Nonneg)
    nlinarith only [hsq, h3, h4, h5]
  have hErrLeE : (k : ℝ) ^ 2 * (3 * scaleBound2 * sc.T * e₁) ≤ E := by
    have h1 : (k : ℝ) ^ 2 * (3 * scaleBound2 * sc.T * e₁) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * scaleBound2 * sc.T := by
      nlinarith only [hProdNonneg, hE1Nonneg]
    have h2 : 0 ≤ 10 * scaleBound2 ^ 2 * sc.T + 1 := by positivity
    linarith only [h1, h2, hMainBound]
  have hENonneg : 0 ≤ E := by
    have h1 : 0 ≤ (k : ℝ) ^ 2 * (3 * scaleBound2 * sc.T * e₁) := by positivity
    linarith only [h1, hErrLeE]
  have hELe : E ≤ g.β ^ 2 * sc.T ^ 30 := witness
  have hz2 : ∀ v, norm2 (D.z v) ^ 2 ≤ (s + e₁) ^ 2 := fun v =>
    pow_le_pow_left₀ (normOf_nonneg _) (hzBound v) 2
  have hNormBound := support_degree_le_norm_sq_sub_fiber D (ζ := s + e₁) hzBound (p := (0, 1)) (by simp)
  have hFiltNonneg : 0 ≤ D.supportFiltration.degree4 := D.supportFiltration.degree_nonneg
  have hScaledSqLe : (k : ℝ) ^ 2 * (s + e₁) ^ 2 ≤ (k : ℝ) ^ 2 * weightScale3 + E := by
    have := mul_le_mul_of_nonneg_left hSumSqLe hkSqNonneg
    linarith only [this, hErrLeE]
  have hFiberNorm := normOf_nonneg (D.supportFiltration.eval2 (0, 1))
  have hkSumNonneg : 0 ≤ (k : ℝ) * (s + e₁) := by positivity
  have hFiberNormLe : norm2 (D.supportFiltration.eval2 (0, 1)) ≤ (k : ℝ) * (s + e₁) := by
    by_contra hc
    push_neg at hc
    have h1 := mul_self_lt_mul_self hkSumNonneg hc
    nlinarith only [h1, hNormBound, hFiltNonneg]
  have hThreeNormLeE : 3 * norm2 (D.supportFiltration.eval2 (0, 1)) ≤ E := by
    have hkSumLe : (k : ℝ) * (s + e₁) ≤ (k : ℝ) * (scaleBound2 * sc.T + e₁) := by
      have : s + e₁ ≤ scaleBound2 * sc.T + e₁ := by linarith only [hProp]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h1 : 3 * ((k : ℝ) * (scaleBound2 * sc.T)) ≤ 300 * ((k : ℝ) ^ 2 * scaleBound2 * sc.T) := by
      nlinarith only [mul_le_mul_of_nonneg_right hKLeKSq (by positivity : (0 : ℝ) ≤ scaleBound2 * sc.T), hProdNonneg]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * scaleBound2 * sc.T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right hKLeKSq hE1Nonneg
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (scaleBound2 * sc.T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, hOneLeScaleT]
      nlinarith only [h3, h4, hE1Nonneg, hProdNonneg]
    have hExpandEq : 100 * ((k : ℝ) ^ 2 * scaleBound2 * sc.T) * e₁ + 300 * ((k : ℝ) ^ 2 * scaleBound2 * sc.T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * scaleBound2 * sc.T := by ring
    have h7 : 0 ≤ 10 * scaleBound2 ^ 2 * sc.T + 1 := by positivity
    nlinarith only [hFiberNormLe, hkSumLe, h1, h2, hExpandEq, h7, hMainBound]
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hz2 v) hkSqNonneg
    linarith only [this, hScaledSqLe, hELe]
  · linarith only [hApproxCtl, hELe]
  · linarith only [hNormBound, hScaledSqLe, hApproxCtl, hELe, hENonneg]
  · linarith only [hThreeNormLeE, hELe]
  · have : scaleBound2 * sc.T = g.β * sc.T ^ 3 := by rw [hScaleEq21]; ring
    linarith only [hProp, this]
  · exact hELe

end ZeroEstimates.Field.Quantitative2.SupportEstimates
