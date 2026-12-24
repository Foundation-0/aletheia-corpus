/- Reading edition
Proves monotonicity, band-constancy, and support properties of window indicator sums,
derives a product-compatibility condition for them under prime parameter bounds, and
combines entropy error terms into a negative power of T.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProductCompatibilityRescaling
public import P.Zeta.C.CoarsenedScalePushforward
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.Zeta.P.ProjectedPartitionSumApproximation
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.ZeroEstimates.S.ScaleAndBinaryEntropyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.MultiLevelApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem index_eq_of_mem_both {g : ExtendedGridPoint} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.schemeTensor i) (h' : μ ∈ g.schemeTensor i') : i = i' := by
  simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at h h'
  have hβ := g.betaPos
  have hη := g.etaPos
  by_contra hNonzero
  rcases Nat.lt_or_gt_of_ne hNonzero with hlt | hlt
  · have hle : ((i : ℝ) + 1) * g.η ≤ (i' : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h.2, h'.1]
  · have hle : ((i' : ℝ) + 1) * g.η ≤ (i : ℝ) * g.η := by
      have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h'.2, h.1]

private theorem window_indicator_eq_if_of_mem {g : ExtendedGridPoint} {κ m : ℕ} {i₀ kl logTwoSteps : ℕ} (α : CoordIndex2 κ m) (j : ℕ) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.schemeTensor i) :
    windowIndicatorSum g i₀ kl logTwoSteps α j μ = if i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps) ∧
      ((i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)) then 1 else 0 := by
  unfold windowIndicatorSum
  by_cases hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps)
  · rw [Finset.sum_eq_single_of_mem i hi]
    · by_cases hc : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)
      · rw [if_pos hc, if_pos ⟨hi, hc⟩, Set.indicator_of_mem hμ]; rfl
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · intro b _ hb
      split_ifs
      · exact Set.indicator_of_notMem (fun h => hb (index_eq_of_mem_both h hμ)) _
      · rfl
  · rw [if_neg (fun h => hi h.1)]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    split_ifs
    · exact Set.indicator_of_notMem (fun h => hi (index_eq_of_mem_both h hμ ▸ hb)) _
    · rfl

private theorem window_indicator_le_one {g : ExtendedGridPoint} {κ m : ℕ} {i₀ kl logTwoSteps : ℕ} (α : CoordIndex2 κ m) (j : ℕ) (μ : ℝ) :
    windowIndicatorSum g i₀ kl logTwoSteps α j μ ≤ 1 := by
  by_cases h : ∃ i, μ ∈ g.schemeTensor i
  · obtain ⟨i, hi⟩ := h
    rw [window_indicator_eq_if_of_mem α j hi]
    split_ifs <;> simp
  · push_neg at h
    unfold windowIndicatorSum
    rw [Finset.sum_eq_zero (fun b _ => by split_ifs <;> simp [Set.indicator_of_notMem (h b)])]
    exact zero_le_one

private theorem isDecreasingProfile_windowIndicator2 {g : ExtendedGridPoint} {κ m : ℕ} {i₀ kl logTwoSteps : ℕ} (α : CoordIndex2 κ m) :
    IsDecreasingProfile m (windowIndicatorSum g i₀ kl logTwoSteps α) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => window_indicator_le_one α j μ⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold windowIndicatorSum
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold windowIndicatorSum
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h1 : (i₀ ≤ i ∧ (α.2 : ℕ) + (j + 1) < m) ∨ (i < i₀ ∧ j + 1 < m)
    · have h2 : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold windowIndicatorSum
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg (by omega)]

private theorem isBandConstant_windowIndicator2 {g : ExtendedGridPoint} {κ m : ℕ} {i₀ kl logTwoSteps : ℕ} (hK : i₀ + logTwoSteps ≤ g.K) (α : CoordIndex2 κ m) :
    g.IsBandConstant (windowIndicatorSum g i₀ kl logTwoSteps α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => by rw [window_indicator_eq_if_of_mem α j hμ, window_indicator_eq_if_of_mem α j hμ'], fun j μ h => ?_⟩
  unfold windowIndicatorSum
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hiLtK : i < g.K := by
    have := (Finset.mem_Ico.1 hi).2
    omega
  split_ifs
  · exact Set.indicator_of_notMem (h i hiLtK) _
  · rfl

private theorem windowIndicatorSum_support_band {g : ExtendedGridPoint} {κ m : ℕ} {i₀ kl logTwoSteps : ℕ} (hkLeLam : kl ≤ i₀) (α : CoordIndex2 κ m) (j : ℕ) (μ : ℝ)
    (h : windowIndicatorSum g i₀ kl logTwoSteps α j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ - kl + (kl + logTwoSteps)), μ ∈ g.schemeTensor i := by
  unfold windowIndicatorSum at h
  obtain ⟨i, hi, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : i₀ - kl + (kl + logTwoSteps) = i₀ + logTwoSteps := by omega
  refine ⟨i, heq ▸ hi, ?_⟩
  split_ifs at hNonzero
  · by_contra hμ
    exact hNonzero (Set.indicator_of_notMem hμ _)
  · exact absurd rfl hNonzero

private theorem exp_one_fifth_le : Real.exp (1 / 5) ≤ 5 / 4 := by
  have h1 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < (5 / 4 : ℝ) ^ 5 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  by_contra hlt
  push_neg at hlt
  have : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hlt.le 5
  linarith

theorem productCompatibility_windowIndicator {C c c₀ : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hE : ScaleBounds7 c sc g) {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl logTwoSteps : ℕ} (hS : FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps) (hC : 10 ≤ C) (hc : c₀ + 2 ≤ c) {q₀ : ℕ}
    (hq₀ : q₀.Prime) (hqZeroEpsLower : 4 / ε ≤ q₀) (hqZeroEpsUpper : (q₀ : ℝ) ≤ 10 / ε) (α : CoordIndex2 κ m) :
    ZetaTheory.ProductCompatibleRescaling.ProductCompatibility c₀ sc g q₀ (i₀ - kl) (kl + logTwoSteps) m (windowIndicatorSum g i₀ kl logTwoSteps α) N := by
  obtain ⟨hR, hESecond, -, -⟩ := hE
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hε := hS.ε_pos
  have hSAux := hS.epsBound
  have hΘ := hS.theta_ge_hundred
  have hcc : c₀ ≤ c := by omega
  have hThetaSq : Θ ^ 2 ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Θ := by linarith
    exact (pow_le_pow_right₀ h1 (by omega : 2 ≤ c)).trans hS.baseLe2
  have hTenTheta : 10 * Θ ≤ sc.T := by nlinarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hR.2.2.2.1
  have hQ0LeT : (q₀ : ℝ) ≤ sc.T := by
    have : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.epsInvLe (by norm_num)
    linarith
  have hkLeLam := hS.kl_le_start
  have hSBound := hS.indexLe
  refine ⟨ScaleConditions2.mono hcc hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hOneLeT5) hcc).trans hESecond, hq₀,
    hQ0LeT, by omega, ?_, hS.mLeR.trans hS.r_le_n, isDecreasingProfile_windowIndicator2 α, window_indicator_le_one α, isBandConstant_windowIndicator2 hSBound α,
    windowIndicatorSum_support_band hkLeLam α, ?_, ?_⟩
  ·
    have hη := g.etaPos
    have hSEps := hS.etaLe
    have hLogEpsNonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hε]; linarith)
    have hKlLt : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [hS.kl_eq]; exact Nat.ceil_lt_add_one (div_nonneg hLogEpsNonneg hη.le)
    have hKTwoLt : (logTwoSteps : ℝ) < Real.log 2 / g.η + 1 := by
      rw [hS.hKTwoEq]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
    have hL : ((kl + logTwoSteps : ℕ) : ℝ) * g.η ≤ Real.log ε⁻¹ + Real.log 2 + 1 / 5 := by
      push_cast
      have e1 : (kl : ℝ) * g.η ≤ Real.log ε⁻¹ + g.η := by
        have := mul_le_mul_of_nonneg_right hKlLt.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      have e2 : (logTwoSteps : ℝ) * g.η ≤ Real.log 2 + g.η := by
        have := mul_le_mul_of_nonneg_right hKTwoLt.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      nlinarith
    calc Real.exp (((kl + logTwoSteps : ℕ) : ℝ) * g.η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 1 / 5) :=
          Real.exp_le_exp.2 hL
      _ = ε⁻¹ * 2 * Real.exp (1 / 5) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * (5 / 4) := by gcongr; exact exp_one_fifth_le
      _ ≤ q₀ * (1 - 1 / sc.T) := by
          have h1 : 1 - 1 / sc.T ≥ 99 / 100 := by
            rw [ge_iff_le, le_sub_comm, div_le_iff₀ (by linarith)]; nlinarith
          have h2 : 4 * ε⁻¹ ≤ q₀ := by rw [← div_eq_mul_inv]; exact hqZeroEpsLower
          have h3 : 0 ≤ ε⁻¹ := by positivity
          nlinarith
  ·
    have hQ0GeOne : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
    have hQ0LeC : (q₀ : ℝ) ≤ C / ε := by
      refine hqZeroEpsUpper.trans (div_le_div_of_nonneg_right ?_ hε.le)
      exact_mod_cast hC
    have hCDivGe : (1 : ℝ) ≤ C / ε := hQ0GeOne.trans hQ0LeC
    calc (q₀ : ℝ) ^ m * sc.T ^ c₀ ≤ (C / ε) ^ r * sc.T ^ c := by
          gcongr
          · exact (pow_le_pow_left₀ (by linarith) hQ0LeC m).trans (pow_le_pow_right₀ hCDivGe hS.mLeR)
      _ ≤ N := hS.alphaSizeBound
  · have := hS.logNLe
    nlinarith


theorem combined_entropy_error_le_rpow {ι : Type} [Fintype ι] {T e' τ H : ℝ} (y : ι → ℝ) (hT : (10 : ℝ) ^ 12 ≤ T)
    (he'0 : 0 ≤ e') (hOneLeE4 : e' ≤ (T ^ 21)⁻¹) (hTauLower : 0 ≤ τ) (hτ : τ ≤ (T ^ 84)⁻¹) (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, y i ≤ (T ^ 100)⁻¹) (hM : (Fintype.card ι : ℝ) ≤ T) (hH : H ≤ T ^ 2) :
    2 * (∑ i, (70 * e' + 20 * entropyScale (2 * y i + 2 * τ) (4 * T)) +
      √(2 * ((Fintype.card ι : ℝ) * (T ^ 100)⁻¹) +
        (2 * ∑ i, (70 * e' + 20 * entropyScale (2 * y i + 2 * τ) (4 * T))) * √H)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hTPos : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  set u := T⁻¹ with huDef
  have hu0 : 0 < u := inv_pos.2 hTPos
  have huMulT : u * T = 1 := inv_mul_cancel₀ hTPos.ne'
  have hu1 : u ≤ ((10 : ℝ) ^ 12)⁻¹ := by
    rw [huDef]
    exact inv_anti₀ (by positivity) hT
  have hu : u ≤ 1 / 1000 := by
    refine hu1.trans ?_
    norm_num
  have hInvPow : ∀ k : ℕ, (T ^ k)⁻¹ = u ^ k := fun k => by rw [huDef, inv_pow]
  simp only [hInvPow] at hOneLeE4 hτ hy
  have hgoal : u ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have h1 : T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact h1
  refine le_trans ?_ hgoal
  have hEntropyBound : ∀ i, entropyScale (2 * y i + 2 * τ) (4 * T) ≤ 3 * u ^ 21 := by
    intro i
    have hx0 : 0 ≤ 2 * y i + 2 * τ := by linarith [hy0 i]
    have hPowMono5 : u ^ 100 ≤ u ^ 84 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx : 2 * y i + 2 * τ ≤ 4 * u ^ 84 := by linarith [hy i]
    have hFourPowLe : 4 * u ^ 84 ≤ 1 / 2 := by
      have : u ^ 84 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
      linarith
    have hb := ZeroEstimates.bin_entropy_le_three_mul_sqrt_of_le_half hx0 (hx.trans hFourPowLe)
    have hsq : √(2 * y i + 2 * τ) ≤ 2 * u ^ 42 := by
      rw [Real.sqrt_le_left (by positivity)]
      · nlinarith [hx]
    have hProdLeU42 : (2 * y i + 2 * τ) * (4 * T) ≤ u ^ 42 := by
      have h1 : (2 * y i + 2 * τ) * (4 * T) ≤ 4 * u ^ 84 * (4 * T) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      have h2 : 4 * u ^ 84 * (4 * T) = 16 * u ^ 83 := by
        have : u ^ 84 = u ^ 83 * u := pow_succ u 83
        rw [this]
        calc 4 * (u ^ 83 * u) * (4 * T) = 16 * u ^ 83 * (u * T) := by ring
          _ = 16 * u ^ 83 := by rw [huMulT, mul_one]
      have h3 : 16 * u ^ 83 ≤ u ^ 42 := by
        have h5 : u ^ 83 = u ^ 42 * u ^ 41 := by rw [← pow_add]
        have h6 : u ^ 41 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
        have h7 : 0 ≤ u ^ 42 := by positivity
        rw [h5]
        nlinarith
      linarith
    unfold entropyScale
    rw [Real.sqrt_le_left (by positivity)]
    · have : (3 * u ^ 21) ^ 2 = 9 * u ^ 42 := by ring
      rw [this]
      have hU42Nonneg : 0 ≤ u ^ 42 := by positivity
      linarith
  have huLeOne : u ≤ 1 := by linarith
  have hEntropyNonneg : ∀ i, 0 ≤ entropyScale (2 * y i + 2 * τ) (4 * T) := fun i => by unfold entropyScale; positivity
  set E := ∑ i, (70 * e' + 20 * entropyScale (2 * y i + 2 * τ) (4 * T)) with hEEq2
  have hENonneg : 0 ≤ E := Finset.sum_nonneg (fun i _ => by have := hEntropyNonneg i; positivity)
  have hCardMulU : (Fintype.card ι : ℝ) * u ≤ 1 := by
    calc (Fintype.card ι : ℝ) * u ≤ T * u := mul_le_mul_of_nonneg_right hM hu0.le
      _ = 1 := by rw [mul_comm]; exact huMulT
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hE : E ≤ 130 * u ^ 20 := by
    have h1 : E ≤ ∑ _i : ι, 130 * u ^ 21 := Finset.sum_le_sum (fun i _ => by
      have := hEntropyBound i
      linarith)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) * (130 * u ^ 21) = 130 * u ^ 20 * ((Fintype.card ι : ℝ) * u) := by ring
    have h3 : 0 ≤ 130 * u ^ 20 := by positivity
    nlinarith
  have hSqrtHLeT : √H ≤ T := by
    rw [Real.sqrt_le_left hTPos.le]
    exact hH
  rw [hInvPow 100]
  have hSumLeU18 : 2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H ≤ u ^ 18 := by
    have h1 : E * √H ≤ 130 * u ^ 20 * T := mul_le_mul hE hSqrtHLeT (Real.sqrt_nonneg _) (by positivity)
    have h2 : 130 * u ^ 20 * T = 130 * u ^ 19 := by
      calc 130 * u ^ 20 * T = 130 * u ^ 19 * (u * T) := by ring
        _ = 130 * u ^ 19 := by rw [huMulT, mul_one]
    have h3 : (Fintype.card ι : ℝ) * u ^ 100 ≤ u ^ 99 := by
      have : (Fintype.card ι : ℝ) * u ^ 100 = u ^ 99 * ((Fintype.card ι : ℝ) * u) := by ring
      rw [this]
      have : 0 ≤ u ^ 99 := by positivity
      nlinarith
    have h4 : u ^ 99 ≤ u ^ 19 := pow_le_pow_of_le_one hu0.le huLeOne (by norm_num)
    have h5 : u ^ 19 = u ^ 18 * u := pow_succ u 18
    have h6 : 0 ≤ u ^ 18 := by positivity
    have h7 : u ^ 18 * u ≤ u ^ 18 * (1 / 1000) := mul_le_mul_of_nonneg_left hu h6
    nlinarith
  have hs : √(2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H) ≤ u ^ 9 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ u ^ 18 := hSumLeU18
      _ = (u ^ 9) ^ 2 := by ring
  have hU9LeU2 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le huLeOne (by norm_num)
  have hU20LeU2 : u ^ 20 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le huLeOne (by norm_num)
  have h2 : u ^ 2 ≤ u * (1 / 1000) := by
    have : u ^ 2 = u * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hu hu0.le
  nlinarith

end ZetaTheory.MultiLevelApprox
