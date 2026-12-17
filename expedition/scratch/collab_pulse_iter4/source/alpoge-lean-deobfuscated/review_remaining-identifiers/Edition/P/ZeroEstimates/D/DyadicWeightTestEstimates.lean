/- Reading edition
Combines dyadic scale selection, logarithmic bounds and inverse power estimates to compare
two stage evaluations with an explicit additive error.
-/

module
public import P.ZeroEstimates.R.RectangleChangesAndResidueMixtures
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.ZeroEstimates.G.GaussianTruncationLocalApproximation
public import P.ZeroEstimates.P.ProgressionFiberHeightComparison
public import P.ZeroEstimates.G.GridGeometryPadicValuationProperties
public import P.Auxiliary.B.BoundedLevelsAndHeightEstimates
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.StepComparison
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

theorem exists_pow_two_between3 {x : ℝ} (hx : 1 ≤ x) :
    ∃ K : ℕ, 1 ≤ K ∧ 4 * x < 2 ^ (K + 1) ∧ (2 : ℝ) ^ (K + 1) ≤ 8 * x := by
  obtain ⟨m, hm1, hLtPowSucc⟩ := exists_nat_pow_near (show 1 ≤ 4 * x by linarith) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, ?_, hLtPowSucc, ?_⟩
  · by_contra h
    push_neg at h
    rcases Nat.lt_one_iff.mp h with rfl
    norm_num at hLtPowSucc
    linarith
  · rw [pow_succ]
    linarith

theorem four_mul_succ_le_log {x : ℝ} {K : ℕ} (h : (2 : ℝ) ^ (K + 1) ≤ 8 * x) :
    4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * x) := by
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h2
  push_cast at h2
  have hl := Real.log_two_gt_d9
  have hCardNe2 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  nlinarith

theorem power_ratio_le {x β C : ℝ} {s r t : ℕ} (hx : 0 < x) (hβ : 0 ≤ β) (hC : 6 * C ≤ x ^ r)
    (ht : t = s + 50 + r) : C * β * x ^ s / x ^ t ≤ β * (x ^ 50)⁻¹ / 6 := by
  subst ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_add, pow_add]
  have hInvMulCancel : (x ^ 50)⁻¹ * x ^ 50 = 1 := inv_mul_cancel₀ (by positivity)
  have hbs : 0 ≤ β * x ^ s := by positivity
  calc C * β * x ^ s * 6 = β * x ^ s * (6 * C) := by ring
    _ ≤ β * x ^ s * x ^ r := mul_le_mul_of_nonneg_left hC hbs
    _ = β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) := by
        rw [show β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) = β * x ^ s * x ^ r * ((x ^ 50)⁻¹ * x ^ 50) by ring,
          hInvMulCancel, mul_one]

theorem weight_test_cost_bound {x β : ℝ} (hx : 100 ≤ x) (hβ : 0 ≤ β) :
    16 * β * x ^ 9 / x ^ 60 + 8 * β * x ^ 6 / x ^ 270 + 24 * β * x ^ 0 / x ^ 870 ≤ β * x ^ (-50 : ℤ) / 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have e1 := power_ratio_le (C := 16) (s := 9) (r := 1) (t := 60) hx0 hβ (by rw [pow_one]; linarith) rfl
  have e2 := power_ratio_le (C := 8) (s := 6) (r := 214) (t := 270) hx0 hβ
    (by have := le_self_pow₀ hx1 (show (214 : ℕ) ≠ 0 by norm_num); linarith) rfl
  have hAuxIneq := power_ratio_le (C := 24) (s := 0) (r := 820) (t := 870) hx0 hβ
    (by
      have h2 := pow_le_pow_right₀ hx1 (show 2 ≤ 820 by norm_num)
      nlinarith) rfl
  have hz : x ^ (-50 : ℤ) = (x ^ 50)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hz]
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem frobeniusScore_step_comparison {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
    {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers)
    (FrobeniusProjectiveFiltration : IntegerShiftWitness transfer16 ∅) (hScale26 : w.HasBalancedWitness c sc g) (hc : 1000 ≤ c) (cardBound : ℝ) (hT : sc.T = cardBound ^ 30)
    (hHundredLeCard : 100 ≤ cardBound) (hβ : cardBound ^ 39 ≤ g.β) (hLogBetaLeT : Real.log g.β ≤ sc.T) (p : Place2 L) (hP : (underlyingPrime p : ℝ) ≤ cardBound) (hActivityEqBeta : transfer16.betaScale2 = g.β)
    (z : w.W.M.F) (hz : InAdaptedPathRange w.toLocalExpansionData z) (hzNormBound : norm2 z ≤ g.β * cardBound ^ 3) (xs : ℕ → w.W.M.F)
    (hxs : ∀ u : ℕ, (u : ℝ) ≤ 8 * underlyingPrime p * g.β * sc.T ^ 2 →
      dist (((FrobeniusProjectiveFiltration.k : ℝ≥0))⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((u : 𝓞 L) : L), 1)).center2) (transfer16.betaScale2.toNNReal • xs u) ≤ g.β / sc.T ^ 9)
    (hxn : ∀ u, norm2 (xs u) ≤ cardBound ^ 3) :
    ∃ u₀ u₁ : ℕ, u₀ % underlyingPrime p = 0 ∧ u₁ % underlyingPrime p = 1 ∧ (u₀ : ℝ) ≤ 8 * underlyingPrime p * g.β * sc.T ^ 2 ∧
      (u₁ : ℝ) ≤ 8 * underlyingPrime p * g.β * sc.T ^ 2 ∧
      (w.stageFactor p).b (xs u₀) ((w.stageFactor p).nu2 z) ≤ (w.stageFactor p).b (xs u₁) ((w.stageFactor p).nu2 z) +
        6 * Real.log (8 * g.β * sc.T ^ 2) * max transfer16.D₁ 0 / g.β + g.β * cardBound ^ (-50 : ℤ) / 2 := by
  classical
  have hm : mass2 (w.W.M.Sub Unit) = 1 := (w.stageFactor p).mass_eq_one
  have hCardPos : 0 < cardBound := by linarith
  have hOneLeCard : (1 : ℝ) ≤ cardBound := by linarith
  have hCardLeT : cardBound ≤ sc.T := by rw [hT]; exact le_self_pow₀ hOneLeCard (by norm_num)
  have hOneLeT : (1 : ℝ) ≤ sc.T := hOneLeCard.trans hCardLeT
  have hBetaPos : 0 < g.β := g.betaPos
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeCard).trans hβ
  have hOneLeBetaTSq : 1 ≤ g.β * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le hOneLeBeta (one_le_pow₀ hOneLeT)
  have ha0 : 0 < g.β * sc.T ^ 2 := by linarith
  obtain ⟨n, hnProp, hnb, hnd⟩ := GaussianTruncationApproximation.exists_bounded_near_stage_realized w.toLocalExpansionData p hz
    (a := (g.β * sc.T ^ 2).toNNReal) (by simpa using ha0)
  rw [Real.coe_toNNReal _ ha0.le] at hnb hnd
  set D := 4 * norm2 z ^ 2 / (g.β * sc.T ^ 2) with hDDef
  have hNormNonneg : 0 ≤ norm2 z := dist_nonneg
  have hD0 : 0 ≤ D := by positivity
  have hTSqEq : sc.T ^ 2 = cardBound ^ 60 := by rw [hT]; ring
  have hD : D ≤ 4 * g.β * cardBound ^ 6 / cardBound ^ 60 := by
    have hz2 : norm2 z ^ 2 ≤ (g.β * cardBound ^ 3) ^ 2 := pow_le_pow_left₀ hNormNonneg hzNormBound 2
    rw [hDDef, ← hTSqEq, div_le_div_iff₀ ha0 (by positivity)]
    have h4 : 4 * norm2 z ^ 2 * sc.T ^ 2 ≤ 4 * (g.β * cardBound ^ 3) ^ 2 * sc.T ^ 2 := by gcongr
    linarith [h4, show 4 * (g.β * cardBound ^ 3) ^ 2 * sc.T ^ 2 = 4 * g.β * cardBound ^ 6 * (g.β * sc.T ^ 2) by ring]
  have hDLeBeta : D ≤ g.β * cardBound ^ 6 := by
    have hFourLePow : (4 : ℝ) ≤ cardBound ^ 60 := by
      have := le_self_pow₀ hOneLeCard (show (60 : ℕ) ≠ 0 by norm_num); linarith
    have : 4 * g.β * cardBound ^ 6 / cardBound ^ 60 ≤ g.β * cardBound ^ 6 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ g.β * cardBound ^ 6 := by positivity
      nlinarith
    linarith
  have hno : dist n ImportedChain.o ≤ D + g.β * cardBound ^ 3 := by
    have h1 := dist_triangle n ((w.stageFactor p).nu2 z) ImportedChain.o
    rw [(w.stageFactor p).dist_center_origin z] at h1
    have h2 := Filtration2.norm_truncation_le hm z
    linarith
  obtain ⟨K, hK1, hK2, hKBound⟩ := exists_pow_two_between3 hOneLeBetaTSq
  obtain ⟨ib, hib⟩ := ZeroEstimates.Field.SlopeEstimates.exists_dimension_realization (w.matrixBlock p)
  have hPp : (underlyingPrime p).Prime := p.1.P.2
  have hStageProp : (w.stageFactor p).T.isPadicScaling (underlyingPrime p) := (w.matrixBlock p).place_tree_compatible
  obtain ⟨j₀, hJZero, j₁, hj₁, hJCombo⟩ := ZeroEstimates.Field.SlopeEstimates.exists_fiber_height_le_shift_add (w.stageFactor p) ib (fun S => hib Unit S) hPp hStageProp
    hK1 n hnProp hnb (by linarith) FrobeniusProjectiveFiltration.D.supportFiltration 0 1
  have hFiberCast : ∀ u : ℕ, FrobeniusProjectiveFiltration.D.supportFiltration.eval2 ((((u : ℤ)) : L), 1) = FrobeniusProjectiveFiltration.D.supportFiltration.eval2 ((((u : 𝓞 L)) : L), 1) := by
    intro u
    rw [show (((u : ℤ)) : L) = (((u : 𝓞 L)) : L) by simp]
  have c0 : ((0 : ℤ) + (underlyingPrime p : ℤ) * (j₀ : ℤ)) = ((underlyingPrime p * j₀ : ℕ) : ℤ) := by push_cast; ring
  have c1 : ((1 : ℤ) + (underlyingPrime p : ℤ) * (j₁ : ℤ)) = ((1 + underlyingPrime p * j₁ : ℕ) : ℤ) := by push_cast; ring
  rw [c0, c1, hFiberCast, hFiberCast] at hJCombo
  have hTwoLeP : (2 : ℝ) ≤ underlyingPrime p := by exact_mod_cast hPp.two_le
  have hTwoPowEq : (2 : ℝ) ^ (K + 1) = 4 * 2 ^ (K - 1) := by
    rw [show K + 1 = (K - 1) + 2 by omega, pow_add]; ring
  have h2K : (2 : ℝ) ^ (K - 1) ≤ 2 * (g.β * sc.T ^ 2) := by linarith
  have hPa : 0 ≤ (underlyingPrime p : ℝ) * (g.β * sc.T ^ 2) := by positivity
  have hTwoLePBeta : 2 ≤ (underlyingPrime p : ℝ) * (g.β * sc.T ^ 2) := by nlinarith
  have hu0 : ((underlyingPrime p * j₀ : ℕ) : ℝ) ≤ 8 * underlyingPrime p * g.β * sc.T ^ 2 := by
    have hj : (j₀ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hJZero
    have := mul_le_mul_of_nonneg_left (show (j₀ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ underlyingPrime p by linarith)
    push_cast
    nlinarith
  have hu1 : ((1 + underlyingPrime p * j₁ : ℕ) : ℝ) ≤ 8 * underlyingPrime p * g.β * sc.T ^ 2 := by
    have hj : (j₁ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hj₁
    have := mul_le_mul_of_nonneg_left (show (j₁ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ underlyingPrime p by linarith)
    push_cast
    nlinarith
  have hk : (sc.T ^ 60 : ℝ) ≤ FrobeniusProjectiveFiltration.k := by rw [FrobeniusProjectiveFiltration.hk]; exact Nat.le_ceil _
  have hCardNe2 : (0 : ℝ) < FrobeniusProjectiveFiltration.k := lt_of_lt_of_le (by positivity) hk
  have hbs : ∀ (ξ : ℝ≥0) (y : w.W.M.F) (m : (w.stageFactor p).T.toMeasuredLattice.X),
      (w.stageFactor p).b (ξ • y) m = ξ * (w.stageFactor p).b y m := by
    intro ξ y m
    simpa using (w.stageFactor p).busemann_smul_shift ξ 0 y m
  have hBEq : ∀ (y : w.W.M.F) (m : (w.stageFactor p).T.toMeasuredLattice.X), (w.stageFactor p).b y.center2 m = (w.stageFactor p).b y m := by
    intro y m
    have h' := (w.stageFactor p).busemann_smul_shift 1 (-y.mean2) y m
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'
  have hY : ∀ u : ℕ, (u : ℝ) ≤ 8 * underlyingPrime p * g.β * sc.T ^ 2 →
      dist (xs u) ((g.β.toNNReal)⁻¹ • (((FrobeniusProjectiveFiltration.k : ℝ≥0))⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((u : 𝓞 L) : L), 1)).center2)) ≤
        (sc.T ^ 9)⁻¹ := by
    intro u hu
    have h1 := hxs u hu
    rw [hActivityEqBeta] at h1
    have hb' : g.β.toNNReal ≠ 0 := by simpa using hBetaPos
    have hNonzero := hBetaPos.ne'
    rw [← inv_smul_smul₀ hb' (xs u), AuxiliaryTheory.MetricCone.dist_smul_smul2, dist_comm, NNReal.coe_inv,
      Real.coe_toNNReal _ hBetaPos.le]
    calc g.β⁻¹ * dist _ _ ≤ g.β⁻¹ * (g.β / sc.T ^ 9) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp
  have hBSmulEq : ∀ u : ℕ,
      (w.stageFactor p).b ((g.β.toNNReal)⁻¹ • (((FrobeniusProjectiveFiltration.k : ℝ≥0))⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((u : 𝓞 L) : L), 1)).center2)) n =
        g.β⁻¹ * ((FrobeniusProjectiveFiltration.k : ℝ)⁻¹ * (w.stageFactor p).b (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((u : 𝓞 L) : L), 1)) n) := by
    intro u
    rw [hbs, hbs, hBEq, NNReal.coe_inv, Real.coe_toNNReal _ hBetaPos.le, NNReal.coe_inv, NNReal.coe_natCast]
  have hR : ∀ u : ℕ, |(w.stageFactor p).b (xs u) n - (w.stageFactor p).b (xs u) ((w.stageFactor p).nu2 z)| ≤
      2 * cardBound ^ 3 * D := by
    intro u
    refine ((w.stageFactor p).abs_pairing_sub_le_norm (xs u) hnProp (GaussianTruncationApproximation.volume_stageMap_zero _ z)).trans ?_
    have h3 := hxn u
    have hd := hnd
    gcongr
  have hL : ∀ u : ℕ, (u : ℝ) ≤ 8 * underlyingPrime p * g.β * sc.T ^ 2 →
      |(w.stageFactor p).b (xs u) n -
        (w.stageFactor p).b ((g.β.toNNReal)⁻¹ • (((FrobeniusProjectiveFiltration.k : ℝ≥0))⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((u : 𝓞 L) : L), 1)).center2)) n| ≤
        2 * (sc.T ^ 9)⁻¹ * (D + g.β * cardBound ^ 3) := by
    intro u hu
    refine ((w.stageFactor p).abs_pairing_sub_le_dist _ _ hnProp).trans ?_
    have h3 := hY u hu
    gcongr
  have hDegreeLe : FrobeniusProjectiveFiltration.D.supportFiltration.degree4 ≤ (FrobeniusProjectiveFiltration.k : ℝ) * max transfer16.D₁ 0 + FrobeniusProjectiveFiltration.err := by
    have := mul_le_mul_of_nonneg_left (le_max_left transfer16.D₁ 0) hCardNe2.le
    linarith [FrobeniusProjectiveFiltration.degree_le2]
  have hKLeLog : 4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) := by
    have := four_mul_succ_le_log hKBound
    rwa [← mul_assoc] at this
  have hLogLeT : Real.log (8 * g.β * sc.T ^ 2) ≤ 4 * sc.T := by
    have hEightBetaPos : (0 : ℝ) < 8 * g.β := by positivity
    rw [Real.log_mul hEightBetaPos.ne' (by positivity), Real.log_mul (by norm_num) hBetaPos.ne', Real.log_pow]
    have hLogEight := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    have hLogTLe2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < sc.T by linarith)
    push_cast
    linarith
  have hScaledBound : g.β⁻¹ * ((FrobeniusProjectiveFiltration.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * FrobeniusProjectiveFiltration.D.supportFiltration.degree4)) ≤
      6 * Real.log (8 * g.β * sc.T ^ 2) * max transfer16.D₁ 0 / g.β + 24 * g.β * cardBound ^ 0 / cardBound ^ 870 := by
    have hFourKNonneg : (0 : ℝ) ≤ 4 * ((K : ℝ) + 1) := by positivity
    have hNonzero := hBetaPos.ne'
    have hPosNe := hCardNe2.ne'
    have hScaledBound2 : g.β⁻¹ * ((FrobeniusProjectiveFiltration.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * FrobeniusProjectiveFiltration.D.supportFiltration.degree4)) ≤
        g.β⁻¹ * ((FrobeniusProjectiveFiltration.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((FrobeniusProjectiveFiltration.k : ℝ) * max transfer16.D₁ 0 + FrobeniusProjectiveFiltration.err))) := by
      gcongr
    have hExpandEq : g.β⁻¹ * ((FrobeniusProjectiveFiltration.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((FrobeniusProjectiveFiltration.k : ℝ) * max transfer16.D₁ 0 + FrobeniusProjectiveFiltration.err))) =
        4 * ((K : ℝ) + 1) * max transfer16.D₁ 0 / g.β + 4 * ((K : ℝ) + 1) * FrobeniusProjectiveFiltration.err / (g.β * FrobeniusProjectiveFiltration.k) := by
      field_simp
    have step3 : 4 * ((K : ℝ) + 1) * max transfer16.D₁ 0 / g.β ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * max transfer16.D₁ 0 / g.β := by
      have := le_max_right transfer16.D₁ 0
      gcongr
    have step4 : 4 * ((K : ℝ) + 1) * FrobeniusProjectiveFiltration.err / (g.β * FrobeniusProjectiveFiltration.k) ≤ 24 * g.β * cardBound ^ 0 / cardBound ^ 870 := by
      have hKLeT : 4 * ((K : ℝ) + 1) ≤ 24 * sc.T := by linarith
      have hnum : 4 * ((K : ℝ) + 1) * FrobeniusProjectiveFiltration.err ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) :=
        mul_le_mul hKLeT FrobeniusProjectiveFiltration.graded_piece_map_le FrobeniusProjectiveFiltration.hErrNonneg6 (by positivity)
      have hden : g.β * sc.T ^ 60 ≤ g.β * FrobeniusProjectiveFiltration.k := mul_le_mul_of_nonneg_left hk hBetaPos.le
      calc 4 * ((K : ℝ) + 1) * FrobeniusProjectiveFiltration.err / (g.β * FrobeniusProjectiveFiltration.k) ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) / (g.β * sc.T ^ 60) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 24 * g.β * cardBound ^ 0 / cardBound ^ 870 := by
            have hCardNe := hCardPos.ne'
            have hTThirtyEq : sc.T ^ 30 = cardBound ^ 900 := by rw [hT]; ring
            have hTSixtyEq : sc.T ^ 60 = cardBound ^ 1800 := by rw [hT]; ring
            rw [hTThirtyEq, hTSixtyEq, hT]
            field_simp
    linarith
  have hDBound : 4 * cardBound ^ 3 * D ≤ 16 * g.β * cardBound ^ 9 / cardBound ^ 60 := by
    calc 4 * cardBound ^ 3 * D ≤ 4 * cardBound ^ 3 * (4 * g.β * cardBound ^ 6 / cardBound ^ 60) := by gcongr
      _ = 16 * g.β * cardBound ^ 9 / cardBound ^ 60 := by ring
  have hInvBound : 4 * (sc.T ^ 9)⁻¹ * (D + g.β * cardBound ^ 3) ≤ 8 * g.β * cardBound ^ 6 / cardBound ^ 270 := by
    have hBetaPowMono : g.β * cardBound ^ 3 ≤ g.β * cardBound ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeCard (by norm_num)) hBetaPos.le
    calc 4 * (sc.T ^ 9)⁻¹ * (D + g.β * cardBound ^ 3) ≤ 4 * (sc.T ^ 9)⁻¹ * (2 * (g.β * cardBound ^ 6)) := by
          gcongr
          linarith
      _ = 8 * g.β * cardBound ^ 6 / cardBound ^ 270 := by
          have hTNineEq : sc.T ^ 9 = cardBound ^ 270 := by rw [hT]; ring
          rw [hTNineEq]; ring
  have hAuxBound2 := weight_test_cost_bound hHundredLeCard hBetaPos.le
  refine ⟨underlyingPrime p * j₀, 1 + underlyingPrime p * j₁, Nat.mul_mod_right _ _, ?_, hu0, hu1, ?_⟩
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hPp.one_lt
  · have hRAbsZero := abs_le.mp (hR (underlyingPrime p * j₀))
    have r1 := abs_le.mp (hR (1 + underlyingPrime p * j₁))
    have hLAbsZero := abs_le.mp (hL _ hu0)
    have l1 := abs_le.mp (hL _ hu1)
    have hBoundJZero := hBSmulEq (underlyingPrime p * j₀)
    have hBoundShifted := hBSmulEq (1 + underlyingPrime p * j₁)
    have hBetaInvNonneg : (0 : ℝ) ≤ g.β⁻¹ := by positivity
    have hki : (0 : ℝ) ≤ (FrobeniusProjectiveFiltration.k : ℝ)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJCombo hki) hBetaInvNonneg
    linarith

end ZeroEstimates.Field.Quantitative2.LowerBound.StepComparison
