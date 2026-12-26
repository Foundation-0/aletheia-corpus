/- Reading edition
Computes transferred indicator weights on paired and unpaired coordinates, bounds the
transferred amount, and recovers scaled indicators by subtracting and capping weights.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.P.PathApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

namespace IndicatorTransferBounds

variable {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}

theorem scaled_indicator_weights_apply (α : σ) (j : ℕ) (c : ℤ) :
    scaledIndicatorWeights A f α j c = if j < f α c then A else 0 := by
  simp only [scaledIndicatorWeights, scaleWeights2, WeightSystem.indicatorBelow]
  split_ifs <;> simp

theorem transferred_indicator_weights_up (π : Pl) (j : ℕ) (c : ℤ) :
    transferredIndicatorWeights e h η lam A f (e.up π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then A - PairDecomposition.squareInterp h η lam c
      else if j < f (e.up π) c then A else 0 := by
  simp only [transferredIndicatorWeights, PairDecomposition.transferPairedWeights]
  rw [show e.symm (e.up π) = Sum.inl (π, 0) from e.symm_apply_apply _]
  simp only [scaled_indicator_weights_apply]
  split_ifs <;> simp_all

theorem transferred_indicator_weights_lo (π : Pl) (j : ℕ) (c : ℤ) :
    transferredIndicatorWeights e h η lam A f (e.lo π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then PairDecomposition.squareInterp h η lam c
      else if j < f (e.lo π) c then A else 0 := by
  simp only [transferredIndicatorWeights, PairDecomposition.transferPairedWeights]
  rw [show e.symm (e.lo π) = Sum.inl (π, 1) from e.symm_apply_apply _]
  simp only [scaled_indicator_weights_apply]
  split_ifs <;> simp_all

theorem transferred_indicator_weights_rest (ι : Rest) (j : ℕ) (c : ℤ) :
    transferredIndicatorWeights e h η lam A f (e (Sum.inr ι)) j c = if j < f (e (Sum.inr ι)) c then A else 0 := by
  simp only [transferredIndicatorWeights, PairDecomposition.transferPairedWeights, Equiv.symm_apply_apply]
  exact scaled_indicator_weights_apply _ _ _

theorem index_bounds_of_strict_height_gap (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {π : Pl} {c : ℤ}
    (hc : f (e.lo π) c < f (e.up π) c) : k₀ ≤ c ∧ c < k₁ := by
  have hA : A ≠ 0 := by
    intro h0
    have := hH.hHalfLeA
    rw [h0] at this
    norm_num at this
  refine (hH.ok (e.up π)).2.2.2 (f (e.lo π) c) c ?_
  rw [scaled_indicator_weights_apply, if_pos hc]
  exact hA

theorem level_le_bound (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (PairDecomposition.squareInterp h η lam c : ℝ) ≤ 1.9 * h / lam := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.t_pos
  have hh : 0 < h := lt_of_lt_of_le ht hH.heightBound7
  have hLamLowerBound : 0 < lam := by linarith [hH.hScaleBound32]
  have hc1 : (c : ℝ) + 1 ≤ k₁ := by
    have := Int.add_one_le_iff.mpr hc
    exact_mod_cast this
  have hExpRatioBound : Real.exp ((c + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc1 hH.etaPos.le)) hH.ratio
  unfold PairDecomposition.squareInterp
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [div_le_div_iff_of_pos_right hLamLowerBound]
  nlinarith

theorem square_interp_le_one_eighth (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (PairDecomposition.squareInterp h η lam c : ℝ) ≤ 1 / 8 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.t_pos
  have hh : 0 < h := lt_of_lt_of_le ht hH.heightBound7
  have hLamLowerBound : 0 < lam := by linarith [hH.hScaleBound32]
  have h1 := level_le_bound hH hc
  have h2 : 1.9 * h / lam ≤ 1 / 8 := by
    rw [div_le_iff₀ hLamLowerBound]
    linarith [hH.hScaleBound32]
  linarith

theorem square_interp_le_amplitude_and_one (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    PairDecomposition.squareInterp h η lam c ≤ A ∧ PairDecomposition.squareInterp h η lam c ≤ 1 := by
  have h1 := square_interp_le_one_eighth hH hc
  have h2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.hHalfLeA
  constructor
  · rw [← NNReal.coe_le_coe]
    linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith

theorem square_interp_le_threshold (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) {θ : ℝ≥0}
    (hθ : 2 * h / lam ≤ θ) : PairDecomposition.squareInterp h η lam c ≤ θ := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.t_pos
  have hh : 0 < h := lt_of_lt_of_le ht hH.heightBound7
  have hLamLowerBound : 0 < lam := by linarith [hH.hScaleBound32]
  have h1 := level_le_bound hH hc
  have h2 : 1.9 * h / lam ≤ 2 * h / lam := by
    rw [div_le_div_iff_of_pos_right hLamLowerBound]
    linarith
  rw [← NNReal.coe_le_coe]
  linarith

end IndicatorTransferBounds

theorem transferred_weights_within_bounds {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (α : σ) :
    (transferredIndicatorWeights e h η lam A f α).withinBounds m k₀ k₁ := by
  obtain ⟨x, rfl⟩ := e.surjective α
  have hA1 : A ≤ 1 := hH.a_le_one
  have hANeZero : A ≠ 0 := by
    intro h0
    have := hH.hHalfLeA
    rw [h0] at this
    norm_num at this
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show (transferredIndicatorWeights e h η lam A f (e.up π)).withinBounds m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c hNonzero => ?_⟩
      · rw [IndicatorTransferBounds.transferred_indicator_weights_up, IndicatorTransferBounds.transferred_indicator_weights_up]
        have := hH.pairStepBounds π c
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact tsub_le_self | (exfalso; omega)
      · rw [IndicatorTransferBounds.transferred_indicator_weights_up]
        split_ifs
        · exact tsub_le_self.trans hA1
        · exact hA1
        · exact zero_le_one
      · rw [IndicatorTransferBounds.transferred_indicator_weights_up]
        have h1 := hH.stage_identity (e.up π) c
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [IndicatorTransferBounds.transferred_indicator_weights_up] at hNonzero
        split_ifs at hNonzero with h1 h2
        · exact IndicatorTransferBounds.index_bounds_of_strict_height_gap hH h1.2
        · exact (hH.ok (e.up π)).2.2.2 j c (by rw [IndicatorTransferBounds.scaled_indicator_weights_apply, if_pos h2]; exact hANeZero)
        · exact absurd rfl hNonzero
    · show (transferredIndicatorWeights e h η lam A f (e.lo π)).withinBounds m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c hNonzero => ?_⟩
      · rw [IndicatorTransferBounds.transferred_indicator_weights_lo, IndicatorTransferBounds.transferred_indicator_weights_lo]
        have := hH.pairStepBounds π c
        have hφA : f (e.lo π) c < f (e.up π) c → PairDecomposition.squareInterp h η lam c ≤ A :=
          fun hc => (IndicatorTransferBounds.square_interp_le_amplitude_and_one hH (IndicatorTransferBounds.index_bounds_of_strict_height_gap hH hc).2).1
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact hφA (by omega) | (exfalso; omega)
      · rw [IndicatorTransferBounds.transferred_indicator_weights_lo]
        split_ifs with h1
        · exact (IndicatorTransferBounds.square_interp_le_amplitude_and_one hH (IndicatorTransferBounds.index_bounds_of_strict_height_gap hH h1.2).2).2
        · exact hA1
        · exact zero_le_one
      · rw [IndicatorTransferBounds.transferred_indicator_weights_lo]
        have h1 := hH.stage_identity (e.up π) c
        have h2 := (hH.pairStepBounds π c).1
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [IndicatorTransferBounds.transferred_indicator_weights_lo] at hNonzero
        split_ifs at hNonzero with h1 h2
        · exact IndicatorTransferBounds.index_bounds_of_strict_height_gap hH h1.2
        · exact (hH.ok (e.lo π)).2.2.2 j c (by rw [IndicatorTransferBounds.scaled_indicator_weights_apply, if_pos h2]; exact hANeZero)
        · exact absurd rfl hNonzero
  · have hInrValueEq : transferredIndicatorWeights e h η lam A f (e (Sum.inr ι)) = scaledIndicatorWeights A f (e (Sum.inr ι)) := by
      funext j c
      rw [IndicatorTransferBounds.transferred_indicator_weights_rest, IndicatorTransferBounds.scaled_indicator_weights_apply]
    rw [hInrValueEq]
    exact hH.ok _

theorem capped_excess_transferred_eq_scaled {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : PairDecomposition Pl Rest σ}
    {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {θ : ℝ≥0} (hθ : 2 * h / lam ≤ θ) (hA : 2 * θ ≤ A) :
    cappedWeights (A - 2 * θ) (excessWeights θ (transferredIndicatorWeights e h η lam A f)) = scaledIndicatorWeights (A - 2 * θ) f := by
  have hThetaLeTwice : θ ≤ 2 * θ := le_mul_of_one_le_left (by positivity) one_le_two
  have hmid : A - 2 * θ ≤ A - θ := tsub_le_tsub_left hThetaLeTwice A
  funext α j c
  obtain ⟨x, rfl⟩ := e.surjective α
  simp only [cappedWeights, excessWeights]
  rw [IndicatorTransferBounds.scaled_indicator_weights_apply]
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show min (transferredIndicatorWeights e h η lam A f (e.up π) j c - θ) (A - 2 * θ) =
        if j < f (e.up π) c then A - 2 * θ else 0
      rw [IndicatorTransferBounds.transferred_indicator_weights_up]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_pos (by omega)]
        have hφ := IndicatorTransferBounds.square_interp_le_threshold hH (IndicatorTransferBounds.index_bounds_of_strict_height_gap hH hs.2).2 hθ
        refine min_eq_right ?_
        rw [tsub_tsub, two_mul]
        exact tsub_le_tsub_left (by gcongr : PairDecomposition.squareInterp h η lam c + θ ≤ θ + θ) A
      · rw [if_neg hs]
        by_cases hj : j < f (e.up π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
    · show min (transferredIndicatorWeights e h η lam A f (e.lo π) j c - θ) (A - 2 * θ) =
        if j < f (e.lo π) c then A - 2 * θ else 0
      rw [IndicatorTransferBounds.transferred_indicator_weights_lo]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_neg (by omega)]
        have hφ := IndicatorTransferBounds.square_interp_le_threshold hH (IndicatorTransferBounds.index_bounds_of_strict_height_gap hH hs.2).2 hθ
        rw [tsub_eq_zero_of_le hφ]
        exact min_eq_left (by positivity)
      · rw [if_neg hs]
        by_cases hj : j < f (e.lo π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
  · rw [IndicatorTransferBounds.transferred_indicator_weights_rest]
    by_cases hj : j < f (e (Sum.inr ι)) c
    · rw [if_pos hj, if_pos hj]
      exact min_eq_right hmid
    · rw [if_neg hj, if_neg hj, zero_tsub]
      exact min_eq_left (by positivity)

end ZetaTheory.WeightedStepFiberCompatibility
