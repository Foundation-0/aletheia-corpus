/- Reading edition
Combines layered weight estimates and representation bounds to construct finite frame
evaluations with controlled height, centered norm and local filtration value.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem exists_weighted_expansion_point (hR : layeredChainIndexLaws) (hG : layeredWeightEstimates) (hK' : hasBoundedWittRepresentatives) (hLemma : UniversalLocalFactorNetworkLaws)
    (hB : ProfileRenaming) (hD : representationMetricEstimates) {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ) (hK : K.Std)
    (hS : RectangleRepresentation K dep τ) (s t : SignedDigitExpansion dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.isFiniteBasic y ∧ K.UniformlyBounded y ∧ K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep s t) y (K.invLogPow 60) 100 1 ∧
      A.D y ≤ K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) + K.invLogPow 60 * K.lam * K.J ∧ norm2 y.centerByFirstMoment ≤ K.Q * K.lam ∧
      A.localFiltrationValue a.q a.Λ y ≤ 2 * K.invLogPow 9 * K.lam * K.J := by
  have hN := hK.num
  have hRAtK := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).weighted_bound_le 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.qpow_pos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.hundred_mul_pow_le_pow (by norm_num)
  obtain ⟨y, hYSpec, hrp, hYBound⟩ := hK' K hK a.F a.finiteBlockFiltration (G.wt dep s t) a.hCoordFamily
    (fun α => (a.size α).1) hRAtK.card.2.2 hsum
  have hTenPiBound : K.S.StructuralData a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.finiteBlockFiltration a.hCoordFamily hRAtK.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have hDiagonalEstimate := (hD K hN a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep s t) (G.wt dep s t) y y (K.invLogPow 60) (K.invLogPow 60)
    100 100 1 1 hTenPiBound hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.hundred_mul_pow_le_pow_nat (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hUnitWeightEstimate : K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.invLogPow 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (hLemma K hN a.F (K.indexedBlockRow (IsPlaneNorm dep))).mono _ y _ _ _ _ _ _ hrp (hN.errorBound_antitone (by norm_num))
      (by norm_num) (hN.one_le_Q_pow 10)
  have hYUnitBound := a.auxiliary_structure_of_components 1 s t y one_pos hst hUnitWeightEstimate
  simp only [Nat.cast_one, one_mul] at hYUnitBound
  have hInvLogPowLeLam : K.invLogPow 60 ≤ K.lam := (hN.errorBound_antitone (Nat.zero_le 60)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hLamLeScaled : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.hundred_le_Q, hN.eventually_lam_pos]
  have hInvLogMulLe : K.invLogPow 60 * K.lam * K.J ≤ K.invLogPow 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.eventually_lam_pos.le) hN.j_pos.le
  refine ⟨y, hrp.1.1, hYSpec, hrp, hYBound, ?_, ?_⟩
  · have := (abs_le.1 hDiagonalEstimate).2
    linarith
  · unfold LocalExpansionData.localFiltrationValue
    linarith

theorem weighted_filtration_data_construction : frameEvaluationReduction := by
  intro hR hG hK' hLemma hB hD hEstimateInput hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : SignedDigitExpansion dep → ℝ≥0, ∃ y : A.M.F, A.isFiniteBasic y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.UniformlyBounded y ∧ K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep s t) y (K.invLogPow 60) 100 1 ∧
      A.D y ≤ K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) + K.invLogPow 60 * K.lam * K.J ∧ norm2 y.centerByFirstMoment ≤ K.Q * K.lam ∧
      A.localFiltrationValue a.q a.Λ y ≤ 2 * K.invLogPow 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := exists_weighted_expansion_point hR hG hK' hLemma hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hEstimateInput K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : SignedDigitExpansion dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.invLogPow 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.invLogPow 4 * K.J) ≤ A.constrainedValue a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.one_le_invLogPow (i := 4) (by norm_num)
      linarith
  choose level2 hPairLeft2 hPairRight3 hTail18 using hl
  exact ⟨⟨x, level2, hxf, hxr, fun s t b => ⟨hPairLeft2 s t b, hPairRight3 s t b⟩, hTail18⟩⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
