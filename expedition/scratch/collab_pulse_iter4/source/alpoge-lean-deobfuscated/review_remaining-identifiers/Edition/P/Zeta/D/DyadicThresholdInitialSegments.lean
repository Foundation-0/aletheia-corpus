/- Reading edition
Identifies dyadic threshold sets as initial segments and proves a lower bound of 1/1400
for unit profiles in a narrow central window.
-/

module
public import P.Zeta.U.UnitProfileScalingAndSupport
public import P.Zeta.D.DyadicGridProfileLayers

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates ZetaTheory.MatrixExpBound ZetaTheory.SieveParams ZetaTheory.SieveParams.IntegralDifferentialLift

theorem iff_lt_card_filter_of_downward_closed {C : ℕ → Prop} [DecidablePred C] (hC : ∀ {m n : ℕ}, m ≤ n → C n → C m) {r : ℕ}
    (hr : ∀ n, C n → n < r) (ν : ℕ) : C ν ↔ ν < ((Finset.range r).filter C).card := by
  constructor
  · intro hν
    have hs : Finset.range (ν + 1) ⊆ (Finset.range r).filter C := by
      intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (by omega) (hr ν hν), hC (by omega) hν⟩
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega
  · intro hlt
    by_contra hν
    have hs : (Finset.range r).filter C ⊆ Finset.range ν := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      by_contra hCardLe27
      exact hν (hC (by omega) hm.2)
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega

theorem dyadic_threshold_iff_lt_count {η β : ℝ} (hβ : β ≤ 4) {r h₀ : ℕ} (x : Fin (segmentDegree β r + 1) × Fin (2 ^ h₀))
    (k : ℤ) (ν : ℕ) :
    (((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * shiftedSegmentWeights 1 η β r (x.1 : ℕ) ν k) ↔ ν < thresholdCount η β r h₀ x k := by
  unfold thresholdCount
  classical
  convert iff_lt_card_filter_of_downward_closed (C := fun ν => ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * shiftedSegmentWeights 1 η β r (x.1 : ℕ) ν k)
    ?_ ?_ ν
  · intro m n hmn hn
    exact hn.trans (mul_le_mul_of_nonneg_left (unitMonomialSupport_antitone one_pos η β r (Nat.lt_succ_iff.mp x.1.isLt) k hmn) (by positivity))
  · intro n hn
    by_contra hnr
    rw [unitMonomialSupport_zero_of_row_ge one_pos η hβ r _ (not_lt.mp hnr), mul_zero] at hn
    exact absurd hn (not_le.mpr (by positivity))

theorem binary_layer_eq_shifted_count {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : β ≤ 4) (φ : Φ)
    (i : Fin (r + 1)) (x : SmallIndexPair β r h₀) :
    binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      shiftedWeightSystem r (taggedThresholdCount η β r h₀) (reflectedIndex φ i x) := by
  funext j k
  simp only [binaryDyadicLayers, shiftedUnitFamily, shiftedWeightSystem, WeightSystem.indicatorBelow, shiftedProfile3, taggedThresholdCount, reflectedIndex, unitMonomialSupport_scale_invariant hh]
  have hi := i.isLt
  have key := dyadic_threshold_iff_lt_count (η := η) hβ x.1 k ((i : ℕ) + j)
  by_cases hc : ((x.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * shiftedSegmentWeights 1 η β r (x.1.1 : ℕ) ((i : ℕ) + j) k
  · have hj : j < thresholdCount η β r h₀ x.1 k + (r - i) - r := by have := key.1 hc; omega
    simp only [hc, hj, ↓reduceIte]
  · have hj : ¬j < thresholdCount η β r h₀ x.1 k + (r - i) - r := by intro hj; exact hc (key.2 (by omega))
    simp only [hc, hj, ↓reduceIte]

theorem in_band_of_threshold_count_ne_zero {η β : ℝ} {r h₀ : ℕ} {x : Fin (segmentDegree β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (hNonzero : thresholdCount η β r h₀ x k ≠ 0) : isPeakWindow 1 η β k := by
  unfold thresholdCount at hNonzero
  obtain ⟨ν, hν⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hNonzero)
  rw [Finset.mem_filter] at hν
  refine in_band_of_unit_profile_ne_zero (r := r) (l := (x.1 : ℕ)) (ν := ν) fun h0 => ?_
  rw [h0, mul_zero] at hν
  exact absurd hν.2 (not_le.mpr (by positivity))

theorem width_one_twentieth_eq (r : ℕ) : segmentDegree (1 / 20) r = 1200 * r := by
  unfold segmentDegree
  rw [show 60 * (r : ℝ) / (1 / 20) = ((1200 * r : ℕ) : ℝ) by push_cast; ring]
  exact Nat.ceil_natCast _

theorem unit_profile_central_lower_bound {η : ℝ} (hη : 0 < η) {r l : ℕ} (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 3 * r) {ν : ℕ}
    (hν : (ν : ℝ) < r / 500) {k : ℤ} (hOneLe29 : 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η))
    (hExpLe22 : Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400)) :
    (1 : ℝ) / 1400 ≤ (shiftedSegmentWeights 1 η (1 / 20) r l ν k : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hExpStepLe : Real.exp (k * η) ≤ Real.exp ((k + 1) * η) := Real.exp_le_exp.mpr (by nlinarith)
  have hStepCondition : isPeakWindow 1 η (1 / 20) k := by
    unfold isPeakWindow scaledHeight2 gridRightEndpoint
    constructor <;> norm_num at hOneLe29 hExpLe22 ⊢ <;> linarith
  have hNuDivRLt : (ν : ℝ) / r < 1 / 500 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hNuDivRNonneg : (0 : ℝ) ≤ (ν : ℝ) / r := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hb : max 0 (1 - (ν : ℝ) / r) = 1 - (ν : ℝ) / r := max_eq_right (by linarith)
  set b := 1 - (ν : ℝ) / r with hBEq4
  have hb1 : 998 / 1000 ≤ b := by linarith
  have hb2 : b ≤ 1 := by linarith
  have hR : ((segmentDegree (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [width_one_twentieth_eq]; push_cast; ring
  have hρ : ((shiftedLevelCount (1 / 20) r : ℕ) : ℝ) = 1202 * r := by
    simp only [shiftedLevelCount, width_one_twentieth_eq]; push_cast; ring
  have hθ : segmentOffset (1 / 20) r = (2 - 1 / 20 / 2) * (1200 * r) / (3 * (1202 * r)) := by
    unfold segmentOffset; rw [hR, hρ]
  set μ := gridRightEndpoint 1 η k with hMuDef2
  have hμ1 : 13965 / 10000 ≤ μ := by simp only [hMuDef2, gridRightEndpoint]; norm_num at hOneLe29 ⊢; linarith
  have hMuUpper : μ ≤ 14035 / 10000 := by simp only [hMuDef2, gridRightEndpoint]; norm_num at hExpLe22 ⊢; linarith
  have hG : 138 / 100 ≤ 6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ := by
    rcases min_cases (7 / 5 * 1 * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hG' : 138 / 100 ≤ max 0 (6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ) :=
    hG.trans (le_max_right _ _)
  have hRPos : (0 : ℝ) < r := by linarith
  have hDiffLower : (1 : ℝ) / 1400 ≤ rampProfileValue 1 (1 / 20) r b (r * b) l μ - segmentOffset (1 / 20) r := by
    rw [hθ]
    unfold rampProfileValue scaledHeight2
    rw [hR, hρ]
    have hGScaledLe := mul_le_mul_of_nonneg_right hG' (by linarith : (0 : ℝ) ≤ 1200 * r / 2 - l)
    have hMulBLower : 998 / 1000 * (r : ℝ) ≤ r * b := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have e1 : (2 - 1 / 20 / 2) * (1200 * (r : ℝ)) / (3 * (1202 * r)) = 79 * 400 / (40 * 1202) := by
      field_simp; ring
    rw [e1]
    nlinarith
  unfold shiftedSegmentWeights
  simp only [hStepCondition, ↓reduceIte]
  rw [hb, Real.coe_toNNReal _ (by linarith)]
  exact hDiffLower

end ZetaTheory.SieveParams.towerOutputBound
