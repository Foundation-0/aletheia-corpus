/- Reading edition
Proves that selected threshold counts form a unit interval model, establishes
concentration at β = 1/20, and bounds the number of selected indices.
-/

module
public import P.Zeta.S.SmallIndexThresholdCounts
public import P.Zeta.D.DyadicGridProfileLayers
public import P.Zeta.D.DyadicThresholdInitialSegments

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates ZetaTheory.MatrixExpBound ZetaTheory.SieveParams.IntegralDifferentialLift

open Classical

theorem unit_profile_eq_unit_scale {h η β : ℝ} {r : ℕ} (hh : 0 < h) (l : ℕ) : shiftedSegmentWeights h η β r l = shiftedSegmentWeights 1 η β r l :=
  unitMonomialSupport_scale_invariant hh η β r l

theorem threshold_count_le_rank (η β : ℝ) (r h₀ : ℕ) (x : Fin (segmentDegree β r + 1) × Fin (2 ^ h₀)) (k : ℤ) :
    thresholdCount η β r h₀ x k ≤ r := by
  unfold thresholdCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range r).le

theorem selected_count_le_rank (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : TaggedSmallIndex Φ β r h₀) (k : ℤ) :
    taggedThresholdCount η β r h₀ α k ≤ r :=
  threshold_count_le_rank η β r h₀ α.2.1 k

theorem selected_binary_layer_eq_shifted {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (φ : Φ)
    (i : Fin (r + 1))
    (x : SmallIndexPair β r h₀) :
    binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      shiftedWeightSystem r (taggedThresholdCount η β r h₀) (reflectedIndex φ i x) :=
  binary_layer_eq_shifted_count hh (by linarith) φ i x

theorem selected_counts_unit_interval_model {η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) :
    UnitIntervalModel η (taggedThresholdCount η β r h₀ (Φ := Φ)) := by
  intro ℓ k hNonzero
  obtain ⟨h1, h2⟩ := unit_band_exp_bounds hβ' (in_band_of_threshold_count_ne_zero hNonzero)
  exact ⟨index_nonneg_of_one_lt_exp hη (by norm_num at h1; linarith), by norm_num at h2 ⊢; linarith⟩

theorem selected_counts_concentrated {η : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 10 ^ 4) (hr : 1 ≤ r) :
    isConcentratedProfile (1 / 500) r η (taggedThresholdCount η (1 / 20) r h₀ (Φ := Φ)) := by
  refine ⟨fun ℓ k hEll hk2 => ?_, fun ℓ k hNonzero => unit_band_exp_bounds (by norm_num) (in_band_of_threshold_count_ne_zero hNonzero)⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : ((ℓ.2.1.1 : ℕ) : ℝ) ≤ 3 * r := by
    have := ℓ.2.2.1
    have hR : ((segmentDegree (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [width_one_twentieth_eq]; push_cast; ring
    linarith
  have hlv : ((ℓ.2.1.2 : ℕ) : ℝ) + 1 ≤ 2 ^ h₀ / 1400 := by
    have := ℓ.2.2.2
    linarith
  have hsub : Finset.range ⌈(r : ℝ) / 500⌉₊ ⊆ (Finset.range r).filter fun ν =>
      ((ℓ.2.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * shiftedSegmentWeights 1 η (1 / 20) r (ℓ.2.1.1 : ℕ) ν k := by
    intro ν hν
    have hNuLtRDiv : (ν : ℝ) < r / 500 := Nat.lt_ceil.mp (Finset.mem_range.mp hν)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have : (ν : ℝ) < r := by linarith
               exact_mod_cast this, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    have hP := unit_profile_central_lower_bound hη hr hl hNuLtRDiv hEll hk2
    have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
    nlinarith
  show (1 / 500) * (r : ℝ) ≤ (thresholdCount η (1 / 20) r h₀ ℓ.2.1 k : ℝ)
  unfold thresholdCount
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  have := Nat.le_ceil ((r : ℝ) / 500)
  linarith

theorem wide_unit_profile_grid_bounds {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : GridParameters Φ β r) :
    (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η x).withinBounds r k₀ (logTwoIndex η) := by
  have hl : (x.2 : ℕ) ≤ segmentDegree β r := Nat.lt_succ_iff.mp x.2.isLt
  have hBetaLeFour : β ≤ 4 := by linarith
  unfold WeightSystem.withinBounds shiftedUnitFamily
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · exact unitMonomialSupport_antitone hh η β r hl k (by omega)
  · exact unitMonomialSupport_le_one hh η hBetaLeFour r hl _ k
  · exact unitMonomialSupport_zero_of_row_ge hh η hBetaLeFour r _ (by omega) k
  · obtain ⟨h1, h2⟩ := unit_band_exp_bounds hβ' ((in_band_iff_unit_scale hh η β k).1 (in_band_of_unit_profile_ne_zero hNonzero))
    exact ⟨hk₀.trans (index_nonneg_of_one_lt_exp hη (by norm_num at h1; linarith)),
      lt_log_two_index_of_exp_lt_two hη (by norm_num at h2 ⊢; linarith)⟩

theorem selected_shifted_weights_withinBounds {η : ℝ} {r h₀ : ℕ} {Φ : Type} {k₀ : ℤ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 10 ^ 4)
    (hk₀ : k₀ ≤ 0) (α : TaggedSmallIndex Φ (1 / 20) r h₀ × Fin (r + 1)) :
    (shiftedWeightSystem r (taggedThresholdCount η (1 / 20) r h₀) α).withinBounds r k₀ (logTwoIndex η) := by
  obtain ⟨ℓ, s⟩ := α
  have hf := fun k => selected_count_le_rank η (1 / 20) r h₀ ℓ k
  have hs := s.isLt
  unfold WeightSystem.withinBounds shiftedWeightSystem WeightSystem.indicatorBelow shiftedProfile3
  dsimp only
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · split_ifs <;> simp
  · have := hf k
    split_ifs with h'
    · exfalso; omega
    · rfl
  · split_ifs at hNonzero with hj
    · have hne' : taggedThresholdCount η (1 / 20) r h₀ ℓ k ≠ 0 := by omega
      obtain ⟨h1, h2⟩ := selected_counts_unit_interval_model hη (by norm_num) (by    norm_num) ℓ k hne'
      exact ⟨hk₀.trans h1, lt_log_two_index_of_exp_lt_two hη (by norm_num       at h2 ⊢; linarith)⟩
    · exact absurd rfl hNonzero

theorem card_selected_indices_le (Φ : Type) [Fintype Φ] (β : ℝ) (r h₀ : ℕ) :
    Fintype.card (TaggedSmallIndex Φ β r h₀) ≤ Fintype.card Φ * ((segmentDegree β r + 1) * 2 ^ h₀) := by
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_left
  have := Fintype.card_le_of_injective (fun x : SmallIndexPair β r h₀ => x.1) (fun a b h => Subtype.ext h)
  simpa [Fintype.card_prod, Fintype.card_fin] using this


theorem full_card_le_mul_selected_card {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    ((segmentDegree (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ ≤ 640000 * Fintype.card (SmallIndexPair (1 / 20) r h₀) := by
  have hR := width_one_twentieth_eq r
  have hDivMulLePow : ((2 ^ h₀ / 1400 : ℕ) : ℝ) * 1400 ≤ (2 : ℝ) ^ h₀ := by
    exact_mod_cast Nat.div_mul_le_self (2 ^ h₀) 1400
  let f : Fin (3 * r + 1) × Fin (2 ^ h₀ / 1400) → SmallIndexPair (1 / 20) r h₀ := fun y =>
    ⟨(⟨y.1, by have := y.1.isLt; rw [hR]; omega⟩,
      ⟨y.2, lt_of_lt_of_le y.2.isLt (Nat.div_le_self _ _)⟩), by
      constructor
      · show ((y.1 : ℕ) : ℝ) ≤ 1 / 20 * ((segmentDegree (1 / 20) r : ℕ) : ℝ) / 20
        rw [hR]; push_cast
        have : ((y.1 : ℕ) : ℝ) ≤ 3 * r := by exact_mod_cast Nat.lt_succ_iff.mp y.1.isLt
        linarith
      · show ((y.2 : ℕ) : ℝ) + 1 ≤ 1 / 20 * 2 ^ h₀ / 70
        have : ((y.2 : ℕ) : ℝ) + 1 ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast y.2.isLt
        linarith⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun z : SmallIndexPair (1 / 20) r h₀ => (z.1.1 : ℕ)) hab
    have h2 := congrArg (fun z : SmallIndexPair (1 / 20) r h₀ => (z.1.2 : ℕ)) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hc' : ((3 * r + 1 : ℕ) : ℝ) * ((2 ^ h₀ / 1400 : ℕ) : ℝ) ≤ Fintype.card (SmallIndexPair (1 / 20) r h₀) := by
    exact_mod_cast hc
  have hPowLeMulDivNat : 2 ^ h₀ ≤ 1400 * (2 ^ h₀ / 1400) + 1399 := by
    have := Nat.div_add_mod (2 ^ h₀) 1400
    have := Nat.mod_lt (2 ^ h₀) (show 0 < 1400 by norm_num)
    omega
  have hPowLeMulDivReal : (2 : ℝ) ^ h₀ ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 := by exact_mod_cast hPowLeMulDivNat
  rw [hR]
  push_cast at hc' ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hh),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 - 2 ^ h₀)]

theorem selected_pairs_nonempty {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) : Nonempty (SmallIndexPair (1 / 20) r h₀) := by
  have h := full_card_le_mul_selected_card (r := r) hh
  have h0 : (0 : ℝ) < ((segmentDegree (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ := by positivity
  have : (0 : ℝ) < Fintype.card (SmallIndexPair (1 / 20) r h₀) := by linarith
  exact Fintype.card_pos_iff.mp (by exact_mod_cast this)

end ZetaTheory.SieveParams.towerOutputBound
