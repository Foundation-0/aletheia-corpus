/- Reading edition
Builds an equivalence tagging level-indexed and base coordinates, computes shifted weights
and dyadic moduli on tagged entries, and bounds top scale index and shifted weight sums.
-/

module
public import P.Zeta.E.ExponentialGridWeightEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction.TaggedLevelReindexing
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.ProfileFamilyConstruction

def tagLevelEquiv (N r M' : ℕ) : (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin M') ≃ (Fin N × Fin M') × Fin (r + 1) where
  toFun := Sum.elim (fun a => ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩)) (fun b => (b, 0))
  invFun := fun c => if hc : (c.2 : ℕ) = 0 then Sum.inr c.1
    else Sum.inl (c.1.1, ⟨r - (c.2 : ℕ), by have := c.2.2; omega⟩, c.1.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, u⟩)
    · have hk := k.2
      have h1 : r - (k : ℕ) ≠ 0 := by omega
      have h2 : r - (r - (k : ℕ)) = k := by omega
      simp [h1, h2]
    · simp
  right_inv := by
    rintro ⟨⟨t, u⟩, s⟩
    by_cases hs : (s : ℕ) = 0
    · have h0 : s = 0 := Fin.ext hs
      subst h0
      simp
    · have := s.2
      have h2 : r - (r - (s : ℕ)) = s := by omega
      simp [hs, h2]

theorem tagLevelEquiv_inl {N r M' : ℕ} (a : Fin N × Fin r × Fin M') :
    tagLevelEquiv N r M' (Sum.inl a) = ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩) := rfl

theorem shiftedWeight_inl {N r M' : ℕ} (g : Fin N → ℤ → ℕ) (a : Fin N × Fin r × Fin M') :
    shiftedWeightSystem r (fun α : Fin N × Fin M' => g α.1) (tagLevelEquiv N r M' (Sum.inl a)) =
      WeightSystem.indicatorBelow fun k => g a.1 k - (a.2.1 : ℕ) := by
  have hk := a.2.1.2
  rw [tagLevelEquiv_inl]
  unfold shiftedWeightSystem shiftedProfile3
  congr 1
  funext k
  show g a.1 k + (r - (a.2.1 : ℕ)) - r = g a.1 k - (a.2.1 : ℕ)
  omega

theorem dyadicModulus_inl {N r M' : ℕ} (e₀ stages : ℕ) (a : Fin N × Fin r × Fin M') :
    dyadicModulus r (plateauExponents e₀ stages) (tagLevelEquiv N r M' (Sum.inl a)) = 2 ^ stages := by
  have hk := a.2.1.2
  have h1 : r - (a.2.1 : ℕ) ≠ 0 := by omega
  rw [tagLevelEquiv_inl]
  show 2 ^ (if r - (a.2.1 : ℕ) = 0 then e₀ else stages) = 2 ^ stages
  simp [h1]

theorem shiftedWeight_withinBounds {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (hAdmissible22 : UnitIntervalModel η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (shiftedWeightSystem m f α).withinBounds m 0 (topScaleIndex η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold WeightSystem.withinBounds shiftedWeightSystem shiftedProfile3 WeightSystem.indicatorBelow
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hJEq
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt hJEq h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs <;> simp
  · intro j k hj
    dsimp only
    have hfAtIndex := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k hIdx
    dsimp only at hIdx
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at hIdx
    have hFNe : f α.1 k ≠ 0 := by omega
    obtain ⟨hkReal, hExp⟩ := hAdmissible22 α.1 k hFNe
    refine ⟨hkReal, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) hExp
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold topScaleIndex
    exact Int.lt_ceil.mpr (by linarith)

theorem log_cutoff_nonneg {η : ℝ} (hη : 0 < η) : 0 ≤ topScaleIndex η := by
  unfold topScaleIndex
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem topScale_mul_le_one {η : ℝ} (hη : 0 < η) (hEtaLeOneHundredth : η ≤ 1 / 100) : (topScaleIndex η : ℝ) * η ≤ 1 := by
  unfold topScaleIndex
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  calc (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
    _ = Real.log 1.8 + η := by field_simp
    _ ≤ 1 := by linarith

theorem shiftedWeight_le_three_mul {η : ℝ} (hη : 0 < η) (hEtaLeOneHundredth : η ≤ 1 / 100) {m : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ)
    (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) ≤ 3 * m := by
  have hd : ∀ k, shiftedProfile3 m f α k ≤ m := fun k => by
    unfold shiftedProfile3
    have := hf α.1 k
    have := α.2.isLt
    omega
  have hIndexNonneg := log_cutoff_nonneg hη
  have hIndexBound := topScale_mul_le_one hη hEtaLeOneHundredth
  have hc : (((topScaleIndex η).toNat : ℕ) : ℝ) = (topScaleIndex η : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hIndexNonneg
  have hsum := GridWeightEstimates.sum_eq_total η (topScaleIndex η).toNat
  rw [Int.toNat_of_nonneg hIndexNonneg, hc] at hsum
  have he : Real.exp ((topScaleIndex η : ℝ) * η) ≤ 3 :=
    (Real.exp_le_exp.mpr hIndexBound).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  unfold shiftedWeightSystem
  rw [GridWeightEstimates.indicator_weight_eq_sum _ η m 0 (topScaleIndex η) hd]
  calc ∑ k ∈ Finset.Ico 0 (topScaleIndex η), (shiftedProfile3 m f α k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ k ∈ Finset.Ico 0 (topScaleIndex η), (m : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd k) (GridWeightEstimates.exp_grid_increment_nonneg hη.le k)
    _ = m * (Real.exp ((topScaleIndex η : ℝ) * η) - 1) := by rw [← Finset.mul_sum, hsum]
    _ ≤ 3 * m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith

theorem weighted_sum_le_card_mul_bound {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η) (hEtaLeOneHundredth : η ≤ 1 / 100) {m : ℕ} {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (hf : ∀ ℓ k, f ℓ k ≤ m) (e : ℕ → ℕ) (E L : ℝ) (hL : ∀ s, (e s : ℝ) * Real.log 2 ≤ L) :
    stageDegreeBound2 h η m f e E ≤ h * (Fintype.card (Λ × Fin (m + 1)) * (3 * m * L + E)) := by
  unfold stageDegreeBound2
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLNonneg : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg _) hLogTwoNonneg) (hL 0)
  have hWeightedLogTwoLe : ∀ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * e α.2 * Real.log 2 ≤ 3 * m * L := by
    intro α
    have h1 := shiftedWeight_le_three_mul hη hEtaLeOneHundredth f hf α
    have h3 : 0 ≤ (e α.2 : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hLogTwoNonneg
    calc WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * e α.2 * Real.log 2
        = WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * ((e α.2 : ℝ) * Real.log 2) := by ring
      _ ≤ (3 * m) * L := mul_le_mul h1 (hL _) h3 (by positivity)
  have hsum : ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * e α.2 * Real.log 2 ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (3 * m * L) := by
    calc _ ≤ ∑ _α : Λ × Fin (m + 1), 3 * (m : ℝ) * L := Finset.sum_le_sum fun α _ => hWeightedLogTwoLe α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith

end ZetaTheory.ProfileFamilyConstruction.TaggedLevelReindexing
