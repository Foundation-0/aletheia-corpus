/- Reading edition
Proves nonnegativity of profile weights, regroups weighted sums by level, and shows how
raising exponents from e to e′ changes the stage degree bound while keeping explicit upper
bounds.
-/

module
public import P.Zeta.I.IterationHypothesisBundles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound.IterationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.ProfileFamilyConstruction ZetaTheory.MatrixExpBound


namespace StageEnergyBounds

theorem sum_exp_succ_sub_exp (η : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) = Real.exp (T * η) - 1 := by
  have hI : Finset.Ico (0 : ℤ) T = (Finset.range T).map Nat.castEmbedding := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Int.toNat_of_nonneg h1
      exact ⟨k.toNat, by omega, h3⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hI, Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]
  have h := Finset.sum_range_sub (fun i : ℕ => Real.exp (i * η)) T
  push_cast at h
  simpa using h

theorem log_cutoff_nonneg2 {η : ℝ} (hη : 0 < η) : 0 ≤ topScaleIndex η := by
  unfold topScaleIndex
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem exp_log_cutoff_mul_le_two {η : ℝ} (hη : 0 < η) (hEtaLe : η ≤ 1 / 100) : Real.exp (topScaleIndex η * η) ≤ 2 := by
  have hc : ((topScaleIndex η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold topScaleIndex
    exact Int.ceil_lt_add_one _
  have h1 : (topScaleIndex η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h2 : Real.log 1.8 = Real.log 2 + Real.log (9 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h3 : Real.log (9 / 10) ≤ 9 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : (topScaleIndex η : ℝ) * η ≤ Real.log 2 := by linarith
  calc Real.exp (topScaleIndex η * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h4
    _ = 2 := Real.exp_log (by norm_num)

theorem gridProfile_wt_nonneg (P : WeightSystem) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold WeightSystem.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem indicator_weight_le_one (d : ℤ → ℕ) : ∀ j k, WeightSystem.indicatorBelow d j k ≤ 1 := by
  intro j k
  unfold WeightSystem.indicatorBelow
  split_ifs <;> simp

theorem wt_le_of_le_one (P : WeightSystem) {η : ℝ} (hη : 0 < η) (hEtaLe : η ≤ 1 / 100) (m : ℕ) (hP : ∀ j k, P j k ≤ 1) :
    P.wt η m 0 (topScaleIndex η) ≤ m := by
  have hlen : ∀ k : ℤ, 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) := fun k =>
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have h1 : P.wt η m 0 (topScaleIndex η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (topScaleIndex η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold WeightSystem.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (hlen k) h'
  have h2 : ∑ k ∈ Finset.Ico (0 : ℤ) (topScaleIndex η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 1 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, topScaleIndex η = T := ⟨_, (Int.toNat_of_nonneg (log_cutoff_nonneg2 hη)).symm⟩
    have he := exp_log_cutoff_mul_le_two hη hEtaLe
    rw [hT] at he ⊢
    rw [sum_exp_succ_sub_exp]
    push_cast at he
    linarith
  calc P.wt η m 0 (topScaleIndex η) ≤ _ := h1
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => h2
    _ = m := by simp

theorem sum_shifted_wt_eq_sum_coordWeight (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (g : ℕ → ℝ) :
    ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * g α.2 =
      ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * g s := by
  have h1 : ∀ i : Fin (m + 1), ∑ ℓ : Λ, WeightSystem.wt (shiftedWeightSystem m f (ℓ, i)) η m 0 (topScaleIndex η) * g (ℓ, i).2 =
      shiftedWeightSum η m f i * g i := by
    intro i
    rw [shiftedWeightSum, Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  exact Fin.sum_univ_eq_sum_range (fun s => shiftedWeightSum η m f s * g s) (m + 1)

end StageEnergyBounds

theorem stageDegree_shift_identity_and_bounds {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {E Θ : ℝ}
    (hh : 0 ≤ h) (hη : 0 < η) (hEtaLe : η ≤ 1 / 100) (hAdmissible22 : UnitIntervalModel η f) (hf : ∀ ℓ k, f ℓ k ≤ m)
    (hee : ∀ s ≤ m, e s ≤ e' s) (hOneLeE4 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ) (hENonneg : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 1 ≤ Θ)
    (hmLeTheta : (m : ℝ) ≤ Θ) :
    stageDegreeBound2 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((e' s : ℝ) - e s) =
      stageDegreeBound2 h η m f e' E ∧
    0 ≤ stageDegreeBound2 h η m f e E ∧
    stageDegreeBound2 h η m f e' E ≤ 2 * h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ∧
    (∀ s, 0 ≤ shiftedWeightSum η m f s) ∧ ∀ s, shiftedWeightSum η m f s ≤ (Fintype.card Λ : ℝ) * m := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) := fun α =>
    StageEnergyBounds.gridProfile_wt_nonneg _ hη m 0 (topScaleIndex η)
  have hw1 : ∀ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) ≤ m := fun α =>
    StageEnergyBounds.wt_le_of_le_one _ hη hEtaLe m (StageEnergyBounds.indicator_weight_le_one _)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have key : ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((e' s : ℝ) - e s) =
        ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * ((e' α.2 : ℝ) - e α.2) :=
      (StageEnergyBounds.sum_shifted_wt_eq_sum_coordWeight η m f fun s => (e' s : ℝ) - e s).symm
    have split : ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (e' α.2 : ℝ) * Real.log 2 =
        ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (e α.2 : ℝ) * Real.log 2 +
          Real.log 2 * ∑ α : Λ × Fin (m + 1),
            WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * ((e' α.2 : ℝ) - e α.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [key]
    unfold stageDegreeBound2
    rw [split]
    ring
  · have hs : 0 ≤ ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (e α.2 : ℝ) * Real.log 2 :=
      Finset.sum_nonneg fun α _ => mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) hLogTwoNonneg
    unfold stageDegreeBound2
    have h1 := mul_nonneg hh hs
    have h2 := mul_nonneg (mul_nonneg hh hc) hENonneg
    linarith
  · have hTermBound : ∀ α : Λ × Fin (m + 1),
        WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (e' α.2 : ℝ) * Real.log 2 ≤ Θ ^ 2 := by
      intro α
      have hα : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
      have h1 : WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (e' α.2 : ℝ) ≤ Θ * Θ :=
        mul_le_mul ((hw1 α).trans hmLeTheta) (hOneLeE4 _ hα) (Nat.cast_nonneg _) (by linarith)
      have h2 : 0 ≤ WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (e' α.2 : ℝ) :=
        mul_nonneg (hw α) (Nat.cast_nonneg _)
      nlinarith
    have hsum : ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (e' α.2 : ℝ) * Real.log 2 ≤
        (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 := by
      calc _ ≤ ∑ _α : Λ × Fin (m + 1), Θ ^ 2 := Finset.sum_le_sum fun α _ => hTermBound α
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hELeThetaSq : E ≤ Θ ^ 2 := by nlinarith
    have h3 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hELeThetaSq (mul_nonneg hh hc)
    have h4 := mul_le_mul_of_nonneg_left hsum hh
    unfold stageDegreeBound2
    linarith
  · intro s
    exact Finset.sum_nonneg fun ℓ _ => StageEnergyBounds.gridProfile_wt_nonneg _ hη m 0 (topScaleIndex η)
  · intro s
    calc shiftedWeightSum η m f s ≤ ∑ ell2 : Λ, (m : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => StageEnergyBounds.wt_le_of_le_one _ hη hEtaLe m (StageEnergyBounds.indicator_weight_le_one _)
      _ = (Fintype.card Λ : ℝ) * m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ZetaTheory.MatrixExpBound.IterationAssembly
