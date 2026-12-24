/- Reading edition
Combines logarithmic house bounds for integer casts and polynomial evaluations with scale
estimates to establish the valuation conditions for number field tuples.
-/

import P.NumberFields.A.ArithmeticTupleCompatibilityStatementsPart3
import P.Arithmetic.C.ConstantTupleHeightEstimatesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory MvPolynomial NumberField ConstantTuple2 ConstantTuple2.HeightEstimates4 HeightElimination

namespace RuleCoordinateAdmissibility

variable {F : Type} [Field F] [NumberField F]

theorem log_house_int_cast4 (a : ℤ) : logHouse (a : 𝓞 F) = integerLogHeight a := by
  unfold logHouse integerLogHeight
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem log_house_zero : logHouse (0 : 𝓞 F) = 0 := by
  have h := log_house_int_cast4 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, integerLogHeight_zero]

theorem log_house_nat_cast_le_of_le (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    logHouse (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : logHouse (a : 𝓞 F) = integerLogHeight (a : ℤ) := by rw [← log_house_int_cast4 (F := F), Int.cast_natCast]
  rw [e]; exact integerLogHeight_natCast_le k h

theorem mul_le_of_le_left_of_nonneg_bound {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hIndexJ : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end RuleCoordinateAdmissibility

open RuleCoordinateAdmissibility in
theorem rule_coordinate_admissibility : RuleCoordinateAdmissibility := by
  intro hStep hEleven F _ _ ι κ _ _ n s k c1 c2 hFiniteBranch slotLabels widthFactor Q J pl w g τ γ M q y e ρ x hIndexJ hτ hw hyEq hρ hRepCondition hA
  have hk : 1 ≤ k := by omega
  obtain ⟨constSet, hConstSub, hConstBound2, hL⟩ := size_and_grid_log_bounds hEleven (d := Fintype.card ι) (n := n) hk widthFactor c1 slotLabels
  have hCPos : (0:ℝ) < importedConstantSizeC k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (importedConstantSizeC k : ℝ) ≤ J := by exact_mod_cast hIndexJ
  have hQNonneg : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hCLeJ : (importedConstantSizeC k : ℝ) ≤ J := by nlinarith
  have hJPos : (0:ℝ) < J := by linarith
  have hJNonneg : (0:ℝ) ≤ J := hJPos.le
  have he1 : 1 / (importedConstantSizeC k : ℝ) ≤ hEvalAux7 k / k := by
    have : 1 / (importedConstantSizeC k : ℝ) ≤ 2 / (importedConstantSizeC k : ℝ) := by gcongr; norm_num
    linarith
  have hProductLeCast : ((Q:ℝ) + 1) * (importedConstantSizeC k : ℝ) ≤ (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) := by nlinarith
  have hSuccMulCPos : 0 < (Q + 1) * importedConstantSizeC k := Nat.mul_pos (Nat.succ_pos Q) (one_le_imported_constant_size k)
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have hInvCLe : ∀ m, 1 / (importedConstantSizeC k : ℝ) ≤ (roundedWeight x m : ℝ) := fun m => by linarith [(hA2 m).1, hTauNonneg m]
  have htT : ∀ l, 1 / (importedConstantSizeC k : ℝ) ≤ (baseWeight3 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (importedConstantSizeC k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hCPos]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hInvCLe m
    · exact h1
    · exact h1
    · exact hInvCLe m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (vertexInputBound ι n s k + 1)) m, ((gp m : ℕ)) ≤ hRename2 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have hLogHouseLe : ∀ l, (Q:ℝ) * (logHouse (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le_of_le_left_of_nonneg_bound hQNonneg hQQ' hJNonneg (hyEq l).2
  have hZeroLe : ∀ l : AuxiliaryBounds ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((baseWeight3 (κ := κ) x l : ℝ) - 1 / (importedConstantSizeC k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJNonneg
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * logHouse a ≤ J → (Q:ℝ) * (logHouse a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hLogHouseZero : (Q:ℝ) * logHouse (0 : 𝓞 F) ≤ J := by rw [log_house_zero, mul_zero]; exact hJNonneg
  have hLogHouseNat : ∀ a : ℕ, a ≤ hRename2 (Fintype.card ι) n k s → (Q:ℝ) * logHouse (a : 𝓞 F) ≤ J := fun a ha =>
    shiftedCentralBlock hQNonneg (log_house_nat_cast_le_of_le k ha) hL hConstBound2 hCPos hJ'
  have hExpLogLe : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (hyEq (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 hJNonneg
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((inputDenominatorExp (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((baseWeight3 (κ := κ) x l : ℝ) - 1 / (importedConstantSizeC k : ℝ)) * J ∧
      (Q : ℝ) * (logHouse (integralInputTuple (s := s) (k := k) n y ρ pl v l) -
        ((inputDenominatorExp (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨leading_block_matrix_bound hJNonneg (hyEq m).1 (hA2 m).1 he1, hLogHouseLe m⟩
    · exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨alpha_vanishes_on_grade_two NNReal.coe_one hJNonneg (hExpLogLe j) constSet, hLogHouseLe (pl j)⟩
    · by_cases hji : j ≤ i
      · have hWitness : integralInputTuple (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have homogeneousEvaluation : inputDenominatorExp (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [hWitness, homogeneousEvaluation]; exact ⟨leading_block_matrix_bound hJNonneg (hyEq m).1 (hA2 m).1 he1, hLogHouseLe m⟩
      · have hWitness : integralInputTuple (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have homogeneousEvaluation : inputDenominatorExp (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hWitness, homogeneousEvaluation]; exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLe _, hs0 _ (hLogHouseNat _ (hgp gp m))⟩
    · exact ⟨hZeroLe _, hs0 _ (ad_period_on_grade_two hQNonneg (hStep F ι k _ (hRename2 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        hSuccMulCPos (hgp gp) (hρ c)) hProductLeCast constSet hL hConstBound2 hJ')⟩
    · exact ⟨hZeroLe _, hs0 _ (hLogHouseNat _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have hWitness : integralInputTuple (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [hWitness]; exact ⟨hZeroLe _, hs0 _ (hLogHouseNat _ (hgp gp m))⟩
      · have hWitness : integralInputTuple (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hWitness]; exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLe _, hs0 _ hLogHouseZero⟩
  · intro v hWitness
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hWitness i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change stageWeight3 κ x i l = baseWeight3 (κ := κ) x l ∨
      (stageWeight3 κ x i l = 0 ∧ integralInputTuple (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold stageWeight3
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [stageSlots2]) hl
      · exact absurd (by simp [stageSlots2]) hl
      · exact absurd (by simp [stageSlots2]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [stageSlots2, h])
        exact ite_eq_right hji
      · exact absurd (by simp [stageSlots2]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * logNorm2 (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (importedConstantSizeC k : ℝ)) * J
    obtain ⟨-, hwProp, hwBound⟩ := hw i i.2
    rw [hRepCondition i i.2]
    exact ⟨hwProp, twice_le_of_quarter_bound NNReal.coe_one hJNonneg hwBound constSet⟩

end ArithmeticCore.NumberFields.PrimeSelectionBound
