/- Reading edition
Relates the house logarithm of integers in a number field ring to the integer log height,
bounds it for small naturals, and derives admissible coordinates and rule length bounds in
the number field setting.
-/

import P.Arithmetic.N.NullMembershipReductionStatementsPart3
import P.Arithmetic.L.LogHeightRealInequalitiesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound ThetaRelations2 HeightElimination
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
variable [Size2]

namespace RuleCoordinateAdmissibility

variable {F : Type} [Field F] [NumberField F]

theorem log_house_int_cast5 (a : ℤ) : logHouse (a : 𝓞 F) = integerLogHeight a := by
  unfold logHouse integerLogHeight
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem log_house_zero : logHouse (0 : 𝓞 F) = 0 := by
  have h := log_house_int_cast5 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, integer_log_height_zero3]

theorem logHouse_natCast_le_of_le (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    logHouse (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : logHouse (a : 𝓞 F) = integerLogHeight (a : ℤ) := by rw [← log_house_int_cast5 (F := F), Int.cast_natCast]
  rw [e]; exact integer_log_height_nat_cast_le k h

theorem mul_le_of_left_le_of_nonneg_bound {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hIndexJ : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end RuleCoordinateAdmissibility

open RuleCoordinateAdmissibility in
theorem rule_coordinate_admissibility : RuleCoordinateAdmissibility := by
  intro hStep F _ _ ι κ _ _ n s k c1 c2 hFinite slotLabels hLocalBound Q J pl w g τ γ M q y e ρ x hIndexJ hτ hw hyEq hρ hRepCondition hA
  have hk : 1 ≤ k := by omega
  obtain ⟨lowerConstant, upperConstant, hConstantSpec, hL⟩ := size_and_grid_log_bounds hLocalBound hk
  have hSizePos : (0:ℝ) < Size2.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (Size2.sz k : ℝ) ≤ J := by exact_mod_cast hIndexJ
  have hQNonneg : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hSizeLeJ : (Size2.sz k : ℝ) ≤ J := by nlinarith
  have hJPos : (0:ℝ) < J := by linarith
  have hJNonneg : (0:ℝ) ≤ J := hJPos.le
  have he1 : 1 / (Size2.sz k : ℝ) ≤ hEvalAux7 k / k := by
    have : 1 / (Size2.sz k : ℝ) ≤ 2 / (Size2.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hMulSizeCastLe : ((Q:ℝ) + 1) * (Size2.sz k : ℝ) ≤ (((Q + 1) * Size2.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * Size2.sz k : ℕ) : ℝ) := by nlinarith
  have hMulSizePos : 0 < (Q + 1) * Size2.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := Size2.hundred_le_lam k; omega)
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have hInvSizeLe : ∀ m, 1 / (Size2.sz k : ℝ) ≤ (roundedWeight x m : ℝ) := fun m => by linarith [(hA2 m).1, hTauNonneg m]
  have htT : ∀ l, 1 / (Size2.sz k : ℝ) ≤ (baseWeight3 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (Size2.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hSizePos]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hInvSizeLe m
    · exact h1
    · exact h1
    · exact hInvSizeLe m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (vertexInputBound ι n s k + 1)) m, ((gp m : ℕ)) ≤ hRename2 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have hLogHouseLe : ∀ l, (Q:ℝ) * (logHouse (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le_of_left_le_of_nonneg_bound hQNonneg hQQ' hJNonneg (hyEq l).2
  have hZeroLe : ∀ l : AuxiliaryBounds ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((baseWeight3 (κ := κ) x l : ℝ) - 1 / (Size2.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJNonneg
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * logHouse a ≤ J → (Q:ℝ) * (logHouse a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hLogHouseZero : (Q:ℝ) * logHouse (0 : 𝓞 F) ≤ J := by rw [log_house_zero, mul_zero]; exact hJNonneg
  have hLogHouseNat : ∀ a : ℕ, a ≤ hRename2 (Fintype.card ι) n k s → (Q:ℝ) * logHouse (a : 𝓞 F) ≤ J := fun a ha =>
    shiftedCentralBlock hQNonneg (logHouse_natCast_le_of_le k ha) hL hConstantSpec hSizePos hJ'
  have hExpLogLe : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (hyEq (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 hJNonneg
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((inputDenominatorExp (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((baseWeight3 (κ := κ) x l : ℝ) - 1 / (Size2.sz k : ℝ)) * J ∧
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
    · exact ⟨alpha_vanishes_on_grade_two NNReal.coe_one hJNonneg (hExpLogLe j) lowerConstant, hLogHouseLe (pl j)⟩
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
        hMulSizePos (hgp gp) (hρ c)) hMulSizeCastLe lowerConstant hL hConstantSpec hJ')⟩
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
    change y (pl i) ∣ M ∧ 2 * logNorm2 (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (Size2.sz k : ℝ)) * J
    obtain ⟨-, hwProp, hwBound⟩ := hw i i.2
    rw [hRepCondition i i.2]
    exact ⟨hwProp, two_mul_le_sub_inv_mul_of_eq_one NNReal.coe_one hJNonneg hwBound lowerConstant⟩

theorem unit_rules_have_at_most_one_placement : UnitRulesHaveAtMostOnePlacement := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
