/- Reading edition
Proves monotonicity of a scaled product bound and uses it to derive admissible coordinates
for the constructed rule system from height and divisibility hypotheses on the integer
data.
-/

import P.Arithmetic.L.LogHeightRealInequalitiesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory MvPolynomial ThetaRelations2
open ArithmeticCore.E ArithmeticCore.E.PositivelyHomogeneous

variable [Size2]

theorem mul_le_of_nonneg_of_le_left {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hIndexJ : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem combined_height_bound2 : conicApproxCertificate := by
  intro hStep ι κ φ _ _ _ n s k c1 c2 hFiniteness slotLabels widthFactor hLocalBound Q J pl w g τ γ M q y e ρ x hIndexJ hτ hw hMBound hyEq hρ hRepCondition hA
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
  have hHeightDiffBound : ∀ l, (Q:ℝ) * (integerLogHeight (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le_of_nonneg_of_le_left hQNonneg hQQ' hJNonneg (hyEq l).2
  have hZeroLogLe : ∀ l : AuxiliaryBounds ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤ ((baseWeight3 (κ := κ) x l : ℝ) - 1 / (Size2.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJNonneg
  have hs0 : ∀ a : ℤ, (Q:ℝ) * integerLogHeight a ≤ J → (Q:ℝ) * (integerLogHeight a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hELogLeQuarterJ : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (hyEq (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 hJNonneg
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((vertexCoordExponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((baseWeight3 (κ := κ) x l : ℝ) - 1 / (Size2.sz k : ℝ)) * J ∧
      (Q : ℝ) * (integerLogHeight (vertexCoordValue (s := s) (k := k) n y w ρ pl v l) -
        ((vertexCoordExponent (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
    · exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
    · exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
    · exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
    · exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
    · exact ⟨leading_block_matrix_bound hJNonneg (hyEq m).1 (hA2 m).1 he1, hHeightDiffBound m⟩
    · exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
    · refine ⟨alpha_vanishes_on_grade_two NNReal.coe_one hJNonneg (hELogLeQuarterJ j f) lowerConstant, ?_⟩
      have h := hHeightDiffBound (pl j f)
      rw [hRepCondition j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have hWitness : vertexCoordValue (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          if_pos hji
        have homogeneousEvaluation : vertexCoordExponent (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := if_pos hji
        rw [hWitness, homogeneousEvaluation]; exact ⟨leading_block_matrix_bound hJNonneg (hyEq m).1 (hA2 m).1 he1, hHeightDiffBound m⟩
      · have hWitness : vertexCoordValue (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        have homogeneousEvaluation : vertexCoordExponent (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [hWitness, homogeneousEvaluation]; exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
    · exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
    · exact ⟨hZeroLogLe _, hs0 _ (shiftedCentralBlock hQNonneg (integer_log_height_nat_cast_le k (hgp gp m)) hL hConstantSpec hSizePos hJ')⟩
    · exact ⟨hZeroLogLe _, hs0 _ (ad_period_on_grade_two hQNonneg (hStep ι k _ (hRename2 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        hMulSizePos (hgp gp) (hρ c)) hMulSizeCastLe lowerConstant hL hConstantSpec hJ')⟩
    · have hWitness : vertexCoordValue (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [hWitness]
      exact ⟨hZeroLogLe _, hs0 _ (shiftedCentralBlock hQNonneg (integer_log_height_nat_cast_le k (hgp gp _)) hL hConstantSpec hSizePos hJ')⟩
    · by_cases hji : j ≤ i
      · have hWitness : vertexCoordValue (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hWitness]; exact ⟨hZeroLogLe _, hs0 _ (shiftedCentralBlock hQNonneg (integer_log_height_nat_cast_le k (hgp gp m)) hL hConstantSpec hSizePos hJ')⟩
      · have hWitness : vertexCoordValue (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [hWitness]; exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
    · exact ⟨hZeroLogLe _, hs0 _ (mul_integer_log_height_zero_le2 hJNonneg)⟩
  · intro v hWitness
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hWitness i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change stageWeight3 κ x i l = baseWeight3 (κ := κ) x l ∨
      (stageWeight3 κ x i l = 0 ∧ vertexCoordValue (s := s) (k := k) n y w ρ pl (.inr (.inl i)) l = 0)
    unfold stageWeight3
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [stageSlots2]) hl
      · exact absurd (by simp [stageSlots2]) hl
      · exact absurd (by simp [stageSlots2]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [stageSlots2, h])
        exact if_neg hji
      · exact absurd (by simp [stageSlots2]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, hNotDvdWeight, hWeightBound⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * integerLogHeight (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (Size2.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => hMBound (hq.trans hNotDvdWeight), two_mul_le_sub_inv_mul_of_eq_one NNReal.coe_one hJNonneg hWeightBound lowerConstant⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
