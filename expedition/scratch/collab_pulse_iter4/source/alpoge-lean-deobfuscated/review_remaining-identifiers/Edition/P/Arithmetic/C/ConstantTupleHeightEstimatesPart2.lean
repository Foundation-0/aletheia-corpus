/- Reading edition
Combines logarithmic height estimates, numerical parameter bounds, and elementary real
inequalities to establish the required valuation conditions for the constant tuple
construction.
-/

import P.Arithmetic.C.ConstantTupleReductionStatementsPart2
import P.Arithmetic.F.FiniteRuleSystemsToIntegerVanishingPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace HeightEstimates4

theorem integerLogHeight_zero : integerLogHeight 0 = 0 := by simp [integerLogHeight]

theorem integerLogHeight_natCast_le (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    integerLogHeight (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have hLogProductNonneg : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : integerLogHeight (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem size_and_grid_log_bounds (hTopLeftEqOne : ConstantTupleScaleBounds) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ importedConstantSizeC k ∧ 2 / (importedConstantSizeC k : ℝ) ≤ hEvalAux7 k / k ∧ hEvalAux7 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((hRename2 d n k s + 2) * (k + 1)) + 2 ≤ hEvalAux7 k / k * importedConstantSizeC k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := hTopLeftEqOne k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ importedConstantSizeC k := by exact_mod_cast one_le_imported_constant_size k
  have hOneLeKCube : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : hEvalAux7 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold hEvalAux7; ring
  have hLogCNonneg : 0 ≤ Real.log (importedConstantSizeC k : ℝ) := Real.log_nonneg hR1
  have hLogKSuccNonneg : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (importedConstantSizeC k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) hLogCNonneg, mul_nonneg (by linarith : (0:ℝ) ≤ k) hLogKSuccNonneg]
  have hCubeMulLeC : 24 * (k:ℝ) ^ 3 ≤ importedConstantSizeC k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem prodA {t R J : ℝ} (hIndexJ : 0 ≤ J) (ht : 1 / R ≤ t) : integerLogHeight 0 ≤ (t - 1 / R) * J := by
  rw [integerLogHeight_zero]; exact mul_nonneg (by linarith) hIndexJ

theorem leading_block_matrix_bound {a τ t e R J : ℝ} (hIndexJ : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hIndexJ
  linarith

theorem alpha_vanishes_on_grade_two {a t R J : ℝ} (ht : t = 1) (hIndexJ : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hIndexJ
  nlinarith

theorem twice_le_of_quarter_bound {a t R J : ℝ} (ht : t = 1) (hIndexJ : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hIndexJ
  nlinarith

theorem ack_three_le_iterated_bound {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) hRLeJ hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem hMulLeftLe {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have hRPos12 : 0 < R := by linarith
  have hJNonneg : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left hJNonneg hRPos12 hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJNonneg (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem mul_integer_log_height_zero_le2 {Q J : ℝ} (hIndexJ : 0 ≤ J) : Q * integerLogHeight 0 ≤ J := by rw [integerLogHeight_zero, mul_zero]; exact hIndexJ

theorem shiftedCentralBlock {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hIndexJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem ad_period_on_grade_two {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hIndexJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hRPos12 : 0 < R := by linarith
  have hJNonneg : 0 ≤ J := by nlinarith
  have hQPrimePos : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hQPrimePos hRPos12]; nlinarith
  have hQMulDivLe : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJNonneg
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJNonneg (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have hQMulRLeJ : Q * R ≤ J := by nlinarith
  nlinarith

end HeightEstimates4

open HeightEstimates4 in
theorem constant_tuple_valuation : RoundedTupleValidity := by
  intro hStep hTopLeftEqOne ι κ φ _ _ _ n s k c1 c2 hAuxInput slotLabels widthFactor hPowerLower Q J z ρ u g τ γ x hIndexJ hH hA hPush
  have hk : 1 ≤ k := by omega
  obtain ⟨hReduction, hESq, hReductionBound, hL⟩ := size_and_grid_log_bounds hTopLeftEqOne (d := Fintype.card ι) (n := n) hk hPowerLower c1 widthFactor
  have hRPos12 : (0:ℝ) < importedConstantSizeC k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (importedConstantSizeC k : ℝ) ≤ J := by exact_mod_cast hIndexJ
  have hQNonneg : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (importedConstantSizeC k : ℝ) ≤ J := by nlinarith
  have hJPos : (0:ℝ) < J := by linarith
  have hJNonneg : (0:ℝ) ≤ J := hJPos.le
  have he1 : 1 / (importedConstantSizeC k : ℝ) ≤ hEvalAux7 k / k := by
    have : 1 / (importedConstantSizeC k : ℝ) ≤ 2 / (importedConstantSizeC k : ℝ) := by gcongr; norm_num
    linarith
  have hSizeCLe : (importedConstantSizeC k : ℝ) ≤ (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) := by push_cast; nlinarith
  have hProductLeCast : ((Q:ℝ) + 1) * (importedConstantSizeC k : ℝ) ≤ (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hSuccMulCPos : 0 < (Q + 1) * importedConstantSizeC k := Nat.mul_pos (Nat.succ_pos Q) (one_le_imported_constant_size k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ integerLogHeight (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hJPos
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have hInvCLe : ∀ m, 1 / (importedConstantSizeC k : ℝ) ≤ (roundedWeight x m : ℝ) := fun m => by linarith [(hA2 m).1, hTauNonneg m]
  have htT : ∀ l, 1 / (importedConstantSizeC k : ℝ) ≤ (baseWeight3 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (importedConstantSizeC k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hRPos12]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hInvCLe m
    · exact h1
    · exact h1
    · exact hInvCLe m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (vertexInputBound ι n s k + 1)) m, ((gp m : ℕ)) ≤ hRename2 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change integerLogHeight (vertexInput (s := s) (k := k) n z ρ u v l) ≤ ((baseWeight3 (κ := κ) x l : ℝ) - 1 / (importedConstantSizeC k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact prodA hJNonneg (htT _)
    · exact prodA hJNonneg (htT _)
    · exact prodA hJNonneg (htT _)
    · exact prodA hJNonneg (htT _)
    · exact prodA hJNonneg (htT _)
    · exact leading_block_matrix_bound hJNonneg (hz m).1 (hA2 m).1 he1
    · exact prodA hJNonneg (htT _)
    · exact alpha_vanishes_on_grade_two NNReal.coe_one hJNonneg ((hu j j.2).1 f).2.2.2 hReduction
    · by_cases hji : j ≤ i
      · have hWitness : vertexInput (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m :=
          if_pos hji
        rw [hWitness]; exact leading_block_matrix_bound hJNonneg (hz m).1 (hA2 m).1 he1
      · have hWitness : vertexInput (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [hWitness]; exact prodA hJNonneg (htT _)
    · exact prodA hJNonneg (htT _)
    · exact ack_three_le_iterated_bound (integerLogHeight_natCast_le k (hgp gp m)) hL (hA2 m).1 (hTauNonneg m) hESq hRPos12 hRLeJ
    · exact hMulLeftLe NNReal.coe_one (hStep ι k _ (hRename2 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hSuccMulCPos
        (hgp gp) (hρ c).1) hSizeCLe hReduction hL hReductionBound hRLeJ
    · exact hMulLeftLe NNReal.coe_one (hStep ι k _ (hRename2 (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hSuccMulCPos
        (hgp gp) ((hu j j.2).1 f).1) hSizeCLe hReduction hL hReductionBound hRLeJ
    · by_cases hji : j ≤ i
      · have hWitness : vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hWitness]; exact ack_three_le_iterated_bound (integerLogHeight_natCast_le k (hgp gp m)) hL (hA2 m).1 (hTauNonneg m) hESq hRPos12 hRLeJ
      · have hWitness : vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [hWitness]; exact prodA hJNonneg (htT _)
    · exact prodA hJNonneg (htT _)
  · intro v hWitness l
    change (Q : ℝ) * integerLogHeight (vertexInput (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact mul_integer_log_height_zero_le2 hJNonneg
    · exact absurd rfl (hWitness i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact shiftedCentralBlock hQNonneg (integerLogHeight_natCast_le k (hgp gp m)) hL hReductionBound hRPos12 hJ'
      · exact ad_period_on_grade_two hQNonneg (hStep ι k _ (hRename2 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hSuccMulCPos
          (hgp gp) (hρ c).1) hProductLeCast hReduction hL hReductionBound hJ'
      · exact ad_period_on_grade_two hQNonneg (hStep ι k _ (hRename2 (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hSuccMulCPos
          (hgp gp) ((hu j j.2).1 f).1) hProductLeCast hReduction hL hReductionBound hJ'
      · by_cases hji : j ≤ i
        · have hWitness : vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [hWitness]; exact shiftedCentralBlock hQNonneg (integerLogHeight_natCast_le k (hgp gp m)) hL hReductionBound hRPos12 hJ'
        · have hWitness : vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
            if_neg hji
          rw [hWitness]; exact mul_integer_log_height_zero_le2 hJNonneg
      · exact mul_integer_log_height_zero_le2 hJNonneg
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change stageWeight3 κ x i l = baseWeight3 (κ := κ) x l ∨ (stageWeight3 κ x i l = 0 ∧ vertexInput (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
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
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have hPushBound := hPush i f hfi
      rw [le_div_iff₀ hJPos] at hPushBound
      change 0 < eval z (u i f) ∧ J / (importedConstantSizeC k : ℝ) ≤ integerLogHeight (eval z (u i f)) ∧
        2 * integerLogHeight (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (importedConstantSizeC k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, twice_le_of_quarter_bound NNReal.coe_one hJNonneg hf'.2.2.2 hReduction⟩
      have : J / (importedConstantSizeC k : ℝ) = 1 / (importedConstantSizeC k : ℝ) * J := by ring
      rw [this]; exact hPushBound
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end ArithmeticCore.ConstantTuple2
