/- Reading edition
Combines null membership and stage length bounds to obtain a vanishing conclusion,
establishes number field tuple valuation and bounds each rule’s piece count.
-/

import P.Arithmetic.W.WittPointNullMembershipIngredients
import P.Arithmetic.N.NullStageRecursionLemmas
import P.Arithmetic.T.ThetaClosedFormBounds
import P.Arithmetic.R.RoundedTupleAndStageProductEstimates
import P.Arithmetic.W.WittStageNullMembershipAssembly
import P.Arithmetic.W.WittStageLengthBoundFromGridSpanning

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
variable [Size2]

namespace VanishingFromStageBounds
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem eval_copyIndex_at_stage [Fintype ι] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (i : Fin s)
    (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s) (vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (copyIndex (κ := κ) (φ := Unit) (s := s) p n F) = ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z F := by
  unfold copyIndex ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [vertexWittFamily, CoordinateFamily.iterateFrobenius2, inputTupleValue, includeWittCoord, coordinateDepth]

theorem stage_points_agree_on_earlier_set [Fintype ι] [Fintype κ] (z : ι → ResidueClosureWittVectors p)
    (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ stageSlots2 κ i, vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | coord13 | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [stageSlots2, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [inputTupleValue, hl, le_trans hl hij]
    · rfl
  simp only [vertexWittFamily, CoordinateFamily.iterateFrobenius2, key]

theorem size_cast_pos (k : ℕ) : (0 : ℝ) < Size2.sz k := by
  exact_mod_cast (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)

end VanishingFromStageBounds

open VanishingFromStageBounds in
theorem vanishing_of_membership_and_lengths : VanishingFromStageBounds := by
  intro h1 hOneAux hloc h2 hGrowth hAux ι κ _ _ n s k hι hκ hTwistedEnergyNonneg hnk hSigma21 p _ z ρ pl g τ γ x N dp dq hρ
      hp hN hNCubeLe
    hDeg5 hGapLe hRuleCount hData36 F hF
  by_contra hNonzero
  obtain ⟨i, hi, G, hG, hGSpec⟩ := exists_stage_eval_ne_zero_of_mem_null p _ τ γ _ z s F hF hNonzero
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hSigma21.le
  have hθ := hSigma21.pos
  have hCount := hSigma21.count
  have hSizeAux := tailThreshold_zero_lt_one k s hk hsk
  have hSizeLower : (4 * k ^ 2 + 2 * k + 1) * k ≤ Size2.sz k := by
    have := Size2.hundred_le_lam k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNPos : 0 < N := lt_of_lt_of_le (size_cast_pos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiLeL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set yVal := vertexWittFamily (s := s) (k := k) n z ρ pl with hyv
  have hGrowthApp := hGrowth ι κ n s k hι hκ hTwistedEnergyNonneg hnk hSigma21 p z ρ pl g τ γ x N hData36 (fun c => (hρ c).1) hp hN hNCubeLe
    i' (fun _ => G) (fun _ => hG)
  have homogeneousEvaluation : ev (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s) (yVal (.inr (.inl L)))
      (∏ _a : Fin (hInCone k s (i' + 1) N), copyIndex (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, eval_copyIndex_at_stage z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hGSpec
  have hE := hOneAux p (coordinateDepth ι κ Unit n s) N yVal (.inr (.inl L)) (errorThreshold2 k s) (LeadIndex κ n x i')
    (∏ _a : Fin (hInCone k s (i' + 1) N), copyIndex (κ := κ) (φ := Unit) (s := s) p n G) homogeneousEvaluation hθ
    (fun R hR => hGrowthApp R
      (mem_indicator_and_unit_weight_of_below p _ (stageSlots2 (ι := ι) (φ := Unit) κ i') hNPos.le (error_threshold_le_stage_error hθ _) hR).1
      (mem_indicator_and_unit_weight_of_below p _ (stageSlots2 (ι := ι) (φ := Unit) κ i') hNPos.le (error_threshold_le_tail_offset_bound k s _) hR).2)
  have hL : (LatticeExpression.atom (Constraint.t (.inr (.inl L)) Finset.univ (errorThreshold2 k s)) :
      LatticeExpression (Constraint (AuxiliaryBounds ι κ Unit s) (VertexInputIndex ι s (vertexInputBound ι n s k)))) = stageConstraint κ n L := by
    simp only [stageConstraint, L, stageSet_last_eq_univ hs]
  rw [hL] at hE
  have hAuxApp := hAux h1 hloc h2 ι κ n s k hι hκ hTwistedEnergyNonneg hnk hSigma21 p z ρ pl x N dp dq hρ hp hN hNCubeLe
    hDeg5 hGapLe hRuleCount i'
  have hIndexBound : expressionSubspace p (coordinateDepth ι κ Unit n s) N yVal (stageConstraint κ n i') ≤
      expressionSubspace p (coordinateDepth ι κ Unit n s) N yVal (stageConstraint κ n L) := by
    have hsub : stageSlots2 (ι := ι) (φ := Unit) κ i' ⊆ stageSlots2 (ι := ι) (φ := Unit) κ L := by
      rw [show stageSlots2 (ι := ι) (φ := Unit) κ L = Finset.univ from stageSet_last_eq_univ hs]; exact
          Finset.subset_univ _
    have hc := hloc p (coordinateDepth ι κ Unit n s) (yVal (.inr (.inl i'))) (yVal (.inr (.inl L)))
      (stageSlots2 (ι := ι) (φ := Unit) κ i') (stageSlots2 (ι := ι) (φ := Unit) κ L) (errorThreshold2 k s * N)
      (fun l hl j _ => by rw [hyv, stage_points_agree_on_earlier_set z ρ pl i' L hiLeL l hl]) hsub
    exact Submodule.comap_mono hc
  have hMonotone := h1 p (coordinateDepth ι κ Unit n s) N yVal (stageConstraint κ n L) (stageConstraint κ n i') (LeadIndex κ n x i')
  have hAppliedBound := hMonotone.2.2.2.2.1 hIndexBound
  have hComponent := hMonotone.2.2.2.2.2.1
  have hcard := card_coordIndex_le (ι := ι) (κ := κ) (φ := Unit) hι hκ
      (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (CoordIndex (coordinateDepth ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hSizeLower)).trans hN
  have hR := scaled_dual_finrank_le_weight_lt (p := p) (dep := coordinateDepth ι κ Unit n s) (K := PrimeCoordinates.PrimeFieldClosure p) hθ hNPos hb
  have hD := finrank_truncatedDual_pos p (coordinateDepth ι κ Unit n s) hNPos
  have hCardPowLe : (errorThreshold2 k s / 2) ^ Fintype.card (CoordIndex (coordinateDepth ι κ Unit n s)) ≤
      (Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (weightBelow p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) 1
          (errorThreshold2 k s * N)) : ℝ) /
        Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have hRatioLe : baseSet2 k s (i' : ℕ) / (Size2.sz k : ℝ) ≤ baseSet2 k s s / (Size2.sz k : ℝ) :=
    div_le_div_of_nonneg_right (stageGrowth_mono (by simp only [i']; omega)) (size_cast_pos k).le
  linarith

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound
  Comparison8 HeightElimination
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
variable [Size2]

namespace NumberFieldTupleValuation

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

theorem mul_le_of_left_le_of_nonneg_bound {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hIndexJ : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end NumberFieldTupleValuation

open NumberFieldTupleValuation in
theorem number_field_tuple_valuation : NumberFieldTupleValuation := by
  intro hStep F _ _ ι κ _ _ n s k c1 c2 hFinite slotLabels hSigma21 Q J pl w g τ γ M q y e ρ x hIndexJ hτ hw hyEq hρ hRepCondition hA
  have hk : 1 ≤ k := by omega
  obtain ⟨lowerConstant, upperConstant, hConstantSpec, hL⟩ := size_and_grid_log_bounds2 hSigma21 hk
  have hSizePos : (0:ℝ) < Size2.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (Size2.sz k : ℝ) ≤ J := by exact_mod_cast hIndexJ
  have hQNonneg : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hSizeLeJ : (Size2.sz k : ℝ) ≤ J := by nlinarith
  have hJPos : (0:ℝ) < J := by linarith
  have hJNonneg : (0:ℝ) ≤ J := hJPos.le
  have he1 : 1 / (Size2.sz k : ℝ) ≤ hEvalAux7 k / k := by
    have : 1 / (Size2.sz k : ℝ) ≤ 2 / (Size2.sz k : ℝ) := by gcongr; norm_num
    linarith
  have hSizeCastLe : ((Q:ℝ) + 1) * (Size2.sz k : ℝ) ≤ (((Q + 1) * Size2.sz k : ℕ) : ℝ) := by
    push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * Size2.sz k : ℕ) : ℝ) := by nlinarith
  have hMulSizePos : 0 < (Q + 1) * Size2.sz k :=
      Nat.mul_pos (Nat.succ_pos Q) (by have := Size2.hundred_le_lam k; omega)
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have hInvSizeLe : ∀ m, 1 / (Size2.sz k : ℝ) ≤ (coordinateWeight5 x m : ℝ) := fun m => by linarith [(hA2 m).1, hTauNonneg m]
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
  have hZeroLogLe : ∀ l : AuxiliaryBounds ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤
      ((baseWeight3 (κ := κ) x l : ℝ) - 1 / (Size2.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJNonneg
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * logHouse a ≤ J → (Q:ℝ) * (logHouse a - ((0:ℕ):ℝ) * Real.log q) ≤ J :=
      fun a h => by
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
    · exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨le_sub_inv_mul_of_gap hJNonneg (hyEq m).1 (hA2 m).1 he1, hLogHouseLe m⟩
    · exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨le_sub_inv_mul_of_eq_one2 NNReal.coe_one hJNonneg (hExpLogLe j) lowerConstant, hLogHouseLe (pl j)⟩
    · by_cases hji : j ≤ i
      · have hWitness : integralInputTuple (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have homogeneousEvaluation : inputDenominatorExp (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [hWitness, homogeneousEvaluation]; exact ⟨le_sub_inv_mul_of_gap hJNonneg (hyEq m).1 (hA2 m).1 he1, hLogHouseLe m⟩
      · have hWitness : integralInputTuple (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have homogeneousEvaluation : inputDenominatorExp (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hWitness, homogeneousEvaluation]; exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLogLe _, hs0 _ (hLogHouseNat _ (hgp gp m))⟩
    · exact ⟨hZeroLogLe _, hs0 _ (ad_period_on_grade_two hQNonneg (hStep F ι k _ (hRename2 (Fintype.card ι) n k s) J (ρ c)
          (fun m => (gp m : ℕ)) c1
        hMulSizePos (hgp gp) (hρ c)) hSizeCastLe lowerConstant hL hConstantSpec hJ')⟩
    · exact ⟨hZeroLogLe _, hs0 _ (hLogHouseNat _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have hWitness : integralInputTuple (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [hWitness]; exact ⟨hZeroLogLe _, hs0 _ (hLogHouseNat _ (hgp gp m))⟩
      · have hWitness : integralInputTuple (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [hWitness]; exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
    · exact ⟨hZeroLogLe _, hs0 _ hLogHouseZero⟩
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

theorem tuple_rules_have_at_most_one_piece : SinglePieceRuleSystems := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over

end

end
