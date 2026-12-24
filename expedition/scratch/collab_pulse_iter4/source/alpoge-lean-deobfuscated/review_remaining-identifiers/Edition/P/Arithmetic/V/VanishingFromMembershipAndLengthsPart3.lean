/- Reading edition
Shows that copied evaluations agree on earlier stage sets and that the size constant is
positive, then combines the membership reduction and stage length bounds to derive the
vanishing statement.
-/

import P.Arithmetic.N.NullMembershipReductionStatementsPart3
import P.Arithmetic.N.NullStageVanishingAssemblyPart2
import P.Arithmetic.T.TowerConstantNumericalBoundsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
variable [Size2]

namespace WittNullSpaceVanishingFromStageBounds
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem eval_copyIndex_at_stage [Fintype ι] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i : Fin s)
    (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s) (vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (copyIndex (κ := κ) (φ := Unit) (s := s) p n F) = ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z F := by
  unfold copyIndex ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [vertexWittFamily, CoordinateFamily.iterateFrobenius2, inputTupleValue, includeWittCoord, coordinateDepth]

theorem stage_points_agree_on_earlier_set [Fintype ι] [Fintype κ] (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ stageSlots2 κ i, vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      inputTupleValue (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | idx5 | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [stageSlots2, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [inputTupleValue, hl, le_trans hl hij]
    · rfl
  simp only [vertexWittFamily, CoordinateFamily.iterateFrobenius2, key]

theorem size_cast_pos (k : ℕ) : (0 : ℝ) < Size2.sz k := by exact_mod_cast (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)

end WittNullSpaceVanishingFromStageBounds

open WittNullSpaceVanishingFromStageBounds in
theorem witt_null_space_vanishing_from_stage_bounds : WittNullSpaceVanishingFromStageBounds := by
  intro h1 hOneAux hloc h2 hGrowth hAux ι κ _ _ n s k hι hκ hEnergyNonneg hnk hLocalBound p _ z ρ pl g τ γ x N dp dq hρ hp hN hNCubeLe
    hDimPos hGap2 hRuleCount hConstantCase2 F hF
  by_contra hNonzero
  obtain ⟨i, hi, G, hG, hGSpec⟩ := exists_stage_eval_ne_zero_of_null p _ τ γ _ z s F hF hNonzero
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hLocalBound.le
  have hθ := hLocalBound.pos
  have hCount := hLocalBound.count
  have hSizeAux := tailThreshold_zero_lt_one k s hk hsk
  have hSizeLower : (4 * k ^ 2 + 2 * k + 1) * k ≤ Size2.sz k := by
    have := Size2.hundred_le_lam k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNPos : 0 < N := lt_of_lt_of_le (size_cast_pos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiLeL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set yVal := vertexWittFamily (s := s) (k := k) n z ρ pl with hyv
  have hGrowthApp := hGrowth ι κ n s k hι hκ hEnergyNonneg hnk hLocalBound p z ρ pl g τ γ x N hConstantCase2 (fun c => (hρ c).1) hp hN hNCubeLe
    i' (fun _ => G) (fun _ => hG)
  have hEvalAt : ev (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s) (yVal (.inr (.inl L)))
      (∏ _a : Fin (hInCone k s (i' + 1) N), copyIndex (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, eval_copyIndex_at_stage z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hGSpec
  have hE := hOneAux p (coordinateDepth ι κ Unit n s) N yVal (.inr (.inl L)) (errorThreshold2 k s) (leftConstraintExpr κ n x i')
    (∏ _a : Fin (hInCone k s (i' + 1) N), copyIndex (κ := κ) (φ := Unit) (s := s) p n G) hEvalAt hθ
    (fun R hR => hGrowthApp R
      (mem_indicator_and_unit_weight_of_below3 p _ (stageSlots2 (ι := ι) (φ := Unit) κ i') hNPos.le (complex_equality_le_stage_error hθ _) hR).1
      (mem_indicator_and_unit_weight_of_below3 p _ (stageSlots2 (ι := ι) (φ := Unit) κ i') hNPos.le (complex_equality_le_tail_offset_bound k s _) hR).2)
  have hL : (LatticeExpression.atom (Constraint.t (.inr (.inl L)) Finset.univ (errorThreshold2 k s)) :
      LatticeExpression (Constraint (AuxiliaryBounds ι κ Unit s) (VertexInputIndex ι s (vertexInputBound ι n s k)))) = stageConstraint κ n L := by
    simp only [stageConstraint, L, stageSet_last_eq_univ hs]
  rw [hL] at hE
  have hAuxApp := hAux h1 hloc h2 ι κ n s k hι hκ hEnergyNonneg hnk hLocalBound p z ρ pl x N dp dq hρ hp hN hNCubeLe
    hDimPos hGap2 hRuleCount i'
  have hDepthLe : expressionSubspace p (coordinateDepth ι κ Unit n s) N yVal (stageConstraint κ n i') ≤ expressionSubspace p (coordinateDepth ι κ Unit n s) N yVal (stageConstraint κ n L) := by
    have hsub : stageSlots2 (ι := ι) (φ := Unit) κ i' ⊆ stageSlots2 (ι := ι) (φ := Unit) κ L := by
      rw [show stageSlots2 (ι := ι) (φ := Unit) κ L = Finset.univ from stageSet_last_eq_univ hs]; exact Finset.subset_univ _
    have hc := hloc p (coordinateDepth ι κ Unit n s) (yVal (.inr (.inl i'))) (yVal (.inr (.inl L)))
      (stageSlots2 (ι := ι) (φ := Unit) κ i') (stageSlots2 (ι := ι) (φ := Unit) κ L) (errorThreshold2 k s * N)
      (fun l hl j _ => by rw [hyv, stage_points_agree_on_earlier_set z ρ pl i' L hiLeL l hl]) hsub
    exact Submodule.comap_mono hc
  have hMonotone := h1 p (coordinateDepth ι κ Unit n s) N yVal (stageConstraint κ n L) (stageConstraint κ n i') (leftConstraintExpr κ n x i')
  have hAppliedBound := hMonotone.2.2.2.2.1 hDepthLe
  have hNextBound := hMonotone.2.2.2.2.2.1
  have hcard := card_coordIndex_le (ι := ι) (κ := κ) (φ := Unit) hι hκ (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (CoordIndex (coordinateDepth ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans hSizeLower)).trans hN
  have hR := scaled_dual_finrank_le_weight_lt (p := p) (dep := coordinateDepth ι κ Unit n s) (K := PrimeCoordinates.PrimeFieldClosure p) hθ hNPos hb
  have hD := finrank_truncatedDual_pos p (coordinateDepth ι κ Unit n s) hNPos
  have hCardPowLe : (errorThreshold2 k s / 2) ^ Fintype.card (CoordIndex (coordinateDepth ι κ Unit n s)) ≤
      (Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (weightBelow p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) 1 (errorThreshold2 k s * N)) : ℝ) /
        Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have hRatioLe : baseSet2 k s (i' : ℕ) / (Size2.sz k : ℝ) ≤ baseSet2 k s s / (Size2.sz k : ℝ) :=
    div_le_div_of_nonneg_right (stageGrowth_mono (by simp only [i']; omega)) (size_cast_pos k).le
  linarith

end ArithmeticCore.ConstantTuple2.CoordinateVanishing.Over
