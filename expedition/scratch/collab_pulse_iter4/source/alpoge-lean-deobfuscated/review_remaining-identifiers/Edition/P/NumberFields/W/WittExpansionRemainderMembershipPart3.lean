/- Reading edition
Uses coordinate agreement at grid vertices and negative filtered degree bounds for Witt
coordinate differences to establish membership of expansion remainders.
-/

import P.NumberFields.N.NullMembershipReductionStatementsPart3
import P.Arithmetic.C.ConstantTupleWittFiltrationBoundsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace WittDifferenceMonomialEstimate

theorem mem_join_expressions2 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ResidueClosureWittVectors p} {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N} (x₀ : LatticeExpression (Constraint ι V)) (l : List (LatticeExpression (Constraint ι V)))
    (h0 : q ∈ expressionSubspace p dep N y x₀) (hl : ∀ w ∈ l, q ∈ expressionSubspace p dep N y w) : q ∈ expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ expressionSubspace p dep N y a ⊓ expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem coordinate_depth_le_succ : ∀ t : AuxiliaryBounds ι κ Unit s, coordinateDepth ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold coordinateDepth
  split <;> omega

theorem has_witt_degree_bound_coord_difference [Fintype ι] [Fintype κ] (i : Fin s) (y : CoordinateFamily p (AuxiliaryBounds ι κ Unit s) (PrimeCoordinates.PrimeFieldClosure p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (stageSlots2 κ i) y) (-1) m
      (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := sub_const_vanishing_degree_bound (dep := coordinateDepth ι κ Unit (m + 1) s) (K := PrimeCoordinates.PrimeFieldClosure p) (n := m + 1) (stageSlots2 κ i)
    y (.inl l : AuxiliaryBounds ι κ Unit s) (show m < coordinateDepth ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := sub_const_vanishing_degree_bound (dep := coordinateDepth ι κ Unit (m + 1) s) (K := PrimeCoordinates.PrimeFieldClosure p) (n := m + 1) (stageSlots2 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : AuxiliaryBounds ι κ Unit s)
    (show m < coordinateDepth ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [WittFiltrationBounds.original_mem_stage_slots, WittFiltrationBounds.copy_mem_stage_slots, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - coordinateDepth ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - coordinateDepth ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (wittVariables p (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (.inl l) -
          CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) y (.inl l)) -
        (wittVariables p (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, l))))) -
          CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [coordDifferenceWitt, extendedWittVariables, CoordinateFamily.map, hy]
    abel
  rw [key]
  exact WittFiltrationBounds.witt_degree_bound_sub2 hm hc

theorem lifted_witt_point_spec [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (vertexInputBound ι n s k + 1)) (l : ι) :
    vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [vertexWittFamily, CoordinateFamily.iterateFrobenius2, inputTupleValue, coordinateDepth]

end WittDifferenceMonomialEstimate

open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (relax_weight_bound indicatorWeight_nonneg) in
theorem witt_difference_monomial_estimate : WittDifferenceMonomialEstimate := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N _ _ i C A hcAux hcBound _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hDecompEq : copyIndex (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support,
        copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittFiltrationBounds.eval_original_witt_family (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← WittFiltrationBounds.copy_add_difference_eq_original (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      ev_add_taylor _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittFiltrationBounds.eval_copy_witt_family]
  have hProdEq : ∀ J : WittMultiIndex (fun _ : ι => m + 1),
      copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weightAtMost p _ _ 1 hcAux := by
    intro J
    have hB := WittFiltrationBounds.eval_weight_le (WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s)) zero_le_one
      (WittFiltrationBounds.copy_degree_bound_univ (p := p) i) (deriv_mem_weightedDegLe J hC)
    have hH := WittFiltrationBounds.eval_monomial_weight_le (WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s))
      (WittFiltrationBounds.difference_degree_bound_one (p := p) Finset.univ i) J 1
    rw [WittFiltrationBounds.eval_copy_witt_family, AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hB
    rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hH
    exact relax_weight_bound (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_weightAtMost hB hH)
  have hoff : ∀ J : WittMultiIndex (fun _ : ι => m + 1), indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N → ∀ i' : Fin s, i' < i →
      copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N) := by
    intro J hIndexJ i' hi'
    have hB := WittFiltrationBounds.eval_weight_le (WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s)) le_rfl
      (WittFiltrationBounds.copy_degree_bound_zero_of_lt (p := p) hi') (deriv_mem_weightedDegLe J hC)
    have hH := WittFiltrationBounds.eval_monomial_weight_le (WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s))
      (WittFiltrationBounds.difference_degree_bound_one (p := p) (stageSlots2 κ i') i) J 1
    rw [WittFiltrationBounds.eval_copy_witt_family] at hB
    exact relax_weight_bound (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hIndexJ) (mul_mem_weightAtMost hB hH)
  refine ⟨(wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
    fun J hIndexJ => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hIndexJ).2
    exact ⟨hJ', hProdEq J, hoff J hJ'⟩
  ·
    have hsplit : copyIndex (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hDecompEq, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hSumFilter : ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        truncatedSpace p (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) N :=
      Submodule.sum_mem _ fun J _ => mem_weight_lt_iff.2 fun a ha => (mem_weightAtMost_iff.1 (mul_mem_weightAtMost (hProdEq J) hA) a ha).trans_lt hN
    have hEvalBound : ∀ g : ι → Fin (vertexInputBound ι (m + 1) s k + 1),
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ Unit (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (vertexWittFamily (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (indicatorWeight2 (stageSlots2 κ i)) (2 * errorThreshold2 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hIndexJ => ?_
      have hJ' : 2 * errorThreshold2 k s * N < indexWeight p 1 J := not_le.1 (Finset.mem_filter.1 hIndexJ).2
      have hI := WittFiltrationBounds.eval_monomial_translated_weight_above (WittDifferenceMonomialEstimate.coordinate_depth_le_succ (ι := ι) (κ := κ) (s := s))
        (WittDifferenceMonomialEstimate.has_witt_degree_bound_coord_difference (p := p) i _ (WittDifferenceMonomialEstimate.lifted_witt_point_spec (m + 1) z ρ pl i g)) hJ'
      have := mul_mem_vanishing_space (indicatorWeight_nonneg _) hI (copyRename (κ := κ) (φ := Unit) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hSumFilter, ?_⟩
    unfold stageTupleConstraintJoin
    refine WittDifferenceMonomialEstimate.mem_join_expressions2 _ _ (hEvalBound _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hEvalBound g

end ArithmeticCore.NumberFields.PrimeSelectionBound
