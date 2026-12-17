/- Reading edition
Combines Witt degree estimates, weighted evaluation bounds, and vanishing from coordinate
congruences to establish the required expression submodule membership for constant tuples.
-/

import P.Arithmetic.S.StageProductMembershipCriteria
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WeightSubmoduleMonotonicity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace WittFiltrationBounds
open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (relax_weight_bound mem_weightAtMost_of_filtration
    translate_mem_weightAtLeast_of_filtration mem_weightAbove_of_atLeast indicatorWeight_univ indicatorWeight_nonneg)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem witt_degree_bound_sub2 {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {g : ℤ} {a b : WittVector p S}
    (ha : WittAuxiliary.HasWittDegreeBound Φ g m a) (hb : WittAuxiliary.HasWittDegreeBound Φ g m b) :
        WittAuxiliary.HasWittDegreeBound Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg2

theorem eval_monomial_mem_filtration2 {S : Type} [CommRing S] [Algebra K S] {Φ : WittAuxiliary.Filtration2 S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : CoordinateFamily p σ S} {g : ℤ} (hz : ∀ l, WittAuxiliary.HasWittDegreeBound Φ g m (z l))
    (I : WittMultiIndex (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (slotDegree p I l : ℤ)) :=
  ev_mem_filtration_of_slot_bound Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem scaled_slot_degree_eq_index_weight_mul (g : ℤ) (I : WittMultiIndex (fun _ : σ => m + 1)) :
    ((g * ∑ l, (slotDegree p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * indexWeight p 1 I := by
  rw [indexWeight_eq_sum]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eval_monomial_weight_le (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : CoordinateFamily p σ (CoordPolynomial K dep)} {g : ℤ}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K (m + 1) T) g m (z l)) (I :
        WittMultiIndex (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ weightAtMost p dep K (indicatorWeight2 T) (g * indexWeight p 1 I) := by
  rw [← scaled_slot_degree_eq_index_weight_mul]
  exact mem_weightAtMost_of_filtration hn (eval_monomial_mem_filtration2 (Φ := weightFiltration p dep K (m +
      1) T) (WittAuxiliary.weightFiltration_monotone _)
    (fun c => WittAuxiliary.C_mem_weightFiltration _ c) hz I c)

theorem eval_weight_le (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : CoordinateFamily p σ (CoordPolynomial K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K (m + 1) T) g m (z l)) {A :
        CoordPolynomial K (fun _ : σ => m + 1)}
    (hA : A ∈ weightAtMost p _ K 1 γ) : ev K _ z A ∈ weightAtMost p dep K (indicatorWeight2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => relax_weight_bound (fun _ => le_rfl) ?_ (eval_monomial_weight_le hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (by exact_mod_cast hg)

theorem eval_monomial_translated_weight_above (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : CoordinateFamily p ι K}
    {z : CoordinateFamily p σ (CoordPolynomial K dep)}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (vanishingFiltration dep K (m + 1) T y) (-1) m (z l)) {I :
        WittMultiIndex (fun _ : σ => m + 1)}
    (hI : γ < indexWeight p 1 I) : ev K _ z (monomial I 1) ∈ translatedWeightAbove dep K y (indicatorWeight2 T) γ := by
  have h := eval_monomial_mem_filtration2 (K := K) (Φ := vanishingFiltration dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittAuxiliary.weightFiltration_monotone _ hxy hP)
    (fun c => by
      show translateWitt dep K y (algebraMap K _ c) ∈ (WittAuxiliary.weightFiltration2 K _).F 0
      rw [AlgHom.commutes]
      exact WittAuxiliary.C_mem_weightFiltration _ c) hz I 1
  rw [neg_mul] at h
  have h' := translate_mem_weightAtLeast_of_filtration hn h
  rw [scaled_slot_degree_eq_index_weight_mul, Int.cast_one, one_mul] at h'
  exact mem_weightAbove_of_atLeast hI h'
end gen

private theorem mem_join_expressions {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N} (x₀ :
        LatticeExpression (Constraint ι V)) (l : List (LatticeExpression (Constraint ι V)))
    (h0 : q ∈ expressionSubmodule p dep N y x₀) (hl : ∀ w ∈ l, q ∈ expressionSubmodule p dep N y w) :
        q ∈ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ expressionSubmodule p dep N y a ⊓ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩


section periodPoints2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def indexedWittVariables (i : Fin s) : CoordinateFamily p ι (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (coordinateDepth ι κ φ (m + 1) s)) :=
  fun l => extendedWittVariables (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def originalWittFamily : CoordinateFamily p ι (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (coordinateDepth ι κ φ (m + 1) s)) :=
  fun l => extendedWittVariables (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem copy_add_difference_eq_original (i : Fin s) : indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m :=
    m) p i + coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i =
    originalWittFamily (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, indexedWittVariables, originalWittFamily, coordDifferenceWitt]
  abel

theorem eval_original_witt_family (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (originalWittFamily (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (originalWittFamily (ι := ι) (κ :=
      κ) (φ := φ) (m := m) (s := s) p) =
      copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, copyIndex, rename_X]
    show (wittVariables p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [wittVariables, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < coordinateDepth ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem eval_copy_witt_family (i : Fin s) (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      copyRename (κ := κ) (φ := φ) p i C := by
  have : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      copyRename (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [ev_X, copyRename, rename_X]
    show (wittVariables p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p)
        (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [wittVariables, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < coordinateDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

private theorem coordinate_depth_le7 : ∀ t, coordinateDepth ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold coordinateDepth
  split <;> omega

theorem witt_variable_degree_bound (T : Finset (AuxiliaryBounds ι κ φ s)) (t : AuxiliaryBounds ι κ φ s) (ht :
    coordinateDepth ι κ φ (m + 1) s t = m + 1) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (extendedWittVariables (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (genericWitt_degreeBound T t m).of_eq2 (by rw [ht, Nat.sub_self, pow_zero])

theorem witt_variable_degree_bound_one (T : Finset (AuxiliaryBounds ι κ φ s)) (t : AuxiliaryBounds ι κ φ s) (ht :
    coordinateDepth ι κ φ (m + 1) s t = m + 1) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) T) 1 m
      (extendedWittVariables (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (witt_variable_degree_bound T t ht).mono (WittAuxiliary.weightFiltration_monotone _) (by split_ifs <;> norm_num)

theorem difference_degree_bound_one (T : Finset (AuxiliaryBounds ι κ φ s)) (i : Fin s) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) T) 1 m
      (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  witt_degree_bound_sub2 (witt_variable_degree_bound_one T _ rfl) (witt_variable_degree_bound_one T _ rfl)

theorem copy_degree_bound_univ (i : Fin s) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (witt_variable_degree_bound Finset.univ _ rfl).of_eq2 (by simp)

theorem copy_degree_bound_zero_of_lt {i i' : Fin s} (hi : i' < i) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (stageSlots2 κ i')) 0 m
      (indexedWittVariables (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : AuxiliaryBounds ι κ φ s) ∉ stageSlots2 κ i' := by
    simp [stageSlots2, not_le.2 hi]
  exact (witt_variable_degree_bound (stageSlots2 κ i') _ rfl).of_eq2 (by simp [h])

theorem original_mem_stage_slots (i : Fin s) (l : ι) : (.inl l : AuxiliaryBounds ι κ φ s) ∈ stageSlots2 κ i := by
  simp [stageSlots2]

theorem copy_mem_stage_slots (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : AuxiliaryBounds ι κ φ s) ∈ stageSlots2 κ i := by
  simp [stageSlots2]

theorem has_witt_degree_bound_coord_difference (i : Fin s) (y : AuxiliaryBounds ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration (coordinateDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (stageSlots2 κ i) (integerWittPoint p _ y)) (-1) m
      (coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := sub_const_vanishing_degree_bound (dep := coordinateDepth ι κ φ (m + 1) s) (K :=
      PrimeCoordinates.PrimeFieldClosure p) (n := m + 1) (stageSlots2 κ i)
    (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y) (.inl l : AuxiliaryBounds ι κ φ s) (show m <
        coordinateDepth ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := sub_const_vanishing_degree_bound (dep := coordinateDepth ι κ φ (m + 1) s) (K :=
      PrimeCoordinates.PrimeFieldClosure p) (n := m + 1) (stageSlots2 κ i)
    (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y) (.inr (.inr (.inr (.inl (i, l)))) : AuxiliaryBounds ι κ φ s)
    (show m < coordinateDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (original_mem_stage_slots i l)] at hm
  rw [if_pos (copy_mem_stage_slots i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - coordinateDepth ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - coordinateDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [CoordinateFamily.map_integer_family] at hm hc
  have hE : WittAuxiliary.HasWittDegreeBound (vanishingFiltration (coordinateDepth ι κ φ (m + 1) s)
      (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (stageSlots2 κ i) (integerWittPoint p _ y)) (-1) m
      (integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m + 1) s)) y (.inl l) -
        integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m +
            1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m +
              1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
            (coordinateDepth ι κ φ (m + 1) s)) (fun _ : AuxiliaryBounds ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      truncate_integer_family_of_mod_eq (hy l)
    have ht : WittVector.truncate (m + 1)
        (integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m + 1) s)) y (.inl l) -
          integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m +
              1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : coordDifferenceWitt (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((wittVariables p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (.inl l) -
          integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m + 1) s)) y (.inl l)) -
        (wittVariables p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, l))))) -
          integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m +
              1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m + 1) s)) y (.inl l) -
        integerWittPoint p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ (m +
            1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [coordDifferenceWitt, extendedWittVariables]
    abel
  rw [key]
  exact (witt_degree_bound_sub2 hm hc).add hE
end periodPoints2

end WittFiltrationBounds

open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (relax_weight_bound indicatorWeight_nonneg) in
theorem constant_tuple_expression_membership : WittExpansionRemainderMembership := by
  intro hLemma ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A hCSpec hASpec _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hStepEq : copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support,
        copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ :=
              φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← WittFiltrationBounds.eval_original_witt_family (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← WittFiltrationBounds.copy_add_difference_eq_original (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      ev_add_taylor _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittFiltrationBounds.eval_copy_witt_family]
  have hTermEq : ∀ J : WittMultiIndex (fun _ : ι => m + 1),
      copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ :=
            φ) (n := m + 1) p i) (monomial J 1) ∈
        weightAtMost p _ _ 1 hCSpec := by
    intro J
    have hB := WittFiltrationBounds.eval_weight_le (WittFiltrationBounds.coordinate_depth_le7 (ι := ι) (κ :=
        κ) (φ := φ) (s := s)) zero_le_one
      (WittFiltrationBounds.copy_degree_bound_univ (p := p) i) (deriv_mem_weightedDegLe J hC)
    have hH := WittFiltrationBounds.eval_monomial_weight_le (WittFiltrationBounds.coordinate_depth_le7 (ι :=
        ι) (κ := κ) (φ := φ) (s := s))
      (WittFiltrationBounds.difference_degree_bound_one (p := p) Finset.univ i) J 1
    rw [WittFiltrationBounds.eval_copy_witt_family, AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hB
    rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds.indicatorWeight_univ] at hH
    exact relax_weight_bound (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_weightAtMost hB hH)
  have hoff : ∀ J : WittMultiIndex (fun _ : ι => m + 1), indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N → ∀ i' : Fin s, i' < i →
      copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ :=
            φ) (n := m + 1) p i) (monomial J 1) ∈
        weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i')) (2 * errorThreshold2 k s * N) := by
    intro J hIndexJ i' hi'
    have hB := WittFiltrationBounds.eval_weight_le (WittFiltrationBounds.coordinate_depth_le7 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (WittFiltrationBounds.copy_degree_bound_zero_of_lt (p := p) hi') (deriv_mem_weightedDegLe J hC)
    have hH := WittFiltrationBounds.eval_monomial_weight_le (WittFiltrationBounds.coordinate_depth_le7 (ι :=
        ι) (κ := κ) (φ := φ) (s := s))
      (WittFiltrationBounds.difference_degree_bound_one (p := p) (stageSlots2 κ i') i) J 1
    rw [WittFiltrationBounds.eval_copy_witt_family] at hB
    exact relax_weight_bound (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hIndexJ)
      (mul_mem_weightAtMost hB hH)
  refine ⟨(wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter (fun J =>
      indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
    fun J hIndexJ => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hIndexJ).2
    exact ⟨hJ', hTermEq J, hoff J hJ'⟩
  ·
    have hsplit : copyIndex (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ :=
                φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ :=
                φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hStepEq, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support (fun J =>
            indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hSumFilter : ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ :=
                φ) (n := m + 1) p i) (monomial J 1) * A ∈
        truncatedSpace p (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) N :=
      Submodule.sum_mem _ fun J _ => mem_weight_lt_iff.2 fun a ha => (mem_weightAtMost_iff.1 (mul_mem_weightAtMost
          (hTermEq J) hA) a ha).trans_lt hN
    have hEvalBound : ∀ g : ι → Fin (vertexInputBound ι (m + 1) s k + 1),
        ∑ J ∈ (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ indexWeight p 1 J ≤ 2 * errorThreshold2 k s * N),
          copyRename (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (coordDifferenceWitt (κ := κ) (φ :=
                φ) (n := m + 1) p i) (monomial J 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p)
            (integerWittPoint p _ (y' (.inr (.inr (i, g))))) (indicatorWeight2 (stageSlots2 κ i))
          (2 * errorThreshold2 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : vertexInput (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            vertexInput (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [vertexInput]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J hIndexJ => ?_
      have hJ' : 2 * errorThreshold2 k s * N < indexWeight p 1 J := not_le.1 (Finset.mem_filter.1 hIndexJ).2
      have hI := WittFiltrationBounds.eval_monomial_translated_weight_above (WittFiltrationBounds.coordinate_depth_le7 (ι :=
          ι) (κ := κ) (φ := φ) (s := s))
        (WittFiltrationBounds.has_witt_degree_bound_coord_difference (p := p) i _ hy) hJ'
      have := mul_mem_vanishing_space (indicatorWeight_nonneg _) hI (copyRename (κ := κ) (φ :=
          φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hSumFilter, ?_⟩
    unfold stageGridConstraint
    refine WittFiltrationBounds.mem_join_expressions _ _ (hEvalBound _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hEvalBound g

end ArithmeticCore.ConstantTuple2
