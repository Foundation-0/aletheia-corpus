/- Reading edition
Defines the minimal pole order of a nonzero tuple of function field elements at each
place, shows it is attained and finite in support, and proves invariance under reindexing
tuples with equal range.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Vanishing2

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] [Fintype ι]
  [Fintype κ] {t : Ω}

theorem orders_finite (s : ι → F) (P : Place5 Ω F) : {n | ∃ i, s i ≠ 0 ∧ P.order3 (s i) = n}.Finite :=
  (Set.finite_range fun i => P.order3 (s i)).subset fun n ⟨i, _, hi⟩ => ⟨i, hi⟩

theorem exists_attains_low {s : ι → F} (hs : s ≠ 0) (P : Place5 Ω F) : ∃ i, s i ≠ 0 ∧ P.order3 (s i) = low s P := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h := Int.csInf_mem (s := {n | ∃ i, s i ≠ 0 ∧ P.order3 (s i) = n}) ⟨_, i, hi, rfl⟩ (orders_finite s P).bddBelow
  exact h

theorem low_le_order {s : ι → F} (P : Place5 Ω F) {i : ι} (hi : s i ≠ 0) : low s P ≤ P.order3 (s i) :=
  csInf_le (orders_finite s P).bddBelow ⟨i, hi, rfl⟩

theorem upperTail_low (s : ι → F) (P : Place5 Ω F) (i : ι) : P.OrderAtLeast3 (low s P) (s i) := by
  by_cases hi : s i = 0
  · exact Or.inl hi
  · exact Or.inr (low_le_order P hi)

theorem low_support_finite (hC : FunctionFieldInputs) {s : ι → F} (hs : s ≠ 0) :
    (Function.support fun P : Place5 Ω F => -low s P).Finite := by
  have hfin : ∀ i, {P : Place5 Ω F | s i ≠ 0 ∧ P.order3 (s i) ≠ 0}.Finite := by
    intro i
    by_cases hi : s i = 0
    · simp [hi]
    · exact (hC.finiteSupport2 Ω F (s i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset ?_
  intro P hP
  rw [Function.mem_support] at hP
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  obtain ⟨i, hi, e⟩ := exists_attains_low hs P
  exact hP (by rw [← e, hn i hi, neg_zero])

theorem divisor_apply_eq_neg_low (hC : FunctionFieldInputs) {s : ι → F} (hs : s ≠ 0) (P : Place5 Ω F) : poleDivisor Ω s P = -low s P := by
  unfold poleDivisor
  rw [ValuedFunctionFields.Divisor2.assemble_apply _ (low_support_finite hC hs)]

theorem compare_ne_zero (hC : FunctionFieldInputs) {s : ι → F} (hs : s ≠ 0) (P : Place5 Ω F) (b : Valuation Ω ℝ≥0) :
    localizationAt s P b ≠ 0 := by
  obtain ⟨i, hi, e⟩ := exists_attains_low hs P
  obtain ⟨-, -, h3⟩ := divide_uniformizer_power_unit hC P hi
  rw [e] at h3
  have h4 : 0 < b (P.val (s i / P.uniformizer5 ^ low s P)) := pos_iff_ne_zero.2 ((map_ne_zero b).2 h3)
  exact (h4.trans_le (Finset.le_sup (f := fun i => b (P.val (s i / P.uniformizer5 ^ low s P))) (Finset.mem_univ i))).ne'

theorem dim_sup_eq_min {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : size2 (x ⊔ y) = min (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.2 h, min_eq_right (neg_log_le_of_le hx h)]
  · rw [sup_eq_left.2 h, min_eq_left (neg_log_le_of_le hy h)]

theorem finiteDegreeSteps_finset_sup (hm : MeanValueAxioms L t) {J : Type} (c : J → Ω) :
    ∀ T : Finset J, T.Nonempty → (∀ j ∈ T, c j ≠ 0) → IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (T.sup fun j => b.1 (c j))) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a T ha ih =>
    intro _ hc
    have h1 := (hm.product (c a) (hc a (Finset.mem_insert_self a T))).1
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using h1
    · have h2 := ih hT fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have h3 := IsAdmissiblePlaceFunction.map₂ hm.both (fun u v => min u v) (by simp) h1 h2
      refine (congrArg IsAdmissiblePlaceFunction (funext fun b => ?_)).mpr h3
      obtain ⟨j, hj⟩ := hT
      have hp : 0 < T.sup fun j => b.1 (c j) :=
        (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc j (Finset.mem_insert_of_mem hj)))).trans_le
          (Finset.le_sup (f := fun j => b.1 (c j)) hj)
      rw [Finset.sup_insert]
      exact dim_sup_eq_min (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc a (Finset.mem_insert_self a T)))) hp

theorem sup_univ_eq_sup_filter_ne_zero {J : Type} [Fintype J] (b : Valuation Ω ℝ≥0) (c : J → Ω) :
    (Finset.univ.sup fun j => b (c j)) = (Finset.univ.filter fun j => c j ≠ 0).sup fun j => b (c j) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · exact Finset.le_sup (f := fun j => b (c j)) (by simp [hj])
  · exact Finset.sup_mono (Finset.filter_subset _ _)

theorem finiteDegreeSteps_compare (k : GaloisBasis) (ht : FunctionFieldBase L t) {s : ι → F} (hs : s ≠ 0) (P : Place5 Ω F) :
    IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (localizationAt s P b.1)) := by
  obtain ⟨i, hi, e⟩ := exists_attains_low hs P
  obtain ⟨-, -, h3⟩ := divide_uniformizer_power_unit k.saturated_of_lift_base P hi
  rw [e] at h3
  have h := finiteDegreeSteps_finset_sup (k.hMoment3 ht) (fun i => P.val (s i / P.uniformizer5 ^ low s P))
    (Finset.univ.filter fun j => P.val (s j / P.uniformizer5 ^ low s P) ≠ 0) ⟨i, by simp [h3]⟩
    (fun j hj => (Finset.mem_filter.1 hj).2)
  refine (congrArg IsAdmissiblePlaceFunction (funext fun b => ?_)).mpr h
  exact congrArg size2 (sup_univ_eq_sup_filter_ne_zero b.1 (fun i => P.val (s i / P.uniformizer5 ^ low s P)))

theorem affineHeight_nonneg3 (k : GaloisBasis) (ht : FunctionFieldBase L t) {s : ι → F} (hs : s ≠ 0) (P : Place5 Ω F) :
    0 ≤ negativeFirstMoment L s t P := by
  obtain ⟨i, hi, e⟩ := exists_attains_low hs P
  obtain ⟨-, -, h3⟩ := divide_uniformizer_power_unit k.saturated_of_lift_base P hi
  rw [e] at h3
  have hm := k.hMoment3 ht
  have hp := hm.product _ h3
  have hle := hm.linear2.mono hm.both (finiteDegreeSteps_compare k ht hs P) hp.1 fun b => neg_log_le_of_le
    (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h3))
    (Finset.le_sup (f := fun i => b.1 (P.val (s i / P.uniformizer5 ^ low s P))) (Finset.mem_univ i))
  unfold negativeFirstMoment
  linarith [hp.2]

theorem divisor_degree_nonneg (k : GaloisBasis) {s : ι → F} (hs : s ≠ 0) : 0 ≤ (poleDivisor Ω s).indexWeight := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : 0 ≤ (principalDivisor Ω (s i) + poleDivisor Ω s).indexWeight := Finsupp.sum_nonneg fun P _ => by
    show 0 ≤ (principalDivisor Ω (s i) + poleDivisor Ω s) P
    rw [Finsupp.add_apply, ValuedFunctionFields.principal_divisor_apply2 k.saturated_of_lift_base.finiteSupport2 hi, divisor_apply_eq_neg_low k.saturated_of_lift_base hs]
    linarith [low_le_order P hi]
  rw [Divisor2.degree_add3, k.saturated_of_lift_base.gluingBound Ω F (s i) hi] at h
  linarith

theorem comb_mem_space (k : GaloisBasis) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : constLinearCombination Ω s l ∈ riemannRochSpace2 Ω (poleDivisor Ω s) := by
  rw [k.saturated_of_lift_base.spaceMono Ω F (poleDivisor Ω s) (constLinearCombination Ω s l)]
  intro P
  rw [divisor_apply_eq_neg_low k.saturated_of_lift_base hs, neg_neg]
  unfold constLinearCombination
  refine P.bounded_sum27 k.saturated_of_lift_base.dualSpan _ _ _ fun i _ => ?_
  by_cases hl : algebraMap L Ω (l i) = 0
  · exact Or.inl (by simp [mapConstant, hl])
  · by_cases hi : s i = 0
    · exact Or.inl (by simp [hi])
    · refine Or.inr ?_
      rw [mapConstant, P.order_const_mul k.saturated_of_lift_base.existence3 k.saturated_of_lift_base.valZero hl (s i)]
      exact low_le_order P hi

theorem shifted_degree_eq (k : GaloisBasis) (s : ι → F) {σ : F} (hσ : σ ≠ 0) : (sectionDivisor Ω s σ).indexWeight = (poleDivisor Ω s).indexWeight := by
  rw [sectionDivisor, Divisor2.degree_add3, k.saturated_of_lift_base.gluingBound Ω F σ hσ, zero_add]

theorem mem_space_iff_shifted_nonneg (k : GaloisBasis) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    σ ∈ riemannRochSpace2 Ω (poleDivisor Ω s) ↔ 0 ≤ sectionDivisor Ω s σ := by
  rw [k.saturated_of_lift_base.spaceMono Ω F (poleDivisor Ω s) σ, Finsupp.le_def]
  refine forall_congr' fun P => ?_
  rw [P.upperTail_iff_of_ne_zero hσ]
  simp only [sectionDivisor, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    ValuedFunctionFields.principal_divisor_apply2 k.saturated_of_lift_base.finiteSupport2 hσ, divisor_apply_eq_neg_low k.saturated_of_lift_base hs]
  constructor <;> intro h <;> linarith

section Range

variable {s : ι → F} {s' : κ → F}

theorem exists_index_of_range_eq (h : Set.range s' = Set.range s) (i : κ) : ∃ j, s j = s' i := by
  have : s' i ∈ Set.range s := by rw [← h]; exact Set.mem_range_self i
  exact this

theorem exists_index_of_range_eq_symm (h : Set.range s' = Set.range s) (i : ι) : ∃ j, s' j = s i := by
  have : s i ∈ Set.range s' := by rw [h]; exact Set.mem_range_self i
  exact this

theorem low_eq_of_range_eq (h : Set.range s' = Set.range s) (P : Place5 Ω F) : low s' P = low s P := by
  unfold low
  congr 1
  ext n
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := exists_index_of_range_eq h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := exists_index_of_range_eq_symm h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩

theorem univ_sup_eq_of_range_eq {M : Type} [SemilatticeSup M] [OrderBot M] (h : Set.range s' = Set.range s) (f : F → M) :
    (Finset.univ.sup fun i => f (s' i)) = Finset.univ.sup fun i => f (s i) := by
  have e : Finset.univ.image s' = Finset.univ.image s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.1 h a
  calc (Finset.univ.sup fun i => f (s' i)) = (Finset.univ.image s').sup f := (Finset.sup_image _ _ _).symm
    _ = (Finset.univ.image s).sup f := by rw [e]
    _ = _ := Finset.sup_image _ _ _

theorem divisor_eq_of_range_eq (h : Set.range s' = Set.range s) : poleDivisor Ω s' = poleDivisor Ω s := by
  simp only [poleDivisor, low_eq_of_range_eq h]

theorem compare_eq_of_range_eq (h : Set.range s' = Set.range s) (P : Place5 Ω F) (b : Valuation Ω ℝ≥0) :
    localizationAt s' P b = localizationAt s P b := by
  unfold localizationAt
  rw [low_eq_of_range_eq h P]
  exact univ_sup_eq_of_range_eq h fun a => b (P.val (a / P.uniformizer5 ^ low s P))

theorem sectionGauge_eq_of_range_eq (h : Set.range s' = Set.range s) (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) :
    sectionGauge s' n b φ = sectionGauge s n b φ := by
  unfold sectionGauge
  have key : ∀ (V : ValuationSubring F) (c : Ω),
      (∃ i, ∃ a ∈ V, φ = c • (a * s' i ^ n)) ↔ ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n) := by
    intro V c
    constructor
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := exists_index_of_range_eq h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := exists_index_of_range_eq_symm h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
  simp only [key]

theorem padded_of_range_eq (h : Set.range s' = Set.range s) {Φ : Finset F} (hc : ContainsSectionRatios Φ s) : ContainsSectionRatios Φ s' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc.1
  obtain ⟨j, hj⟩ := exists_index_of_range_eq_symm h i
  refine ⟨Function.ne_iff.2 ⟨j, by rw [hj]; exact hi⟩, fun a c => ?_⟩
  obtain ⟨a', ha⟩ := exists_index_of_range_eq h a
  obtain ⟨c', hc'⟩ := exists_index_of_range_eq h c
  rw [← ha, ← hc']
  exact hc.2 a' c'

theorem growth_of_range_eq (h : Set.range s' = Set.range s) {Φ : Finset F} {σ : F} (hg : Good L t Φ s σ) :
    Good L t Φ s' σ := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1, by rw [divisor_eq_of_range_eq h]; exact h2, fun b => ?_⟩
  obtain ⟨S, M, r, hM, hF, hRSpec⟩ := h3 b
  refine ⟨S, M, r, hM, hF, fun i => ?_⟩
  rw [hRSpec i]
  congr 1
  exact (univ_sup_eq_of_range_eq h fun a => M.v i a).symm

end Range

end Vanishing2

theorem gradedFamily_of_arithmetic : GradedFamilyStep := by
  intro k L Ω F _ _ _ _ _ _ t ht ι _ s hs
  refine ⟨fun P => ⟨divisor_apply_eq_neg_low k.saturated_of_lift_base hs P, upperTail_low s P, exists_attains_low hs P,
    fun b => compare_ne_zero k.saturated_of_lift_base hs P b.1, finiteDegreeSteps_compare k ht hs P, affineHeight_nonneg3 k ht hs P⟩,
    divisor_degree_nonneg k hs, comb_mem_space k hs, fun σ hσ => ⟨shifted_degree_eq k s hσ, mem_space_iff_shifted_nonneg k hs hσ⟩,
    fun κ _ s' h => ⟨divisor_eq_of_range_eq h, funext fun P => by simp only [negativeFirstMoment, compare_eq_of_range_eq h],
      fun n b => funext (sectionGauge_eq_of_range_eq h n b), fun Φ => ⟨padded_of_range_eq h, fun σ hσ => growth_of_range_eq h hσ⟩⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
