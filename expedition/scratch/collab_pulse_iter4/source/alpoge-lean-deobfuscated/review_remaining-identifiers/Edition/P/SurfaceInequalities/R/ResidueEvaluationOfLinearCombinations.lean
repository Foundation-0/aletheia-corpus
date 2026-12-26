/- Reading edition
Studies leading residues of elements twisted by uniformizer powers at each place, showing
order shifts, support criteria and linearity of residues for constant combinations, then
assembles the unit discriminant atlas reduction.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace unit_discriminant_atlas_reduction

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs)
include hC

theorem order_mul_uniformizer_pow {E : Divisor2 Ω F} {a : F} (ha0 : a ≠ 0) (P : Place5 Ω F) :
    P.order3 (a * P.uniformizer5 ^ E P) = P.order3 a + E P := by
  rw [hC.existence3 Ω F P _ _ ha0 (zpow_ne_zero _ (P.uniformizer_ne_zero4 hC.valNeZero)),
    P.order_zpow2 hC.existence3 (P.uniformizer_ne_zero4 hC.valNeZero), P.order_uniformizer hC.valNeZero, mul_one]

theorem order_add_nonneg {E : Divisor2 Ω F} {a : F} (ha : a ∈ riemannRochSpace2 Ω E) (ha0 : a ≠ 0) (P : Place5 Ω F) :
    0 ≤ P.order3 a + E P := by
  have h := order_nonneg_of_mem hC ha P
  rwa [P.upperTail_iff_of_ne_zero (mul_ne_zero ha0 (zpow_ne_zero _ (P.uniformizer_ne_zero4 hC.valNeZero))),
    order_mul_uniformizer_pow hC ha0] at h

theorem val_mul_uniformizer_eq_zero_iff {E : Divisor2 Ω F} {a : F} (ha : a ∈ riemannRochSpace2 Ω E) (ha0 : a ≠ 0) (P : Place5 Ω F) :
    P.val (a * P.uniformizer5 ^ E P) = 0 ↔ P.order3 a + E P ≠ 0 := by
  have hy : a * P.uniformizer5 ^ E P ≠ 0 :=
    mul_ne_zero ha0 (zpow_ne_zero _ (P.uniformizer_ne_zero4 hC.valNeZero))
  have h0 := order_add_nonneg hC ha ha0 P
  constructor
  · intro h
    have h1 := P.sub_val_upperTail hC.valMul (order_nonneg_of_mem hC ha P)
    rw [h, map_zero, sub_zero, P.upperTail_iff_of_ne_zero hy, order_mul_uniformizer_pow hC ha0] at h1
    omega
  · intro h
    apply P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
    rw [map_zero, sub_zero, P.upperTail_iff_of_ne_zero hy, order_mul_uniformizer_pow hC ha0]
    omega

theorem val_zero2 (P : Place5 Ω F) : P.val (0 : F) = 0 := by
  simpa using P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul (0 : Ω)

theorem val_linear_combination2 {ι : Type} (s : Finset ι) (c : ι → Ω) (f : ι → F) (P : Place5 Ω F)
    (hf : ∀ i ∈ s, P.OrderAtLeast3 0 (f i)) :
    P.OrderAtLeast3 0 (∑ i ∈ s, algebraMap Ω F (c i) * f i) ∧
      P.val (∑ i ∈ s, algebraMap Ω F (c i) * f i) = ∑ i ∈ s, c i * P.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using P.upperTail_zero2 0, by simpa using val_zero2 hC P⟩
  | insert j s hj ih =>
    obtain ⟨hg, hWitness⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfj := hf j (Finset.mem_insert_self j s)
    have hm : P.OrderAtLeast3 0 (algebraMap Ω F (c j) * f j) := by
      simpa using P.bounded_mul67 hC.existence3 (P.ordGe_zero_algebraMap hC.valZero (c j)) hfj
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨hC.dualSpan Ω F P 0 _ _ hm hg, ?_⟩
    rw [P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul hm hg, hWitness,
      P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (P.ordGe_zero_algebraMap hC.valZero (c j)) hfj,
      P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]

theorem mem_support_iff_val_eq_zero {E : Divisor2 Ω F} {a : F} (ha : a ∈ riemannRochSpace2 Ω E) (ha0 : a ≠ 0) (P : Place5 Ω F) :
    P ∈ (principalDivisor Ω a + E).support ↔ P.val (a * P.uniformizer5 ^ E P) = 0 := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 ha0,
    val_mul_uniformizer_eq_zero_iff hC ha ha0]

end

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]

variable (Ω) in
def constantCombination (S : Finset F) (l : S → L) : F := ∑ i : S, mapConstant Ω (l i) * (i : F)

def normalizedResidue (S : Finset F) (P : Place5 Ω F) (i : S) : Ω := P.val ((i : F) * P.uniformizer5 ^ divisorOfFinset Ω S P)

omit [IsCurveFunctionField Ω F] in
theorem constantCombination_mem {S : Finset F} (hS : ∀ s ∈ S, s ∈ riemannRochSpace2 Ω (divisorOfFinset Ω S)) (l : S → L) :
    constantCombination Ω S l ∈ riemannRochSpace2 Ω (divisorOfFinset Ω S) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  show algebraMap Ω F (algebraMap L Ω (l i)) * (i : F) ∈ riemannRochSpace2 Ω (divisorOfFinset Ω S)
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hS i i.2)

theorem val_constantCombination (hC : FunctionFieldInputs) {S : Finset F} (hS : ∀ s ∈ S, s ∈ riemannRochSpace2 Ω (divisorOfFinset Ω S)) (l : S → L)
    (P : Place5 Ω F) :
    P.val (constantCombination Ω S l * P.uniformizer5 ^ divisorOfFinset Ω S P) = ∑ i, algebraMap L Ω (l i) * normalizedResidue S P i := by
  simp only [constantCombination, Finset.sum_mul, mul_assoc]
  exact (val_linear_combination2 hC Finset.univ (fun i => algebraMap L Ω (l i))
    (fun i : S => (i : F) * P.uniformizer5 ^ divisorOfFinset Ω S P) P fun i _ => order_nonneg_of_mem hC (hS i i.2) P).2

omit [IsCurveFunctionField Ω F] in
theorem leadingValue_eq_sup {S : Finset F} (P : Place5 Ω F) (h : divisorOfFinset Ω S P = -low (fun s : S => (s : F)) P)
    (b : Valuation Ω ℝ≥0) :
    localizationAt (fun s : S => (s : F)) P b = Finset.univ.sup fun i => b (normalizedResidue S P i) := by
  simp only [localizationAt, normalizedResidue, h, zpow_neg, div_eq_mul_inv]

end

end unit_discriminant_atlas_reduction

theorem unit_discriminant_atlas_reduction : GrowthFunctionReduction := by
  intro hB hAv hMain L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ _ S hS hSCond Q hQ
  have hC := hB.1
  obtain ⟨hSetProps, -, hFiniteFibers⟩ := hMain Ω F
  obtain ⟨hmem, -, hWitness2⟩ := hSetProps S hS
  obtain ⟨hA1, hA2, hAuxBound⟩ := hAv L Ω t hL S
  have := hL.baseClosed
  have hValNeZero : ∀ P : Place5 Ω F, unit_discriminant_atlas_reduction.normalizedResidue S P ≠ 0 := by
    intro P h
    obtain ⟨-, s, hs, hs0, hsVal⟩ := hWitness2 P
    exact (unit_discriminant_atlas_reduction.val_mul_uniformizer_eq_zero_iff hC (hmem s hs) hs0 P).mp (congrFun h ⟨s, hs⟩) (by omega)
  obtain ⟨z0, hz0Ne, hz0Spec⟩ := hA2 F (fun i : S => (i : F)) hS.coe_ne_zero2
  obtain ⟨relativeMass, hRelMassSpec⟩ := hA1 (insert z0 Q) (by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => hz0Ne h.symm, hQ⟩)
  have hs0 : unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass ≠ 0 := by
    have := hz0Spec relativeMass (hRelMassSpec z0 (Finset.mem_insert_self _ _))
    simp only [Algebra.smul_def] at this
    exact this
  have hMassMem2 := unit_discriminant_atlas_reduction.constantCombination_mem hmem relativeMass
  have hValAux := unit_discriminant_atlas_reduction.mem_support_iff_val_eq_zero hC hMassMem2 hs0
  obtain ⟨supportPoint, hP2⟩ : (principalDivisor Ω (unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass) + divisorOfFinset Ω S).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h
    have h1 := congrArg Divisor2.indexWeight h
    have h0 : Divisor2.indexWeight (0 : Divisor2 Ω F) = 0 := by simp [Divisor2.indexWeight]
    rw [Divisor2.degree_add3, hC.gluingBound Ω F _ hs0, h0] at h1
    omega
  have := hC.liftExt Ω F
  obtain ⟨freshPoint, hP1⟩ := Infinite.exists_notMem_finset (principalDivisor Ω (unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass) + divisorOfFinset Ω S).support
  have hWeightedSumNeZero2 : ∑ i, algebraMap L Ω (relativeMass i) * unit_discriminant_atlas_reduction.normalizedResidue S freshPoint i ≠ 0 := by
    rw [← unit_discriminant_atlas_reduction.val_constantCombination hC hmem relativeMass freshPoint]
    exact fun h => hP1 ((hValAux freshPoint).mpr h)
  obtain ⟨-, exceptSet, hQBound, hLowerBound2⟩ := hAuxBound (unit_discriminant_atlas_reduction.normalizedResidue S freshPoint) relativeMass hWeightedSumNeZero2
  have hz : ∀ P : Place5 Ω F, ∃ z : S → L, z ≠ 0 ∧ ∀ l : S → L, l ⬝ᵥ z ≠ 0 →
      ∑ i, algebraMap L Ω (l i) • unit_discriminant_atlas_reduction.normalizedResidue S P i ≠ 0 := fun P => hA2 Ω (unit_discriminant_atlas_reduction.normalizedResidue S P) (hValNeZero P)
  choose xCoord4 hNoPole hzf using hz
  obtain ⟨l1, hl1Spec⟩ := hA1 (exceptSet ∪ (principalDivisor Ω (unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass) + divisorOfFinset Ω S).support.image xCoord4) (by
    rw [Finset.mem_union, not_or, Finset.mem_image]
    exact ⟨hQBound, fun ⟨P, _, h⟩ => hNoPole P h⟩)
  have hV1 : ∀ P ∈ (principalDivisor Ω (unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass) + divisorOfFinset Ω S).support,
      ∑ i, algebraMap L Ω (l1 i) * unit_discriminant_atlas_reduction.normalizedResidue S P i ≠ 0 := fun P hP => by
    have := hzf P l1 (hl1Spec _ (Finset.mem_union_right _ (Finset.mem_image_of_mem xCoord4 hP)))
    simpa only [smul_eq_mul] using this
  have hPlaceCondition := hV1 supportPoint hP2
  have hp2 := (hAuxBound (unit_discriminant_atlas_reduction.normalizedResidue S supportPoint) l1 hPlaceCondition).1
  have hl1Bound := hLowerBound2 l1 (fun z hz => hl1Spec z (Finset.mem_union_left _ hz)) _ hp2
  have hLinearMem := unit_discriminant_atlas_reduction.constantCombination_mem hmem l1
  have hs1 : unit_discriminant_atlas_reduction.constantCombination Ω S l1 ≠ 0 := fun h => hPlaceCondition (by
    rw [← unit_discriminant_atlas_reduction.val_constantCombination hC hmem l1 supportPoint, h, zero_mul, unit_discriminant_atlas_reduction.val_zero2 hC])
  have hRatioProp : AllNonconstant Ω [-unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass / unit_discriminant_atlas_reduction.constantCombination Ω S l1] := by
    intro v hWitness e he
    rw [List.mem_singleton] at hWitness
    subst hWitness
    have h1 : unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass = algebraMap Ω F (-e) * unit_discriminant_atlas_reduction.constantCombination Ω S l1 := by
      rw [map_neg, ← he, neg_div, neg_neg, div_mul_cancel₀ _ hs1]
    have h2 := (hValAux supportPoint).mp hP2
    rw [h1, mul_assoc, supportPoint.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul
      (supportPoint.ordGe_zero_algebraMap hC.valZero _) (order_nonneg_of_mem hC hLinearMem supportPoint),
      supportPoint.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul, unit_discriminant_atlas_reduction.val_constantCombination hC hmem l1 supportPoint] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [neg_eq_zero.mp h3, map_zero, div_eq_zero_iff] at he
      rcases he with h4 | h4
      · exact hs0 (neg_eq_zero.mp h4)
      · exact hs1 h4
    · exact hPlaceCondition h3
  have hPreFinite := Set.Finite.preimage (f := algebraMap L Ω)
    (fun _ _ _ _ h => (algebraMap L Ω).injective h) (hFiniteFibers _ hRatioProp).1
  have hfin := ((hl1Bound.union hPreFinite).union
    (Q.image fun z => -(relativeMass ⬝ᵥ z) / (l1 ⬝ᵥ z)).finite_toSet).union (Set.finite_singleton 0)
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at hc
  obtain ⟨⟨⟨hCoeffData, hCoeffCondition3⟩, hcProp⟩, hc0⟩ := hc
  have hsplit : ∀ P : Place5 Ω F,
      P.val (unit_discriminant_atlas_reduction.constantCombination Ω S (fun i => relativeMass i + c * l1 i) * P.uniformizer5 ^ divisorOfFinset Ω S P) =
        P.val (unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass * P.uniformizer5 ^ divisorOfFinset Ω S P) +
          algebraMap L Ω c * P.val (unit_discriminant_atlas_reduction.constantCombination Ω S l1 * P.uniformizer5 ^ divisorOfFinset Ω S P) := by
    intro P
    simp only [unit_discriminant_atlas_reduction.val_constantCombination hC hmem, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hsum : unit_discriminant_atlas_reduction.constantCombination Ω S (fun i => relativeMass i + c * l1 i) =
      unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass + algebraMap Ω F (algebraMap L Ω c) * unit_discriminant_atlas_reduction.constantCombination Ω S l1 := by
    simp only [unit_discriminant_atlas_reduction.constantCombination, mapConstant, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have ha0 : unit_discriminant_atlas_reduction.constantCombination Ω S (fun i => relativeMass i + c * l1 i) ≠ 0 := by
    intro h
    have h1 := hsplit supportPoint
    rw [h, zero_mul, unit_discriminant_atlas_reduction.val_zero2 hC, (hValAux supportPoint).mp hP2, zero_add,
      unit_discriminant_atlas_reduction.val_constantCombination hC hmem l1 supportPoint] at h1
    exact mul_ne_zero ((map_ne_zero _).mpr hc0) hPlaceCondition h1.symm
  have ham := unit_discriminant_atlas_reduction.constantCombination_mem hmem (fun i => relativeMass i + c * l1 i)
  refine ⟨fun i => relativeMass i + c * l1 i, unit_discriminant_atlas_reduction.constantCombination Ω S (fun i => relativeMass i + c * l1 i),
    (principalDivisor Ω (unit_discriminant_atlas_reduction.constantCombination Ω S (fun i => relativeMass i + c * l1 i)) + divisorOfFinset Ω S).support, ?_, rfl, ?_, ?_⟩
  ·
    intro z hz h
    have hDotAdd : (fun i => relativeMass i + c * l1 i) ⬝ᵥ z = relativeMass ⬝ᵥ z + c * (l1 ⬝ᵥ z) := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hDotAdd] at h
    have h0 := hRelMassSpec z (Finset.mem_insert_of_mem hz)
    by_cases h1 : l1 ⬝ᵥ z = 0
    · rw [h1, mul_zero, add_zero] at h
      exact h0 h
    · apply hcProp
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      rw [div_eq_iff h1]
      linear_combination -h
  ·
    refine ⟨ha0, ⟨_, rfl⟩, ?_⟩
    ext P
    have hValShift : (principalDivisor Ω (unit_discriminant_atlas_reduction.constantCombination Ω S (fun i => relativeMass i + c * l1 i)) + divisorOfFinset Ω S) P =
        P.order3 (unit_discriminant_atlas_reduction.constantCombination Ω S (fun i => relativeMass i + c * l1 i)) + divisorOfFinset Ω S P := by
      rw [Finsupp.add_apply, principal_divisor_apply2 hC.finiteSupport2 ha0]
    have hn := unit_discriminant_atlas_reduction.order_add_nonneg hC ham ha0 P
    have hle : P.order3 (unit_discriminant_atlas_reduction.constantCombination Ω S (fun i => relativeMass i + c * l1 i)) + divisorOfFinset Ω S P ≤ 1 := by
      by_contra hgt
      by_cases h1 : P.val (unit_discriminant_atlas_reduction.constantCombination Ω S l1 * P.uniformizer5 ^ divisorOfFinset Ω S P) = 0
      · have hP : P ∉ (principalDivisor Ω (unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass) + divisorOfFinset Ω S).support := fun hP =>
          hV1 P hP (by rw [← unit_discriminant_atlas_reduction.val_constantCombination hC hmem l1 P]; exact h1)
        have h0 : P.val (unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass * P.uniformizer5 ^ divisorOfFinset Ω S P) ≠ 0 := fun h =>
          hP ((hValAux P).mpr h)
        have h2 := hsplit P
        rw [h1, mul_zero, add_zero] at h2
        have h3 := (unit_discriminant_atlas_reduction.val_mul_uniformizer_eq_zero_iff hC ham ha0 P).mpr (by omega)
        rw [h2] at h3
        exact h0 h3
      · have hOrderWeightZero : P.order3 (unit_discriminant_atlas_reduction.constantCombination Ω S l1) + divisorOfFinset Ω S P = 0 := by
          by_contra h
          exact h1 ((unit_discriminant_atlas_reduction.val_mul_uniformizer_eq_zero_iff hC hLinearMem hs1 P).mpr h)
        have hdc : unit_discriminant_atlas_reduction.constantCombination Ω S l1 * (unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass / unit_discriminant_atlas_reduction.constantCombination Ω S l1) =
            unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass := mul_div_cancel₀ _ hs1
        have hu : unit_discriminant_atlas_reduction.constantCombination Ω S (fun i => relativeMass i + c * l1 i) = -unit_discriminant_atlas_reduction.constantCombination Ω S l1 *
            (-unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass / unit_discriminant_atlas_reduction.constantCombination Ω S l1 - algebraMap Ω F (algebraMap L Ω c)) := by
          rw [hsum]
          linear_combination -hdc
        have hRatioDiff : -unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass / unit_discriminant_atlas_reduction.constantCombination Ω S l1 -
            algebraMap Ω F (algebraMap L Ω c) ≠ 0 := by
          intro h
          rw [h, mul_zero] at hu
          exact ha0 hu
        have h4 := hC.existence3 Ω F P _ _ (neg_ne_zero.mpr hs1) hRatioDiff
        rw [← hu, P.order_neg10 hC.existence3] at h4
        apply hCoeffCondition3
        show ∃ P : Place5 Ω F, 2 ≤ P.order3 (-unit_discriminant_atlas_reduction.constantCombination Ω S relativeMass / unit_discriminant_atlas_reduction.constantCombination Ω S l1 -
          algebraMap Ω F (algebraMap L Ω c))
        exact ⟨P, by omega⟩
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    rw [hValShift]
    split_ifs <;> omega
  ·
    intro b
    by_cases hb : b.1 (∑ i, algebraMap L Ω (l1 i) * unit_discriminant_atlas_reduction.normalizedResidue S supportPoint i) =
        Finset.univ.sup fun i => b.1 (unit_discriminant_atlas_reduction.normalizedResidue S supportPoint i)
    · refine ⟨supportPoint, ?_⟩
      rw [hsplit, (hValAux supportPoint).mp hP2, zero_add, unit_discriminant_atlas_reduction.val_constantCombination hC hmem l1 supportPoint, map_mul, b.2.1 c hc0,
        one_mul, hb, unit_discriminant_atlas_reduction.leadingValue_eq_sup supportPoint (hWitness2 supportPoint).1]
    · refine ⟨freshPoint, ?_⟩
      rw [unit_discriminant_atlas_reduction.val_constantCombination hC hmem _ freshPoint, unit_discriminant_atlas_reduction.leadingValue_eq_sup freshPoint (hWitness2 freshPoint).1]
      by_contra h
      exact hCoeffData ⟨b, hb, h⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
