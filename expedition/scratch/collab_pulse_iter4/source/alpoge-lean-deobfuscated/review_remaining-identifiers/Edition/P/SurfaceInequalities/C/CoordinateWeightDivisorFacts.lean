/- Reading edition
Proves that minimum orders of finitely many functions are attained, relates order divisors
to them, and shows effective divisors have nonnegative degree. Derives positivity and
finiteness facts for nonconstant functions.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

omit [IsCurveFunctionField Ω F] in
theorem low_attained_and_minimal {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0) (P : Place5 Ω F) :
    (∃ i, s i ≠ 0 ∧ P.order3 (s i) = low s P) ∧ ∀ i, s i ≠ 0 → low s P ≤ P.order3 (s i) := by
  have hfin : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.order3 (s i) = n}.Finite :=
    (Set.finite_range fun i => P.order3 (s i)).subset fun n ⟨i, _, e⟩ => ⟨i, e⟩
  obtain ⟨i, hi⟩ := h
  have hNonzero : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.order3 (s i) = n}.Nonempty := ⟨_, i, hi, rfl⟩
  refine ⟨Int.csInf_mem hNonzero hfin.bddBelow, fun j hj => ?_⟩
  exact csInf_le hfin.bddBelow ⟨j, hj, rfl⟩

theorem orderDivisor_eq_neg_low (hC : FunctionFieldInputs) {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0)
    (P : Place5 Ω F) : poleDivisor Ω s P = -low s P := by
  unfold poleDivisor
  apply Divisor2.assemble_apply
  have hsub : (Function.support fun P : Place5 Ω F => -low s P) ⊆
      ⋃ i : {i // s i ≠ 0}, {P : Place5 Ω F | P.order3 (s i) ≠ 0} := by
    intro Q hQ
    rw [Function.mem_support] at hQ
    obtain ⟨⟨i, hi, e⟩, -⟩ := low_attained_and_minimal s h Q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [e]
    intro h0
    apply hQ
    simp [h0]
  exact (Set.finite_iUnion fun i => hC.finiteSupport2 Ω F _ i.2).subset hsub

omit [IsCurveFunctionField Ω F] in
theorem degree_nonneg_of_effective3 {D : Divisor2 Ω F} (h : ∀ P, 0 ≤ D P) : 0 ≤ D.indexWeight :=
  Finsupp.sum_nonneg fun P _ => h P

omit [IsCurveFunctionField Ω F] in
theorem degree_pos_of_effective {D : Divisor2 Ω F} (h : ∀ P, 0 ≤ D P) {P : Place5 Ω F} (hP : 0 < D P) :
    0 < D.indexWeight := by
  have hm : P ∈ D.support := Finsupp.mem_support_iff.mpr hP.ne'
  have := Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) hm
  have e : D.indexWeight = ∑ Q ∈ D.support, D Q := rfl
  omega

theorem coordWeight_properties (hC : FunctionFieldInputs) (S : Finset F) (hS : HasNonzero2 S) :
    (∀ s ∈ S, s ∈ riemannRochSpace2 Ω (divisorOfFinset Ω S)) ∧ 0 ≤ (divisorOfFinset Ω S).indexWeight ∧ ∀ P : Place5 Ω F,
      divisorOfFinset Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.order3 s = -divisorOfFinset Ω S P := by
  obtain ⟨s0, hs0, hs0Ne⟩ := hS
  have hex : ∃ i : S, (fun s : S => (s : F)) i ≠ 0 := ⟨⟨s0, hs0⟩, hs0Ne⟩
  have hLowEq : ∀ P, divisorOfFinset Ω S P = -low (fun s : S => (s : F)) P := fun P => orderDivisor_eq_neg_low hC _ hex P
  refine ⟨fun s hs => ?_, ?_, fun P => ⟨hLowEq P, ?_⟩⟩
  · rw [hC.spaceMono Ω F]
    intro P
    by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      rw [hLowEq, neg_neg]
      exact (low_attained_and_minimal _ hex P).2 ⟨s, hs⟩ h0
  · have hle : ∀ P, 0 ≤ (divisorOfFinset Ω S + principalDivisor Ω s0) P := by
      intro P
      rw [Finsupp.add_apply, hLowEq, principal_divisor_apply2 hC.finiteSupport2 hs0Ne]
      have := (low_attained_and_minimal _ hex P).2 ⟨s0, hs0⟩ hs0Ne
      simp only at this
      omega
    have := degree_nonneg_of_effective3 hle
    rwa [Divisor2.degree_add3, hC.gluingBound Ω F s0 hs0Ne, add_zero] at this
  · obtain ⟨i, hi, e⟩ := (low_attained_and_minimal _ hex P).1
    exact ⟨i, i.2, hi, by rw [hLowEq, neg_neg]; exact e⟩

theorem mul_mem_space_iff (hC : FunctionFieldInputs) (a : F) (E : Divisor2 Ω F) (ha : a ≠ 0) (φ : F) :
    a * φ ∈ riemannRochSpace2 Ω (E - principalDivisor Ω a) ↔ φ ∈ riemannRochSpace2 Ω E := by
  rw [hC.spaceMono Ω F, hC.spaceMono Ω F]
  refine forall_congr' fun P => ?_
  rw [Finsupp.sub_apply, principal_divisor_apply2 hC.finiteSupport2 ha]
  by_cases hφ : φ = 0
  · simp [hφ, Place5.OrderAtLeast3]
  rw [P.upperTail_iff_of_ne_zero (mul_ne_zero ha hφ), P.upperTail_iff_of_ne_zero hφ, hC.existence3 Ω F P a φ ha hφ]
  omega

theorem coordWeight_degree_pos (hC : FunctionFieldInputs) (u : F) (hu : AllNonconstant Ω [u]) :
    0 < (divisorOfFinset Ω ({1, u} : Finset F)).indexWeight := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  have hu0 : u ≠ 0 := by simpa using hnc 0
  obtain ⟨P, hP⟩ : ∃ P : Place5 Ω F, ¬P.OrderAtLeast3 0 u := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨c, hc⟩ := hC.liftBound2 Ω F u h
    exact hnc c hc
  rw [P.upperTail_iff_of_ne_zero hu0] at hP
  have hm := (coordWeight_properties (Ω := Ω) hC ({1, u} : Finset F) (hasNonzero_pair_one u)).1
  have h1 : ∀ Q : Place5 Ω F, 0 ≤ divisorOfFinset Ω ({1, u} : Finset F) Q := by
    intro Q
    have := (hC.spaceMono Ω F _ 1).mp (hm 1 (by simp)) Q
    rw [Q.upperTail_iff_of_ne_zero one_ne_zero, Q.order_one13 hC.existence3] at this
    omega
  have h2 := (hC.spaceMono Ω F _ u).mp (hm u (by simp)) P
  rw [P.upperTail_iff_of_ne_zero hu0] at h2
  exact degree_pos_of_effective h1 (P := P) (by omega)

theorem finite_ramified_constants (hC : FunctionFieldInputs) (u : F) (hu : AllNonconstant Ω [u]) :
    {c : Ω | ∃ P : Place5 Ω F, 2 ≤ P.order3 (u - algebraMap Ω F c)}.Finite := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  obtain ⟨D, hD⟩ := hC.valMul2 Ω F u hnc
  let Φ : Frame Ω F := ⟨u, D, hD⟩
  refine ((Φ.K.support.finite_toSet).image fun P => P.val u).subset ?_
  rintro c ⟨P, hP⟩
  have hNonzero : u - algebraMap Ω F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hg : P.OrderAtLeast3 1 (u - algebraMap Ω F c) := (P.upperTail_iff_of_ne_zero hNonzero).mpr (by omega)
  refine ⟨P, ?_, P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul hg⟩
  have hz := P.order_uniformizer hC.valNeZero
  have hPVal := P.uniformizer_ne_zero4 hC.valNeZero
  obtain ⟨hDz, hK⟩ := Φ.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz
  set z := P.uniformizer5 with hzDef
  have hDzNe : D z ≠ 0 := hDz
  have hK' : Φ.K P = -(P.order3 (D z)) := hK
  let a : Derivation ℤ F F := (D z)⁻¹ • D.restrictScalars ℤ
  have ha : ∀ f, a f = (D z)⁻¹ * D f := fun f => by
    simp only [a, Derivation.smul_apply, Derivation.restrictScalars_apply, smul_eq_mul]
  set h := (u - algebraMap Ω F c) / z with hh
  have hgh : u - algebraMap Ω F c = z * h := by rw [hh, mul_div_cancel₀ _ hPVal]
  have hhNe : h ≠ 0 := div_ne_zero hNonzero hPVal
  have hValH : 1 ≤ P.order3 h := by
    rw [hh, P.order_div9 hC.existence3 hNonzero hPVal, hz]
    omega
  have hhMem : h ∈ P.R := (hC.hMemIff Ω F P h).mpr ((P.upperTail_iff_of_ne_zero hhNe).mpr (by omega))
  have key := (hC.latticeFrame Ω F P z a 0 hz (fun c' => by simp [ha])).1.mpr
    (by rw [ha, inv_mul_cancel₀ hDzNe]; exact P.R.one_mem) h hhMem
  have hTailAh : P.OrderAtLeast3 0 (a h) := (hC.hMemIff Ω F P _).mp key
  have hAEqInv : a (u - algebraMap Ω F c) = (D z)⁻¹ := by
    rw [ha, map_sub, D.map_algebraMap, hD, sub_zero, mul_one]
  have hAEqSum : a (u - algebraMap Ω F c) = z * a h + h * 1 := by
    rw [hgh, Derivation.leibniz, ha z, inv_mul_cancel₀ hDzNe, smul_eq_mul, smul_eq_mul]
  have hTailInv : P.OrderAtLeast3 1 ((D z)⁻¹) := by
    rw [← hAEqInv, hAEqSum]
    refine hC.dualSpan Ω F P 1 _ _ ?_ ?_
    · simpa using P.bounded_mul67 hC.existence3 ((P.upperTail_iff_of_ne_zero hPVal).mpr hz.ge) hTailAh
    · rw [mul_one]
      exact (P.upperTail_iff_of_ne_zero hhNe).mpr hValH
  rw [P.upperTail_iff_of_ne_zero (inv_ne_zero hDzNe), P.valuation_order_inv hC.existence3 hDzNe] at hTailInv
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hK']
  omega

end

theorem function_field_axioms_hold : CurveFactsReduction := by
  intro hB Ω F _ _ _ _
  exact ⟨fun S hS => coordWeight_properties hB.1 S hS, fun a E ha φ => mul_mem_space_iff hB.1 a E ha φ,
    fun u hu => ⟨finite_ramified_constants hB.1 u hu, coordWeight_degree_pos hB.1 u hu⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
