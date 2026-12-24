/- Reading edition
Shows algebraic elements over an algebraically closed field are constants, bounds the pole
degree of quotients of canonical sections by 2g − 2, and deduces a universal
transcendental generator of degree at most 2g − 2.
-/

import P.Arithmetic.C.CurveFieldReductionStatements
import P.Arithmetic.A.AutomorphismStableCanonicalSections

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3

open Module IntermediateField

namespace UniversalDegree

theorem exists_const_of_isAlgebraic5 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
    {t : F} (h : IsAlgebraic Ω t) : ∃ c, algebraMap Ω F c = t := by
  have : Algebra.IsAlgebraic Ω Ω⟮t⟯ := isAlgebraic_adjoin_simple h.isIntegral
  have ht : t ∈ (⊥ : IntermediateField Ω F) :=
    eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮t⟯ ▸ mem_adjoin_simple_self Ω t
  exact mem_bot.1 ht

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem pole_degree_quotient_le (cl : FunctionFieldInputs) (X : Frame Ω F) {q₁ q₂ : F} (h₁ : q₁ ∈ riemannRochSpace2 Ω X.K)
    (h₂ : q₂ ∈ riemannRochSpace2 Ω X.K) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (principalDivisor Ω (q₂ / q₁)).poleDegree ≤ 2 * (genus2 Ω F : ℤ) - 2 := by
  classical
  rw [cl.spaceMono] at h₁ h₂
  have hDegEq : (X.K + principalDivisor Ω q₁).indexWeight = 2 * (genus2 Ω F : ℤ) - 2 := by
    rw [Divisor2.degree_add3, cl.degreeAdd Ω F X, cl.gluingBound Ω F q₁ hq₁, add_zero]
  have ht : q₂ / q₁ ≠ 0 := div_ne_zero hq₂ hq₁
  have hPoleLe : ∀ P : Place5 Ω F, max 0 (-(principalDivisor Ω (q₂ / q₁) P)) ≤ (X.K + principalDivisor Ω q₁) P := fun P => by
    have a₁ := (P.upperTail_iff_of_ne_zero hq₁).1 (h₁ P)
    have a₂ := (P.upperTail_iff_of_ne_zero hq₂).1 (h₂ P)
    rw [Finsupp.add_apply, principal_divisor_apply2 cl.finiteSupport2 hq₁, principal_divisor_apply2 cl.finiteSupport2 ht,
      P.order_div9 cl.existence3 hq₂ hq₁]
    omega
  rw [← hDegEq]
  unfold Divisor2.poleDegree Divisor2.indexWeight
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => by simp,
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => rfl]
  exact Finset.sum_le_sum fun P _ => hPoleLe P

end UniversalDegree

theorem universal_generator_low_degree : BoundedDegreeOfScalarDescent := by
  intro hClass _ form g hg Ω F _ _ _ _ hG
  have := hG.saturated_of_lift_base
  have := hG.saturated_of_lift_base.isAlgClosed2
  have cl := hClass.saturated_of_lift_base
  obtain ⟨-, hFormProp, -⟩ := form g hg Ω F hG
  obtain ⟨x, hxU, hxc⟩ : ∃ x ∈ semilinearFixedField Ω F, ∀ c : Ω, x ≠ algebraMap Ω F c := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, -⟩ := hG.saturated_of_lift_base.exists_transcendental5
    have hle : Submodule.span Ω (semilinearFixedField Ω F : Set F) ≤ LinearMap.range (Algebra.linearMap Ω F) :=
      Submodule.span_le.2 fun u hu => by
        obtain ⟨c, hc⟩ := h u hu
        exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hle (hFormProp ▸ Submodule.mem_top : y ∈ Submodule.span Ω (semilinearFixedField Ω F : Set F))
    exact hy (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := cl.valMul2 Ω F x hxc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have hst := UniversalDegree.canonical_sections_auto_stable cl X hxU
  have hRiemannRoch := cl.degreeMul Ω F X 0
  rw [sub_zero, show (0 : Divisor2 Ω F).indexWeight = 0 from Finsupp.sum_zero_index, hG.genus_eq] at hRiemannRoch
  have hdim : 2 ≤ finrank Ω (riemannRochSpace2 Ω X.K) := by omega
  have := cl.finiteDim Ω F X.K
  have hSpaceNeBot : riemannRochSpace2 Ω X.K ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, hvMem, hvNeZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSpaceNeBot
  obtain ⟨q₁, hq1Mem, hq1Sep, hq1NotBot⟩ :=
    UniversalDegree.exists_universal_separating_vector hFormProp hst (W := ⊥) hvMem (by rwa [Submodule.mem_bot])
  have hq1NeZero : q₁ ≠ 0 := by rwa [Submodule.mem_bot] at hq1NotBot
  obtain ⟨v', hv', hvNotSpan⟩ : ∃ v ∈ riemannRochSpace2 Ω X.K, v ∉ Submodule.span Ω {q₁} := by
    by_contra h
    push Not at h
    have := (Submodule.finrank_mono h).trans (finrank_span_singleton hq1NeZero).le
    omega
  obtain ⟨q₂, hq2Mem, hQTwoBound5, hQTwoNotMem2⟩ := UniversalDegree.exists_universal_separating_vector hFormProp hst hv' hvNotSpan
  have hq2NeZero : q₂ ≠ 0 := fun h => hQTwoNotMem2 (h ▸ Submodule.zero_mem _)
  have hnc : ∀ c : Ω, q₂ / q₁ ≠ algebraMap Ω F c := fun c hc => by
    rw [div_eq_iff hq1NeZero] at hc
    apply hQTwoNotMem2
    rw [hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨q₂ / q₁, div_mem hq2Mem hq1Mem, fun halg => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := UniversalDegree.exists_const_of_isAlgebraic5 halg
    exact hnc c hc.symm
  · have hb := UniversalDegree.pole_degree_quotient_le cl X hq1Sep hQTwoBound5 hq1NeZero hq2NeZero
    rw [(cl.poleDegree Ω F _ hnc).2, hG.genus_eq] at hb
    omega

end ArithmeticCore.ValuedFunctionFields.Slope3
