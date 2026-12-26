/- Reading edition
Shows divisor degrees equal finite sums and branch orders of quotients subtract, then
derives degree formulas and nonnegativity of degree for compatible generators with
sections.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace generator_degree_facts

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem finsum_eq_degree {k K : Type} [Field k] [Field K] [Algebra k K] (D : Divisor2 k K) :
    ∑ᶠ P, D P = D.indexWeight := by
  rw [finsum_eq_sum_of_support_subset (s := D.support) _ (by intro P hP; simpa using hP)]
  rfl

theorem order_div12 {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {V : ReductionData5 F S} (hK : V.GaloisBasis b) (β : S.ComponentPlace)
    {a g : F} (ha : a ≠ 0) (hg : g ≠ 0) : V.normalizedReductionOrder Ω β (a / g) = V.normalizedReductionOrder Ω β a - V.normalizedReductionOrder Ω β g := by
  have h1 : V.normalizedReductionOrder Ω β (1 : F) = 0 := by
    simpa using hK.constZero β 1 one_ne_zero
  have h2 := hK.addMul β g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, h1] at h2
  rw [div_eq_mul_inv, hK.addMul β a g⁻¹ ha (inv_ne_zero hg)]
  omega

end generator_degree_facts

theorem generator_degree_facts : GeneratorDegreeReduction := by
  intro k hBase hAux L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  obtain ⟨hAuxDeg, hAuxNonzero, hAuxEval, -⟩ := hAux L Ω F t ht X b S M hM G hG
  have hK : M.toReductionData5.GaloisBasis b.1 := k.underlying_model_of_model ht hM
  have hC := k.saturated_of_lift_base
  have two : ∀ φ, φ ≠ 0 → ∀ i, {P | M.normalizedReductionOrder Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧
      ∑ᶠ P, M.normalizedReductionOrder Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = componentDegree M G i := by
    intro φ hφ i
    obtain ⟨c, hc⟩ := hK.scale i φ hφ
    have hg : M.red i (c • φ) ≠ 0 := by
      intro h0
      have := (hM.regularMem i (c • φ) hc.le).mp h0
      rw [hc] at this
      exact lt_irrefl _ this
    have e : (fun P => M.normalizedReductionOrder Ω ⟨i, P⟩ (φ / G ⟨i, P⟩)) = ⇑(principalDivisor L (M.red i (c • φ)) + componentDivisor M G i) := by
      funext P
      rw [generator_degree_facts.order_div12 hK _ hφ (hG.ne _), hK.reduceUnit ⟨i, P⟩ φ c hc, Finsupp.add_apply,
        principal_divisor_apply2 hC.finiteSupport2 hg, (hAuxNonzero ⟨i, P⟩).1]
      simp only
      ring
    refine ⟨?_, ?_⟩
    · have := (principalDivisor L (M.red i (c • φ)) + componentDivisor M G i).finite_support
      refine this.subset fun P hP => ?_
      have h' := congrFun e P
      simp only [Set.mem_setOf_eq] at hP
      simp only [Function.mem_support]
      rw [← h']
      exact hP
    · rw [e, generator_degree_facts.finsum_eq_degree, Divisor2.degree_add3, hC.gluingBound L _ _ hg, zero_add]
      rfl
  have star : ∀ β : S.ComponentPlace,
      M.eval2 β (negativeWeightDivisor M G) + (if β ∈ S.nodeSupport2 then M.eval2 (S.other4 β) (negativeWeightDivisor M G) else 0) =
      componentDivisor M G β.1 β.2 + (if β ∈ S.nodeSupport2 then componentDivisor M G (S.other4 β).1 (S.other4 β).2 else 0) := by
    intro β
    rw [← M.finsum_over_eq_fiber (negativeWeightDivisor M G) β]
    have e1 : ∑ᶠ (x) (_ : M.Over x β), negativeWeightDivisor M G x = ∑ᶠ (x) (_ : M.Over x β), -x.order3 (G β) :=
      finsum_congr fun x => finsum_congr fun hx => hAuxDeg x β hx
    rw [e1]
    simp_rw [finsum_neg_distrib]
    rw [k.finsum_over_eq_certificateBoxes ht hM β (hG.ne β), (hAuxNonzero β).1, (hAuxNonzero β).2.1]
    split_ifs <;> ring
  have one : (negativeWeightDivisor M G).indexWeight = ∑ i, componentDegree M G i := by
    set T : Finset S.ComponentPlace := S.nodeSupport2 ∪ (negativeWeightDivisor M G).support.image M.sp ∪
      Finset.univ.sigma fun i => (componentDivisor M G i).support with hT
    have h1 : (negativeWeightDivisor M G).indexWeight = ∑ β ∈ T, M.eval2 β (negativeWeightDivisor M G) :=
      M.degree_eq_sum_fiber _ T fun x hx => by
        rw [hT]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have h2 : ∑ i, componentDegree M G i = ∑ β ∈ T, componentDivisor M G β.1 β.2 :=
      S.sum_degree_eq_sum_support (componentDivisor M G) T fun i P hP => by
        rw [hT]
        exact Finset.mem_union_right _
          (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finsupp.mem_support_iff.mpr hP⟩)
    have hsub : S.nodeSupport2 ⊆ T := by
      rw [hT]; exact Finset.subset_union_left.trans Finset.subset_union_left
    rw [h1, h2, ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun β => componentDivisor M G β.1 β.2)]
    have ho : ∑ β ∈ T \ S.nodeSupport2, M.eval2 β (negativeWeightDivisor M G) = ∑ β ∈ T \ S.nodeSupport2, componentDivisor M G β.1 β.2 := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_neg (Finset.mem_sdiff.mp hβ).2, add_zero] at this
      exact this
    have hn : ∑ β ∈ S.nodeSupport2, (M.eval2 β (negativeWeightDivisor M G) + M.eval2 (S.other4 β) (negativeWeightDivisor M G)) =
        ∑ β ∈ S.nodeSupport2, (componentDivisor M G β.1 β.2 + componentDivisor M G (S.other4 β).1 (S.other4 β).2) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_pos hβ] at this
      exact this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      S.sum_partner_eq_sum (fun β => M.eval2 β (negativeWeightDivisor M G)),
      S.sum_partner_eq_sum (fun β => componentDivisor M G β.1 β.2)] at hn
    rw [ho]
    simp only at hn ⊢
    omega
  refine ⟨one, two, ?_⟩
  intro φ hφ i hPhiIdx
  have hPhiNe : φ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hPhiIdx
    exact hAuxEval i hPhiIdx.symm
  rw [← (two φ hPhiNe i).2]
  refine finsum_nonneg fun P => ?_
  set β : S.ComponentPlace := ⟨i, P⟩ with hβ
  have hO : φ / G β ∈ M.CoordPolynomial β := hφ β
  have hv1 : M.v β.1 (φ / G β) = 1 := by
    rw [map_div₀, ← (hAuxNonzero β).2.2.1]
    simp only [hβ]
    rw [hPhiIdx]
    exact div_self (hAuxEval i)
  have hRedEq : M.normalizedReductionOrder Ω β (φ / G β) = β.2.order3 (M.red β.1 (φ / G β)) := by
    have := hK.reduceUnit β (φ / G β) 1 (by rw [one_smul]; exact hv1)
    rwa [one_smul] at this
  have hR := (hBase L Ω F t ht X b S M hM).2 β
  have hreg : β.2.OrderAtLeast3 0 (M.red β.1 (φ / G β)) := ((hR.1 _).mp (hR.2.2.2 _ hO).1).2
  have hRedNe : M.red β.1 (φ / G β) ≠ 0 := by
    intro h0
    have := (hM.regularMem β.1 _ hv1.le).mp h0
    rw [hv1] at this
    exact lt_irrefl _ this
  show 0 ≤ M.normalizedReductionOrder Ω β (φ / G β)
  rw [hRedEq]
  rcases hreg with h | h
  · exact absurd h hRedNe
  · exact h

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
