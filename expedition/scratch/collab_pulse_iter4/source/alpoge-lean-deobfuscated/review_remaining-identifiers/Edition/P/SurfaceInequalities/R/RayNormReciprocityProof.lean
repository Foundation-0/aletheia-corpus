/- Reading edition
Splits branch symbol sums into local contributions over a branch and its partner, then
sums these over branches to prove the reciprocity step for disjointly supported divisors.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace ModelIntersectionSymmetry

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : NodalConfiguration L} [IsCurveFunctionField Ω F] {t : Ω}

theorem ord_eq_zero_and_val_eq_one_of_unit (k : GaloisBasis) (l : ProjectiveLineToolkit) (ht : FunctionFieldBase L t) (X : Frame Ω F) {b : NormalizedPlace L t} {M : GaussianRayAgreement Ω F S}
    (hM : IsPreModel b.1 M) {β : S.ComponentPlace} {x : Place5 Ω F} (hx : M.Over x β) {u : F} (h0 : u ≠ 0) (hu : u ∈ M.CoordPolynomial β)
    (hu' : u⁻¹ ∈ M.CoordPolynomial β) : x.order3 u = 0 ∧ b.1 (x.val u) = 1 := by
  obtain ⟨r1, -, -, r2⟩ := (l.rings L Ω F t ht X b S M hM).1 x
  obtain ⟨h1, h2⟩ := (r1 _).1 (r2 β hx u hu).1
  obtain ⟨h3, h4⟩ := (r1 _).1 (r2 β hx _ hu').1
  rw [x.upperTail_iff_of_ne_zero (inv_ne_zero h0), x.valuation_order_inv k.saturated_of_lift_base.existence3 h0] at h3
  have h5 : x.order3 u = 0 := by
    rw [x.upperTail_iff_of_ne_zero h0] at h1
    omega
  rw [x.val_inv23 k.saturated_of_lift_base h0 h5, map_inv₀] at h4
  have hValNe : b.1 (x.val u) ≠ 0 := (map_ne_zero _).2 ((x.val_ne_zero_iff2 k.saturated_of_lift_base h0 h1).2 h5)
  exact ⟨h5, le_antisymm h2 ((inv_le_one₀ (pos_iff_ne_zero.2 hValNe)).1 h4)⟩

def branchIntersectionContribution (M : GaussianRayAgreement Ω F S) (b : Valuation Ω ℝ≥0) (G G' : S.ComponentPlace → F) (σ σ' : F) (β : S.ComponentPlace) : ℝ :=
  ∑ x ∈ (principalDivisor Ω σ + negativeWeightDivisor M G).support with M.sp x = β,
    (principalDivisor Ω σ + negativeWeightDivisor M G) x * size2 (b (x.val (σ' / G' (M.sp x)))) -
      size2 (M.v β.1 σ' / componentGeneratorSize M G' β.1) * M.normalizedReductionOrder Ω β (σ / G β)

variable (k : GaloisBasis) (l : ProjectiveLineToolkit) (ht : FunctionFieldBase L t) (X : Frame Ω F) {b : NormalizedPlace L t} {M : GaussianRayAgreement Ω F S}
  (hM : IsPreModel b.1 M) {G G' : S.ComponentPlace → F} {σ σ' : F} (hG : CompatibleLocalGenerators M G) (hG' : CompatibleLocalGenerators M G') (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
include k l ht X hM hG hσ

theorem ord_div_eq_section_divisor {β : S.ComponentPlace} {x : Place5 Ω F} (hx : M.Over x β) : x.order3 (σ / G β) = (principalDivisor Ω σ + negativeWeightDivisor M G) x := by
  rw [x.order_div9 k.saturated_of_lift_base.existence3 hσ (hG.ne β), Finsupp.add_apply, principal_divisor_apply2 k.saturated_of_lift_base.finiteSupport2 hσ,
    (l.one L Ω F t ht X b S M hM G hG).1 x β hx, sub_eq_add_neg]

theorem total_layout_size_le (T : ∀ i, Finset (Place5 L (S.K i)))
    (h1 : ∀ x ∈ (principalDivisor Ω σ + negativeWeightDivisor M G).support, M.sp x ∈ Finset.univ.sigma T)
    (h2 : ∀ i P, M.normalizedReductionOrder Ω ⟨i, P⟩ (σ / G ⟨i, P⟩) ≠ 0 → P ∈ T i) :
    ∑ β ∈ Finset.univ.sigma T, branchIntersectionContribution M b.1 G G' σ σ' β =
      (principalDivisor Ω σ + negativeWeightDivisor M G).sum (fun x j => j * size2 (b.1 (x.val (σ' / G' (M.sp x))))) -
        ∑ i, size2 (M.v i σ' / componentGeneratorSize M G' i) * componentDegree M G i := by
  unfold branchIntersectionContribution
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to h1, Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).2), finsum_eq_sum_of_support_subset (s := T i) _
    fun P hP => h2 i P hP]
  simp [Finset.mul_sum]

include hG' hσ'

theorem symbol_sum_eq_branch_split (hd : ∀ x, (principalDivisor Ω σ + negativeWeightDivisor M G) x = 0 ∨ (principalDivisor Ω σ' + negativeWeightDivisor M G') x = 0) (β : S.ComponentPlace) :
    localIntersectionCorrection M b.1 β (σ / G β) (σ' / G' β) =
      branchIntersectionContribution M b.1 G G' σ σ' β + if β ∈ S.nodeSupport2 then branchIntersectionContribution M b.1 G G' σ σ' (S.other4 β) else 0 := by
  have hV := k.underlying_model_of_model ht hM
  obtain ⟨-, g2, -⟩ := l.one L Ω F t ht X b S M hM G hG
  obtain ⟨-, hOneAux, -⟩ := l.one L Ω F t ht X b S M hM G' hG'
  have h1 : ∑ᶠ (x) (_ : M.Over x β), (x.order3 (σ / G β) : ℝ) * size2 (b.1 (x.val (σ' / G' β))) =
      ∑ x ∈ (principalDivisor Ω σ + negativeWeightDivisor M G).support with M.Over x β,
        (principalDivisor Ω σ + negativeWeightDivisor M G) x * size2 (b.1 (x.val (σ' / G' (M.sp x)))) := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (p := fun x => M.Over x β)
      (t := (principalDivisor Ω σ + negativeWeightDivisor M G).support.filter fun x => M.Over x β)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hx⟩ := Finset.mem_filter.1 hx
      have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx1)
      rw [ord_div_eq_section_divisor k l ht X hM hG hσ hx]
      rcases hx with h | h
      · rw [h]
      · have hx : M.Over x β := Or.inr h
        have hA := lead_is_multiplicative k.saturated_of_lift_base b.1 x
        obtain ⟨u1, hU1⟩ := ord_eq_zero_and_val_eq_one_of_unit k l ht X hM hx (div_ne_zero (hG'.ne _) (hG'.ne _)) (hG'.other4 β) (by
          have := hG'.other4 (S.other4 β)
          rwa [S.mapEq, M.local_ring_swap_eq, ← inv_div] at this)
        have hRatio := hA.isBetweenAt_of_affine (hG'.ne (S.other4 β)) (hG'.ne β)
        rw [lead_of_order_zero _ u1, hU1, neg_log_one] at hRatio
        rw [← lead_of_order_zero _ ((ord_div_eq_section_divisor k l ht X hM hG' hσ' hx).trans h0),
          ← lead_of_order_zero _ ((ord_div_eq_section_divisor k l ht X hM hG' hσ' (M.over_sp x)).trans h0), hA.isBetweenAt_of_affine hσ' (hG'.ne _),
          hA.isBetweenAt_of_affine hσ' (hG'.ne _), h]
        congr 1
        linarith
    · intro x hx
      refine ⟨fun h => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hx ?_, h⟩,
        fun h => (Finset.mem_filter.1 h).2⟩
      simp [ord_div_eq_section_divisor k l ht X hM hG hσ h, h0]
  unfold localIntersectionCorrection branchIntersectionContribution
  rw [h1, map_div₀, map_div₀, ← (hOneAux β).2.2.1, ← (hOneAux β).2.2.2]
  by_cases hβ : β ∈ S.nodeSupport2
  · have hValAdd : IsMultiplicativeLog fun a => (M.normalizedReductionOrder Ω (S.other4 β) a : ℝ) := fun a a' ha ha' => by simp [hV.addMul _ a a' ha ha']
    have h2 : (M.normalizedReductionOrder Ω (S.other4 β) (σ / G β) : ℝ) = M.normalizedReductionOrder Ω (S.other4 β) (σ / G (S.other4 β)) := by
      have e1 := hValAdd.isBetweenAt_of_affine hσ (hG.ne β)
      have e2 := hValAdd.isBetweenAt_of_affine hσ (hG.ne (S.other4 β))
      have hNegEq4 := neg_injective ((g2 β).2.1.symm.trans (g2 (S.other4 β)).1)
      rw [e1, e2, hNegEq4]
    rw [if_pos hβ, if_pos hβ, h2]
    rw [show ((principalDivisor Ω σ + negativeWeightDivisor M G).support.filter fun x => M.Over x β) =
      ((principalDivisor Ω σ + negativeWeightDivisor M G).support.filter fun x => M.sp x = β) ∪
        (principalDivisor Ω σ + negativeWeightDivisor M G).support.filter fun x => M.sp x = S.other4 β by
          ext x; simp only [Finset.mem_filter, Finset.mem_union]; exact and_or_left,
      Finset.sum_union (Finset.disjoint_filter.2 fun x _ h h' => S.mem_int_image_iff.1 hβ                 (h'.symm.trans h))]
    ring
  · rw [if_neg hβ, if_neg hβ]
    simp only [GaussianRayAgreement.Over, S.not_mem_branches_iff.1 hβ, or_self]
    ring

end ModelIntersectionSymmetry

theorem ray_reciprocity_step_holds : RayReciprocityStep := by
  intro k l hS L Ω F _ _ _ _ _ _ t ht X b S M hM G G' σ σ' hG hG' hσ hσ' hd
  let T₀ : Finset S.ComponentPlace := S.nodeSupport2 ∪ ((principalDivisor Ω σ + negativeWeightDivisor M G).support ∪ (principalDivisor Ω σ' + negativeWeightDivisor M G').support).image M.sp
  let T : ∀ i, Finset (Place5 L (S.K i)) := fun i => T₀.preimage (fun P => (⟨i, P⟩ : S.ComponentPlace))
    (sigma_mk_injective (β := fun i => Place5 L (S.K i))).injOn ∪
    (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).1.toFinset ∪
      ((l.deg L Ω F t ht X b S M hM G' hG').2.1 σ' hσ' i).1.toFinset)
  have hT : T₀ ⊆ Finset.univ.sigma T := fun β hβ =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_preimage.2 hβ)⟩
  have e1 := ModelIntersectionSymmetry.total_layout_size_le (G' := G') (σ' := σ') k l ht X hM hG hσ T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h))
  have e2 := ModelIntersectionSymmetry.total_layout_size_le (G' := G) (σ' := σ) k l ht X hM hG' hσ' T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have hNegEq4 : ∀ β, _ := fun β => ((ModelIntersectionSymmetry.symbol_sum_eq_branch_split k l ht X hM hG hG' hσ hσ' hd β).symm.trans
    (hS L Ω F t ht X b S M hM β _ _ (div_ne_zero hσ (hG.ne β)) (div_ne_zero hσ' (hG'.ne β)) fun x hx => by
      rw [ModelIntersectionSymmetry.ord_div_eq_section_divisor k l ht X hM hG hσ hx, ModelIntersectionSymmetry.ord_div_eq_section_divisor k l ht X hM hG' hσ' hx]
      exact hd x)).trans (ModelIntersectionSymmetry.symbol_sum_eq_branch_split k l ht X hM hG' hG hσ' hσ (fun x => (hd x).symm) β)
  have hSumZero : ∑ β ∈ Finset.univ.sigma T, (ModelIntersectionSymmetry.branchIntersectionContribution M b.1 G G' σ σ' β - ModelIntersectionSymmetry.branchIntersectionContribution M b.1 G' G σ' σ β) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_union_left.trans hT) fun β _ hβ => by
      have := hNegEq4 β
      rw [if_neg hβ, if_neg hβ] at this
      linarith]
    have h1 := S.sum_partner_eq_sum fun β => ModelIntersectionSymmetry.branchIntersectionContribution M b.1 G G' σ σ' β - ModelIntersectionSymmetry.branchIntersectionContribution M b.1 G' G σ' σ β
    have h2 : ∑ β ∈ S.nodeSupport2, ((ModelIntersectionSymmetry.branchIntersectionContribution M b.1 G G' σ σ' β - ModelIntersectionSymmetry.branchIntersectionContribution M b.1 G' G σ' σ β) +
        (ModelIntersectionSymmetry.branchIntersectionContribution M b.1 G G' σ σ' (S.other4 β) - ModelIntersectionSymmetry.branchIntersectionContribution M b.1 G' G σ' σ (S.other4 β))) = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        have := hNegEq4 β
        rw [if_pos hβ, if_pos hβ] at this
        linarith
    rw [Finset.sum_add_distrib, h1] at h2
    linarith
  rw [Finset.sum_sub_distrib, e1, e2] at hSumZero
  unfold modelIntersectionValue
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
