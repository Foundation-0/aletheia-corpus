/- Reading edition
Restricts curve systems and models to nonempty index subsets, computes pole degrees,
characterises Gauss units under translation, and shows nonconstant functions or their
inverses lie in branch local rings.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace unit_or_inv_mem_holds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def sub2 (S : NodalConfiguration L) (I : Set S.ι) (hI : I.Nonempty) : NodalConfiguration L where
  ι := I
  fint := Fintype.ofFinite _
  K i := S.K i.1
  field i := S.field i.1
  alg i := S.alg i.1
  saturated_of_lift_base i := S.saturated_of_lift_base i.1
  X i := S.X i.1
  other4 := id
  pos := hI.to_subtype
  mapEq _ := rfl
  fin := by simp
  other _ h := absurd rfl h

def restrictModel {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (I : Set S.ι) (hI : I.Nonempty) : ReductionData5 F (sub2 S I hI) :=
  ⟨fun i => M.v i.1, fun i => M.red i.1, fun i => M.z i.1⟩

theorem restrict_model_ext {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}
    (h : IsReductionModel b M.toReductionData5) (I : Set S.ι) (hI : I.Nonempty) : IsReductionModel b (restrictModel M I hI) where
  ext i c := h.ext i.1 c
  inj _ _ e := Subtype.ext (h.inj e)
  mulLe i := h.mulLe i.1
  addLe i := h.addLe i.1
  chartRegular i := h.chartRegular i.1
  regularMem i := h.regularMem i.1
  evaluate3 i := h.evaluate3 i.1
  frame i := h.frame i.1

def includeBranch {S : NodalConfiguration L} (I : Set S.ι) (hI : I.Nonempty) (σ : (sub2 S I hI).ComponentPlace) : S.ComponentPlace := ⟨σ.1.1, σ.2⟩

theorem includeBranch_injective {S : NodalConfiguration L} (I : Set S.ι) (hI : I.Nonempty) :
    Function.Injective (includeBranch I hI) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨i', hi'⟩, P'⟩ h
  simp only [includeBranch] at h
  obtain ⟨rfl, h⟩ := h
  try cases h
  rfl

theorem poleDegree_eq_sum {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : FunctionFieldInputs)
    {g : K} (hg : g ≠ 0) :
    (principalDivisor k g).poleDegree = ∑ x ∈ (hC.finiteSupport2 k K g hg).toFinset, max 0 (-x.order3 g) := by
  unfold Divisor2.poleDegree Finsupp.sum
  have hs : (principalDivisor k g).support = (hC.finiteSupport2 k K g hg).toFinset := by
    ext x
    simp [Finsupp.mem_support_iff, principal_divisor_apply2 hC.finiteSupport2 hg]
  rw [hs]
  exact Finset.sum_congr rfl fun x _ => by rw [principal_divisor_apply2 hC.finiteSupport2 hg]

theorem sum_ite_injective_le {α γ : Type} [DecidableEq γ] (T : Finset α) (e : α → γ)
    (he : Function.Injective e) (y : γ)
    (p : Prop) [Decidable p] (v : ℤ) (hWitness : 0 ≤ v) :
    ∑ σ ∈ T, (if y = e σ ∧ p then v else 0) ≤ if p then v else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hp : p
  · rw [if_pos hp]
    have h1 : (T.filter fun σ => y = e σ ∧ p).card ≤ 1 := Finset.card_le_one.2 fun a ha a' ha' =>
      he ((Finset.mem_filter.1 ha).2.1.symm.trans (Finset.mem_filter.1 ha').2.1)
    have h2 : ((T.filter fun σ => y = e σ ∧ p).card : ℤ) ≤ 1 := by exact_mod_cast h1
    calc ((T.filter fun σ => y = e σ ∧ p).card : ℤ) * v ≤ 1 * v :=
          mul_le_mul_of_nonneg_right h2 hWitness
      _ = v := one_mul v
  · simp [hp]

theorem isGaussUnit_inv_translate_iff {b : Valuation Ω ℝ≥0} (hb : IsResidueSetting L b) (hG : GluingAndGenusBound.GaussPointCriterion)
    (w : Valuation F ℝ≥0) (u : F) (l : L) : IsGaussValuation2 b w ((u - mapConstant Ω l)⁻¹) ↔ IsGaussValuation2 b w u := by
  have hl : b (-(algebraMap L Ω l)) ≤ 1 := by rw [Valuation.map_neg]; exact hb.algebra_map_le_one l
  have hl' : b (algebraMap L Ω l) ≤ 1 := hb.algebra_map_le_one l
  constructor
  · intro h
    have h1 := ((hG L Ω F b hb w _).2 h).2.1
    rw [inv_inv] at h1
    have h2 := ((hG L Ω F b hb w _).2 h1).2.2.2 1 (algebraMap L Ω l) (by simp) hl'
    simpa [mapConstant] using h2
  · intro h
    have h2 := ((hG L Ω F b hb w _).2 h).2.2.2 1 (-(algebraMap L Ω l)) (by simp) hl
    have h3 := ((hG L Ω F b hb w _).2 h2).2.1
    convert h3 using 2
    simp [mapConstant, sub_eq_add_neg]

end unit_or_inv_mem_holds

namespace unit_or_inv_mem_holds

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem mem_or_inv_mem3 (k : GaloisBasis) (hR : LocalRingProperties2) [IsCurveFunctionField Ω F] {t : Ω} (ht : FunctionFieldBase L t) (X : Frame Ω F)
    (b : NormalizedPlace L t) {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M) {u : F}
    (hu : ∀ w, IsGaussValuation2 b.1 w u → ∃ i, M.v i = w) (hc : ∀ c : Ω, u ≠ algebraMap Ω F c)
    (β : S.ComponentPlace) : u ∈ M.CoordPolynomial β ∨ u⁻¹ ∈ M.CoordPolynomial β := by
  have hC : FunctionFieldInputs := k.saturated_of_lift_base
  have hb : IsResidueSetting L b.1 := k.valuation_property_of_scaled_point ht b
  have hV : IsReductionModel b.1 M.toReductionData5 := hM.toIsReductionModel
  have hMod : IsAdaptedModel X b.1 M := k.frame_property_of_model ht X hM
  have hK := k.underlying_model_of_model ht hM
  let I : Set S.ι := {i | IsGaussValuation2 b.1 (M.v i) u}
  have hI : I.Nonempty := by
    obtain ⟨n, v, -, hWitness⟩ := k.gaussPointsFinite L Ω F b.1 hb u (GluingAndGenusBound.transcendental_of_ne_const2 hc)
      (hC.poleDegree Ω F u hc).1
    have h0 := (hWitness (v 0)).2 ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := hu (v 0) h0
    exact ⟨i, show IsGaussValuation2 b.1 (M.v i) u by rw [hi]; exact h0⟩
  let shiftOverlap : S.ι → L := fun i => if h : ∃ l' : L, M.v i (u - mapConstant Ω l') < 1 then h.choose else 0
  let excludedValues : Finset L := (insert β (insert (S.other4 β) S.nodeSupport2)).image (fun γ => M.ev γ u) ∪
    Finset.univ.image shiftOverlap
  have := hb.infinite_base
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset excludedValues
  have hul : u - mapConstant Ω l ≠ 0 := fun h => hc (algebraMap L Ω l) (sub_eq_zero.1 h)
  have hLiftValLe : ∀ i, M.v i (mapConstant Ω l) ≤ 1 := fun i => by rw [hV.ext]; exact hb.algebra_map_le_one l
  have hDiffValOne : ∀ i ∈ I, M.v i (u - mapConstant Ω l) = 1 := by
    intro i hi
    rw [(hi (algebraMap L Ω l)).2]
    exact max_eq_left (hb.algebra_map_le_one l)
  have hvf : ∀ i, M.v i (u - mapConstant Ω l)⁻¹ ≤ 1 := by
    intro i
    rw [map_inv₀]
    apply inv_le_one_of_one_le₀
    by_cases hi : i ∈ I
    · rw [hDiffValOne i hi]
    · have hn := (k.baseCase2 L Ω F b.1 hb (M.v i) u).1 (hV.ext i)
      have hi' : ¬(M.v i u ≤ 1 ∧ ∀ l' : L, ¬M.v i (u - mapConstant Ω l') < 1) := by
        rw [← hn]; exact hi
      by_cases h1 : M.v i u ≤ 1
      · have h2 : ∃ l' : L, M.v i (u - mapConstant Ω l') < 1 := by
          by_contra h3
          push Not at h3
          exact hi' ⟨h1, fun l' => not_lt.2 (h3 l')⟩
        have hli : l ≠ shiftOverlap i := fun e =>
          hl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩))
        have hell : M.v i (u - mapConstant Ω (shiftOverlap i)) < 1 := by
          simp only [shiftOverlap, dif_pos h2]
          exact h2.choose_spec
        have e1 : u - mapConstant Ω l = (u - mapConstant Ω (shiftOverlap i)) + mapConstant Ω (shiftOverlap i - l) := by
          simp only [mapConstant, map_sub]
          ring
        have e2 : M.v i (mapConstant Ω (shiftOverlap i - l)) = 1 := by
          rw [hV.ext]
          exact hb.const _ (sub_ne_zero.2 hli.symm)
        rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [e2]; exact hell), e2]
      · push Not at h1
        have e2 : M.v i (mapConstant Ω l) < M.v i u := lt_of_le_of_lt (hLiftValLe i) h1
        rw [Valuation.map_sub_eq_of_lt_left _ e2]
        exact h1.le
  set f : F := (u - mapConstant Ω l)⁻¹ with hfDef5
  have hfNeZero : f ≠ 0 := inv_ne_zero hul
  have hValOne8 : ∀ i ∈ I, M.v i f = 1 := fun i hi => by rw [hfDef5, map_inv₀, hDiffValOne i hi, inv_one]
  have hPoleEval : ∀ i ∈ I, ∀ P : Place5 L (S.K i), P.order3 (M.red i f) < 0 → M.ev ⟨i, P⟩ u = l := by
    intro i hi P hP
    have hu1 : M.v i u ≤ 1 := le_of_eq (IsGaussValuation2.apply_eq_one (show IsGaussValuation2 b.1 (M.v i) u from hi))
    have hrs : M.red i (u - mapConstant Ω l) = M.red i u - algebraMap L (S.K i) l := by
      rw [hV.red_sub hu1 (hLiftValLe i), hV.chartRegular]
    have hRedNeZero2 : M.red i (u - mapConstant Ω l) ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero (le_of_eq (hDiffValOne i hi))).1 (hDiffValOne i hi)
    rw [hfDef5, hV.red_inv (hDiffValOne i hi), P.valuation_order_inv hC.existence3 hRedNeZero2, hrs] at hP
    rw [hrs] at hRedNeZero2
    have hTail26 : P.OrderAtLeast3 1 (M.red i u - algebraMap L (S.K i) l) := Or.inr (by omega)
    exact P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul hTail26
  have hPoleCond2 : ∀ i ∈ I, ∀ P : Place5 L (S.K i), P.order3 (M.red i f) < 0 →
      (⟨i, P⟩ : S.ComponentPlace) ∉ S.nodeSupport2 ∧ (⟨i, P⟩ : S.ComponentPlace) ≠ β ∧ (⟨i, P⟩ : S.ComponentPlace) ≠ S.other4 β := by
    intro i hi P hP
    have e := hPoleEval i hi P hP
    have hEvNeL : ∀ γ ∈ insert β (insert (S.other4 β) S.nodeSupport2), M.ev γ u ≠ l := fun γ hγ e' =>
      hl (Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, hγ, e'⟩))
    refine ⟨fun h => hEvNeL _ (by simp [h]) e, fun h => hEvNeL _ (by simp [h]) e,
      fun h => hEvNeL _ (by simp [h]) e⟩
  let Z := (hC.finiteSupport2 Ω F f hfNeZero).toFinset
  have hPoleCond : ∀ i ∈ I, ∀ P : Place5 L (S.K i), P.order3 (M.red i f) < 0 →
      P.order3 (M.red i f) = ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ then x.order3 f else 0 := by
    intro i hi P hP
    obtain ⟨hn, -, -⟩ := hPoleCond2 i hi P hP
    have h1 := k.finsum_over_eq_certificateBoxes ht hM ⟨i, P⟩ hfNeZero
    rw [if_neg hn, add_zero] at h1
    have h2 := hK.reduceUnit ⟨i, P⟩ f 1 (by rw [one_smul]; exact hValOne8 i hi)
    rw [one_smul] at h2
    have hFixed : S.other4 ⟨i, P⟩ = ⟨i, P⟩ := S.not_mem_branches_iff.1 hn
    have h3 : M.branchOrder ⟨i, P⟩ f = ∑ x ∈ Z, if M.Over x ⟨i, P⟩ then x.order3 f else 0 :=
      M.localOrder_eq_support_sum hC _ hfNeZero
    have h4 : P.order3 (M.red i f) = M.branchOrder ⟨i, P⟩ f := by
      unfold GaussianRayAgreement.branchOrder
      rw [h1, h2]
    rw [h4, h3]
    exact Finset.sum_congr rfl fun x _ => by simp only [GaussianRayAgreement.Over, hFixed, or_self]
  have hbound : ∀ i ∈ I, ∀ P : Place5 L (S.K i), max 0 (-P.order3 (M.red i f)) ≤
      ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ ∧ ¬M.Over x β then max 0 (-x.order3 f) else 0 := by
    intro i hi P
    by_cases hP : P.order3 (M.red i f) < 0
    · rw [max_eq_right (by omega), hPoleCond i hi P hP, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨-, h1, h2⟩ := hPoleCond2 i hi P hP
      by_cases hx : M.sp x = ⟨i, P⟩
      · have hnb : ¬M.Over x β := by
          rintro (e | e)
          · exact h1 (hx.symm.trans e)
          · exact h2 (hx.symm.trans e)
        rw [if_pos hx, if_pos ⟨hx, hnb⟩]
        exact le_max_right _ _
      · rw [if_neg hx, if_neg (fun h => hx h.1), neg_zero]
    · rw [max_eq_left (by omega)]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
  have hSingletonPresentation : EnumeratesGaussValuations b.1 (restrictModel M I hI).v f := by
    intro w
    rw [isGaussUnit_inv_translate_iff hb k.baseCase2 w u l]
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := hu w hw
      exact ⟨⟨i, show IsGaussValuation2 b.1 (M.v i) u by rw [hi]; exact hw⟩, hi⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  have hSubApprox := k.headStep L Ω F b.1 (sub2 S I hI) (restrictModel M I hI) hb (restrict_model_ext hV I hI) f hSingletonPresentation
  have hSubRedNeZero : ∀ i : (sub2 S I hI).ι, (restrictModel M I hI).red i f ≠ 0 := fun i =>
    (hV.val_eq_one_iff_reduce_ne_zero (le_of_eq (hValOne8 i.1 i.2))).1 (hValOne8 i.1 i.2)
  let T := (Finset.univ : Finset (sub2 S I hI).ι).sigma fun i =>
    (hC.finiteSupport2 L ((sub2 S I hI).K i) ((restrictModel M I hI).red i f) (hSubRedNeZero i)).toFinset
  have hsum : ∑ x ∈ Z, max 0 (-x.order3 f) ≤
      ∑ x ∈ Z, if ¬M.Over x β then max 0 (-x.order3 f) else 0 := by
    rw [← poleDegree_eq_sum hC hfNeZero, hSubApprox]
    calc ∑ i : (sub2 S I hI).ι, (principalDivisor L ((restrictModel M I hI).red i f)).poleDegree
        ≤ ∑ σ ∈ T, ∑ x ∈ Z,
            if M.sp x = includeBranch I hI σ ∧ ¬M.Over x β then max 0 (-x.order3 f) else 0 := by
          rw [Finset.sum_sigma]
          apply Finset.sum_le_sum
          intro i _
          rw [poleDegree_eq_sum hC (hSubRedNeZero i)]
          exact Finset.sum_le_sum fun P _ => hbound i.1 i.2 P
      _ = ∑ x ∈ Z, ∑ σ ∈ T,
            if M.sp x = includeBranch I hI σ ∧ ¬M.Over x β then max 0 (-x.order3 f) else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
          sum_ite_injective_le T (includeBranch I hI) (includeBranch_injective I hI) (M.sp x) (¬M.Over x β)
            (max 0 (-x.order3 f)) (le_max_left _ _)
  have hnp : ∀ x, M.Over x β → x.OrderAtLeast3 0 f := by
    intro x hx
    have hsplit : ∑ y ∈ Z, max 0 (-y.order3 f) = ∑ y ∈ Z, ((if M.Over y β then max 0 (-y.order3 f) else 0)
        + if ¬M.Over y β then max 0 (-y.order3 f) else 0) :=
      Finset.sum_congr rfl fun y _ => by by_cases h : M.Over y β <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib] at hsum
    have hnn : ∀ y ∈ Z, 0 ≤ if M.Over y β then max 0 (-y.order3 f) else 0 := fun y _ => by
      split_ifs <;> simp
    have key := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
    by_cases hxMemZ : x ∈ Z
    · have hz := key x hxMemZ
      rw [if_pos hx] at hz
      exact Or.inr (by omega)
    · have : x.order3 f = 0 := by simpa [Z] using hxMemZ
      exact Or.inr (by omega)
  have hfMem : f ∈ M.CoordPolynomial β := ⟨hnp, hvf _, hvf _⟩
  obtain ⟨-, -, -, hunit⟩ := (hR L Ω F t ht X b S M hM).2 β
  obtain ⟨-, -, -, hfUnit⟩ := hunit f hfMem
  have hLiftMem : mapConstant Ω l ∈ M.CoordPolynomial β := M.algebraMap_mem_ring_of_le_one hC hV β (hb.algebra_map_le_one l)
  by_cases h0 : M.ev β f = 0
  · right
    have hOneAddMulMem : 1 + mapConstant Ω l * f ∈ M.CoordPolynomial β :=
      (M.ring hC β).add_mem (M.ring hC β).one_mem ((M.ring hC β).mul_mem hLiftMem hfMem)
    obtain ⟨-, -, -, hLiftUnit⟩ := hunit _ hOneAddMulMem
    have hEvOne : M.ev β (1 + mapConstant Ω l * f) = 1 := by
      have hr : M.red β.1 (1 + mapConstant Ω l * f) =
          1 + algebraMap L (S.K β.1) l * M.red β.1 f := by
        rw [hV.mulLe _ _ _ (by simp)
          (by rw [Valuation.map_mul]; exact mul_le_one' (hLiftValLe _) (hvf _)),
          hV.addLe _ _ _ (hLiftValLe _) (hvf _), hV.chartRegular, hV.red_one]
      have hTail26 := (hMod.value β f hfMem).1
      have h1r : β.2.OrderAtLeast3 1 (M.red β.1 f) := (β.2.val_eq_zero_iff hC hTail26).1 h0
      have h2 : β.2.OrderAtLeast3 1 (M.red β.1 (1 + mapConstant Ω l * f) - algebraMap L (S.K β.1) 1) := by
        rw [hr, map_one, add_sub_cancel_left]
        simpa using β.2.bounded_mul67 hC.existence3 (β.2.ordGe_zero_algebraMap hC.valZero l) h1r
      exact β.2.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul h2
    have hinv := (hLiftUnit.1 (by rw [hEvOne]; exact one_ne_zero)).2
    have hu0 : u ≠ 0 := fun h => hc 0 (by rw [h, map_zero])
    have e : u⁻¹ = f * (1 + mapConstant Ω l * f)⁻¹ := by
      have h1 : (u - mapConstant Ω l) * f = 1 := mul_inv_cancel₀ hul
      have e1 : 1 + mapConstant Ω l * f = u * f := by linear_combination -h1
      rw [e1, mul_inv, mul_left_comm, mul_inv_cancel₀ hfNeZero, mul_one]
    rw [e]
    exact (M.ring hC β).mul_mem hfMem hinv
  · left
    have hinv := (hfUnit.1 h0).2
    rw [hfDef5, inv_inv] at hinv
    have e : u = (u - mapConstant Ω l) + mapConstant Ω l := by ring
    rw [e]
    exact (M.ring hC β).add_mem hinv hLiftMem

end unit_or_inv_mem_holds

theorem unit_or_inv_mem_holds : GaussComparableReduction := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM u hu β
  have hC : FunctionFieldInputs := k.saturated_of_lift_base
  have hV : IsReductionModel b.1 M.toReductionData5 := hM.toIsReductionModel
  by_cases hc : ∃ c : Ω, u = algebraMap Ω F c
  · obtain ⟨c, rfl⟩ := hc
    by_cases h1 : b.1 c ≤ 1
    · exact Or.inl (M.algebraMap_mem_ring_of_le_one hC hV β h1)
    · right
      rw [← map_inv₀]
      apply M.algebraMap_mem_ring_of_le_one hC hV β
      rw [map_inv₀]
      push Not at h1
      exact inv_le_one_of_one_le₀ h1.le
  push Not at hc
  exact unit_or_inv_mem_holds.mem_or_inv_mem3 k hR ht X b hM hu hc β

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
