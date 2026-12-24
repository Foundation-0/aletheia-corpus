/- Reading edition
Shows the inverse frame generator is compatible with the expected divisor and degrees, and
realizes any divisor avoiding special branch points by products of shifted local
parameters.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace frame_generator_and_divisor_lift

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem assemble_eq_of_eq {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (φ : Place5 k K → ℤ)
    (D : Divisor2 k K) (h : ∀ P, φ P = D P) : Divisor2.ofFunctionOrZero φ = D := by
  have hφ : φ = ⇑D := funext h
  subst hφ
  have hfin : (Function.support ⇑D).Finite :=
    D.support.finite_toSet.subset fun x hx =>
      Finsupp.mem_support_iff.mpr (Function.mem_support.mp hx)
  ext P
  rw [Divisor2.assemble_apply _ hfin]

theorem map_prod_zpow_of_mul_add (φ : F → ℤ) (hmul : ∀ a a' : F, a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a')
    (h1 : φ 1 = 0) {ι : Type} (s : Finset ι) (f : ι → F) (n : ι → ℤ) (hf : ∀ j ∈ s, f j ≠ 0) :
    φ (∏ j ∈ s, f j ^ n j) = ∑ j ∈ s, n j * φ (f j) := by
  have hinv : ∀ a : F, a ≠ 0 → φ a⁻¹ = -φ a := fun a ha => by
    have := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, h1] at this
    omega
  have hPowNat : ∀ a : F, a ≠ 0 → ∀ m : ℕ, φ (a ^ m) = m * φ a := fun a ha m => by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring
  have hPowInt : ∀ a : F, a ≠ 0 → ∀ m : ℤ, φ (a ^ m) = m * φ a := fun a ha m => by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, hPowNat a ha]
    · rw [zpow_neg, zpow_natCast, hinv _ (pow_ne_zero _ ha), hPowNat a ha]
      ring
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert j s hj ih =>
    have hj0 := hf j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hmul _ _ (zpow_ne_zero _ hj0)
        (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hs i hi)),
      hPowInt _ hj0, ih hs]

variable {S : NodalConfiguration L}

def centeredParameter (M : GaussianRayAgreement Ω F S) (β : S.ComponentPlace) (x : Place5 Ω F) : F :=
  M.par β - algebraMap Ω F (x.val (M.par β))

def divisorCorrection (M : GaussianRayAgreement Ω F S) (E : Divisor2 Ω F) (β : S.ComponentPlace) : F :=
  ∏ x ∈ E.support.filter (fun x => M.sp x = β), centeredParameter M β x ^ (-E x)

variable [IsCurveFunctionField Ω F] {t : Ω} {b : NormalizedPlace L t} {M : GaussianRayAgreement Ω F S}

theorem inv_frame_generators_spec (k : GaloisBasis) (hB : FunctionFieldBase L t) (X : Frame Ω F) (hM : IsPreModel b.1 M) :
    CompatibleLocalGenerators M (M.gen X)⁻¹ ∧ negativeWeightDivisor M (M.gen X)⁻¹ = X.K ∧
      ∀ i, componentDegree M (M.gen X)⁻¹ i = S.d i ∧ componentGeneratorSize M (M.gen X)⁻¹ i = M.v i (X.D (M.z i)) := by
  have hC := k.saturated_of_lift_base
  have hG := k.loc.coneGenerators L Ω F t hB X b S M hM
  have hO := k.loc.jetData L Ω F t hB X b S M hM
  have skeleton := k.loc.skel L S
  have hK := k.underlying_model_of_model hB hM
  have hV := hM.toIsReductionModel
  have hDNeZero : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.loc.vertex L Ω F t hB X b S M hM i).2.2
  have hNonzero : ∀ i, Nonempty (Place5 L (S.K i)) := fun i => by
    have := hC.liftExt L (S.K i)
    infer_instance
  have hv1 : ∀ β : S.ComponentPlace, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 := fun β => by
    have := (hG β).2.1
    unfold GaussianRayAgreement.differentialNorm at this
    rwa [zpow_neg_one, div_inv_eq_mul] at this
  have hg0 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := hv1 β
    rw [h, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hValEq : ∀ β : S.ComponentPlace, M.v β.1 ((M.gen X)⁻¹ β) = M.v β.1 (X.D (M.z β.1)) := fun β => by
    rw [Pi.inv_apply, map_inv₀]
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; exact hv1 β)
  have hGenProp : CompatibleLocalGenerators M (M.gen X)⁻¹ := by
    refine ⟨fun β => by rw [Pi.inv_apply]; exact inv_ne_zero (hg0 β), fun β => ?_,
      fun i P P' => (hValEq ⟨i, P⟩).trans (hValEq ⟨i, P'⟩).symm, ?_⟩
    · simp only [Pi.inv_apply]
      by_cases hn : β ∈ S.nodeSupport2
      · rw [(hO β hn).1, inv_neg, neg_div, div_self (inv_ne_zero (hg0 β))]
        have := M.algebraMap_mem_ring_of_le_one hC hV β (c := -1) (by rw [Valuation.map_neg, map_one])
        rwa [map_neg, map_one] at this
      · rw [S.not_mem_branches_iff.mp hn, div_self (inv_ne_zero (hg0 β))]
        have := M.algebraMap_mem_ring_of_le_one hC hV β (c := 1) (by rw [map_one])
        rwa [map_one] at this
    · refine X.K.support.finite_toSet.subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Pi.inv_apply] at hx
      rw [x.valuation_order_inv hC.existence3 (hg0 _), (hG (M.sp x)).1 x (M.over_sp x)] at hx
      exact Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
  refine ⟨hGenProp, ?_, fun i => ⟨?_, ?_⟩⟩
  · unfold negativeWeightDivisor
    refine assemble_eq_of_eq _ _ fun x => ?_
    simp only [Pi.inv_apply]
    rw [x.valuation_order_inv hC.existence3 (hg0 _), (hG (M.sp x)).1 x (M.over_sp x), neg_neg]
  · obtain ⟨c, hc⟩ := hK.scale i (X.D (M.z i)) (hDNeZero i)
    have hr0 : M.red i (c • X.D (M.z i)) ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero hc.le).mp hc
    have e : componentDivisor M (M.gen X)⁻¹ i =
        (S.X i).K + S.indicatorDivisor i - principalDivisor L (M.red i (c • X.D (M.z i))) := by
      unfold componentDivisor
      refine assemble_eq_of_eq _ _ fun P => ?_
      have h1 := hK.addMul (⟨i, P⟩ : S.ComponentPlace) _ _ (hg0 ⟨i, P⟩) (inv_ne_zero (hg0 ⟨i, P⟩))
      rw [mul_inv_cancel₀ (hg0 _), ← map_one (algebraMap Ω F),
        hK.constZero _ 1 one_ne_zero] at h1
      have h2 := hK.addMul (⟨i, P⟩ : S.ComponentPlace) _ _ (hg0 ⟨i, P⟩) (hDNeZero i)
      have h3 := hK.reduceUnit (⟨i, P⟩ : S.ComponentPlace) _ 1 (by rw [one_smul]; exact hv1 ⟨i, P⟩)
      have h4 := hK.reduceUnit (⟨i, P⟩ : S.ComponentPlace) _ c hc
      have hrf : M.reduceQuotientByDerivPow X (-1) (M.gen X ⟨i, P⟩) i = M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) := by
        unfold GaussianRayAgreement.reduceQuotientByDerivPow
        rw [zpow_neg_one, div_inv_eq_mul]
      have h5 := (hG ⟨i, P⟩).2.2.2
      have hn1 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 :=
        (hV.val_eq_one_iff_reduce_ne_zero (hv1 ⟨i, P⟩).le).mp (hv1 ⟨i, P⟩)
      have hsk := skeleton.2.2.1 ⟨i, P⟩
      simp only [one_smul] at h3
      change P.order3 (M.reduceQuotientByDerivPow X (-1) (M.gen X ⟨i, P⟩) i / S.gen ⟨i, P⟩) = 0 at h5
      rw [hrf, P.order_div9 hC.existence3 hn1 hsk.1] at h5
      have hSecondJoint2 : P.order3 (S.gen ⟨i, P⟩) = (S.X i).K P + S.indicatorDivisor i P := hsk.2
      change M.normalizedReductionOrder Ω ⟨i, P⟩ (M.gen X ⟨i, P⟩ * X.D (M.z i)) =
        P.order3 (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) at h3
      change M.normalizedReductionOrder Ω ⟨i, P⟩ (X.D (M.z i)) = P.order3 (M.red i (c • X.D (M.z i))) at h4
      rw [Pi.inv_apply, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        principal_divisor_apply2 hC.finiteSupport2 hr0]
      omega
    unfold componentDegree NodalConfiguration.d
    rw [e, Divisor2.degree_sub, hC.gluingBound L (S.K i) _ hr0, sub_zero]
  · have := hNonzero i
    have e : (fun P : Place5 L (S.K i) => M.v i ((M.gen X)⁻¹ ⟨i, P⟩)) =
        fun _ => M.v i (X.D (M.z i)) := funext fun P => hValEq ⟨i, P⟩
    unfold componentGeneratorSize
    rw [e]
    exact ciSup_const

theorem exists_normalized_generators_of_support (k : GaloisBasis) (hB : FunctionFieldBase L t) (X : Frame Ω F) (hM : IsPreModel b.1 M) (E : Divisor2 Ω F)
    (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.nodeSupport2) : ∃ G, CompatibleLocalGenerators M G ∧ negativeWeightDivisor M G = E ∧
      componentDivisor M G = M.push E ∧ (∀ i, componentGeneratorSize M G i = 1) ∧ ∀ β ∈ S.nodeSupport2, G β = 1 := by
  have hC := k.saturated_of_lift_base
  have hK := k.underlying_model_of_model hB hM
  have hV := hM.toIsReductionModel
  have coordData := k.loc.coord L Ω F t hB X b S M hM
  have hNonzero : ∀ i, Nonempty (Place5 L (S.K i)) := fun i => by
    have := hC.liftExt L (S.K i)
    infer_instance
  have hValOne : ∀ β x, M.Over x β → x.order3 (centeredParameter M β x) = 1 := fun β x hx => ((coordData β).1 x hx).2
  have hRepNeZero : ∀ β x, M.Over x β → centeredParameter M β x ≠ 0 := fun β x hx h => by
    have := hValOne β x hx
    rw [h, Place5.valuation_order_zero] at this
    exact zero_ne_one this
  have hfv : ∀ β x, M.Over x β → M.v β.1 (centeredParameter M β x) = 1 := fun β x hx => by
    unfold centeredParameter
    rw [Valuation.map_sub_eq_of_lt_left, (coordData β).2.2.1]
    rw [hV.ext, (coordData β).2.2.1]
    exact ((coordData β).1 x hx).1.1
  have hSelectorOne : ∀ β x, M.Over x β → M.normalizedReductionOrder Ω β (centeredParameter M β x) = 1 := fun β x hx => by
    rw [hK.reduceUnit β _ 1 (by rw [one_smul]; exact hfv β x hx), one_smul]
    have hp := (coordData β).2.2.1
    have hc : M.v β.1 (algebraMap Ω F (x.val (M.par β))) < 1 := by
      rw [hV.ext]
      exact ((coordData β).1 x hx).1.1
    unfold centeredParameter
    rw [hV.red_sub hp.le hc.le, (hV.regularMem _ _ hc.le).mpr hc, sub_zero]
    exact (hM.par β).2.1
  have hSelectorZero : ∀ β x y, M.Over x β → M.Over y β → y ≠ x → y.order3 (centeredParameter M β x) = 0 := by
    intro β x y hx hy hxy
    have hξ : y.val (M.par β) ≠ x.val (M.par β) := fun e =>
      hxy (((coordData β).2.1 _ ((coordData β).1 x hx).1).unique ⟨hy, e⟩ ⟨hx, rfl⟩)
    have hDiffNeZero : y.val (M.par β) - x.val (M.par β) ≠ 0 := sub_ne_zero.mpr hξ
    have e : centeredParameter M β x = centeredParameter M β y + algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) := by
      unfold centeredParameter
      rw [map_sub]
      ring
    have hc : algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) ≠ 0 := (map_ne_zero _).mpr hDiffNeZero
    have hc0 := hC.valZero Ω F y _ hDiffNeZero
    rw [e, y.order_add_of_ne hC (hRepNeZero β y hy) hc (by rw [hValOne β y hy, hc0]; norm_num),
      hValOne β y hy, hc0]
    rfl
  have hmem : ∀ β x, x ∈ E.support.filter (fun x => M.sp x = β) → M.Over x β :=
    fun β x hx => Or.inl (Finset.mem_filter.mp hx).2
  have hProdNeZero : ∀ β, divisorCorrection M E β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.mpr fun x hx => zpow_ne_zero _ (hRepNeZero β x (hmem β x hx))
  have hbv : ∀ β : S.ComponentPlace, M.v β.1 (divisorCorrection M E β) = 1 := fun β => by
    unfold divisorCorrection
    rw [map_prod]
    exact Finset.prod_eq_one fun x hx => by rw [map_zpow₀, hfv β x (hmem β x hx), one_zpow]
  have hLocalOne : ∀ β ∈ S.nodeSupport2, divisorCorrection M E β = 1 := fun β hβ => by
    unfold divisorCorrection
    rw [Finset.filter_false_of_mem fun x hx h => hE x (Finsupp.mem_support_iff.mp hx)
      (by rw [h]; exact hβ),
      Finset.prod_empty]
  have hEquivInvariant : ∀ β, divisorCorrection M E (S.other4 β) = divisorCorrection M E β := fun β => by
    by_cases hn : β ∈ S.nodeSupport2
    · rw [hLocalOne β hn, hLocalOne _ (S.swap_mem_branches_iff.mpr hn)]
    · rw [S.not_mem_branches_iff.mp hn]
  have hValNeg : ∀ y : Place5 Ω F, y.order3 (divisorCorrection M E (M.sp y)) = -E y := fun y => by
    unfold divisorCorrection
    rw [map_prod_zpow_of_mul_add y.order3 (fun a a' ha ha' => hC.existence3 Ω F y a a' ha ha') (y.order_one13 hC.existence3)
      _ _ _ fun x hx => hRepNeZero _ x (hmem _ x hx)]
    rw [Finset.sum_eq_single y]
    · rw [hValOne _ y (M.over_sp y), mul_one]
    · intro x hx hxy
      rw [hSelectorZero _ x y (hmem _ x hx) (M.over_sp y) (Ne.symm hxy), mul_zero]
    · intro hy
      have : E y = 0 := by
        by_contra h0
        exact hy (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, rfl⟩)
      rw [this, neg_zero, zero_mul]
  have hLocalEval : ∀ β : S.ComponentPlace, M.normalizedReductionOrder Ω β (divisorCorrection M E β) =
      -∑ x ∈ E.support.filter (fun x => M.sp x = β), E x := fun β => by
    have h1 : M.normalizedReductionOrder Ω β 1 = 0 := by simpa using hK.constZero β 1 one_ne_zero
    unfold divisorCorrection
    rw [map_prod_zpow_of_mul_add (M.normalizedReductionOrder Ω β) (hK.addMul β) h1 _ _ _ fun x hx => hRepNeZero _ x (hmem _ x hx),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [hSelectorOne β x (hmem β x hx), mul_one]
  refine ⟨divisorCorrection M E, ⟨hProdNeZero, fun β => ?_, fun i P P' => (hbv ⟨i, P⟩).trans (hbv ⟨i, P'⟩).symm, ?_⟩,
    ?_, ?_, fun i => ?_, hLocalOne⟩
  · rw [hEquivInvariant, div_self (hProdNeZero β)]
    have := M.algebraMap_mem_ring_of_le_one hC hV β (c := 1) (by rw [map_one])
    rwa [map_one] at this
  · refine E.support.finite_toSet.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [hValNeg, neg_ne_zero] at hx
    exact Finsupp.mem_support_iff.mpr hx
  · unfold negativeWeightDivisor
    exact assemble_eq_of_eq _ _ fun x => by rw [hValNeg, neg_neg]
  · funext i
    unfold componentDivisor GaussianRayAgreement.push
    congr 1
    funext P
    rw [hLocalEval, neg_neg]
    unfold Finsupp.sum
    rw [Finset.sum_filter]
  · have := hNonzero i
    unfold componentGeneratorSize
    exact (iSup_congr fun P => (hbv ⟨i, P⟩ : M.v i (divisorCorrection M E ⟨i, P⟩) = 1)).trans ciSup_const

end frame_generator_and_divisor_lift

theorem frame_generator_and_divisor_lift : FrameGeneratorReduction := by
  intro k _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM
  exact ⟨frame_generator_and_divisor_lift.inv_frame_generators_spec k hB X hM, fun E hE => frame_generator_and_divisor_lift.exists_normalized_generators_of_support k hB X hM E hE⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
