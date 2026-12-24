/- Reading edition
Derives a basic local property directly from a bounded-slope input by combining its
saturation fact with the local filling construction.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem base_fill_property : RationalLogTangentStep := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have hForm := T.point_bound_inputs.form.realize L Ω F t hB X b S M hM
  have cn := fun n : ℕ => T.point_bound_inputs.form.gaussSupNorm L Ω F t hB X b S M hM n (Int.natCast_nonneg n)
  have hGenNeZero : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := (T.loc.coneGenerators L Ω F t hB X b S M hM β).2.1
    simp [h, GaussianRayAgreement.differentialNorm] at this
  have hMulGenPowIff : ∀ (n : ℕ) q β x, M.Over x β → (x.OrderAtLeast3 0 (q * M.gen X β ^ n) ↔ x.OrderAtLeast3 (-(((n : ℤ) • X.K + 0) x)) q) :=
    fun n q β x hx => by
    by_cases hq : q = 0
    · simp [hq, Place5.OrderAtLeast3]
    · have := (hForm β n q).2.2.1 hq x hx
      rw [zpow_natCast] at this
      rw [x.upperTail_iff_of_ne_zero hq, x.upperTail_iff_of_ne_zero (mul_ne_zero hq (pow_ne_zero _ (hGenNeZero β))), this]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
      omega
  have key : ∀ (n : ℕ) q, q ∈ gaussSupNormUnitBall X b.1 n ↔ ∀ β, q * M.gen X β ^ n ∈ M.CoordPolynomial β := fun n q => by
    constructor
    · rintro ⟨h1, h2⟩ β
      rw [(cn n q h1).2, Finset.sup_le_iff] at h2
      refine ⟨fun x hx => (hMulGenPowIff n q β x hx).mpr ((hC.spaceMono Ω F _ q).mp h1 x), ?_, ?_⟩
      · rw [← zpow_natCast, (hForm β n q).1]
        exact h2 _ (Finset.mem_univ _)
      · rw [← zpow_natCast, (hForm β n q).2.1]
        exact h2 _ (Finset.mem_univ _)
    · intro h
      have h1 : q ∈ X.R n 0 := (hC.spaceMono Ω F _ q).mpr fun x =>
        (hMulGenPowIff n q _ x (M.over_sp x)).mp ((h _).1 x (M.over_sp x))
      refine ⟨h1, ?_⟩
      rw [(cn n q h1).2, Finset.sup_le_iff]
      intro i _
      obtain ⟨P⟩ := (hC.liftExt L (S.K i)).nonempty
      have := (h ⟨i, P⟩).2.1
      rwa [← zpow_natCast, (hForm ⟨i, P⟩ n q).1] at this
  intro n
  refine ⟨key n, ?_, fun q hq => (key n q).mpr fun β => ?_, ?_⟩
  · obtain ⟨i⟩ := S.pos
    refine (hm.dim (fun i => (X.D (M.z i) ^ (n : ℤ))⁻¹) (X.R n 0) (fun h => ?_) (hC.finiteDim Ω F _)).congr
      fun q hq => ?_
    · exact inv_ne_zero (zpow_ne_zero _ (T.loc.vertex L Ω F t hB X b S M hM i).2.2) (congrFun h i)
    · simp only [(cn n q hq).2, GaussianRayAgreement.differentialNorm, div_eq_mul_inv]
  · refine integralSpan_induction (fun q => q * M.gen X β ^ n ∈ M.ring hC β) (by simp) (fun a h => (key n a).mp h β)
      (fun a a' h h' => add_mul a a' _ ▸ add_mem h h') (fun c a hc h => ?_) hq
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem (M.algebraMap_mem_ring_of_le_one hC hM.toIsReductionModel β hc) h
  · rintro n' _ ⟨a, ha, a', ha', rfl⟩
    refine (key _ _).mpr fun β => ?_
    rw [pow_add, mul_mul_mul_comm]
    exact (M.ring hC β).mul_mem ((key _ _).mp ha β) ((key _ _).mp ha' β)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
