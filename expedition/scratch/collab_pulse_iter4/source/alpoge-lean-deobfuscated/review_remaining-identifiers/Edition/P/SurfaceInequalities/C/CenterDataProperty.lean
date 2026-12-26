/- Reading edition
Derives a conditional property of center data, constants and index choices directly from
the bounded-slope input and its saturation fact.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem center_data_property : GluedNonvanishingStep := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs e l n s hO h
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have n1 := (hE _ e.2).1
  have hRadiusNe : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt ((hc e).lower_bound.2 n1)).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp hRadiusNe
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have hV := (hc e).verts
  have hMidOne : (C e).m (C e).z = 1 := (hc e).coord ▸ (hc e).mid.1.apply_eq_one
  have z0 : (C e).z ≠ 0 := fun h => by simp [h] at hMidOne
  have hGenEq : M.gen X e.1 = (C e).z / X.D (C e).z := by
    rw [GaussianRayAgreement.gen, if_pos n1, (hc e).coord, div_eq_inv_mul (M.par e.1) (algebraMap Ω F _), ← map_inv₀,
      ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero _).mpr (inv_ne_zero c0))]
  obtain ⟨κ, hGenMul, hKappaOne, hProjector⟩ : ∃ κ, (M.modelWithSpecializationAndParameters I sp p).gen X (S.insertedLinePlace C e l) = M.gen X e.1 * κ ∧ (C e).m κ = 1 ∧
      ((C e).pt l).order3 ((C e).red κ) = 0 := by
    have r1 : (C e).red 1 = 1 := hV.red_one ()
    have g1 : ∀ γ ∈ I.toSkeleton.nodeSupport2, (M.modelWithSpecializationAndParameters I sp p).gen X γ = p γ / X.D (p γ) := fun γ h =>
      congrArg (· / _) (if_pos h)
    have g2 : ∀ γ ∉ I.toSkeleton.nodeSupport2, (M.modelWithSpecializationAndParameters I sp p).gen X γ = 1 / X.D (p γ) := fun γ h => congrArg (· / _) (if_neg h)
    rw [hGenEq]
    rcases l with _ | l
    · refine ⟨-1, ?_, by simp, ?_⟩
      · refine (g1 _ ((hs.nodes.2 e _).mpr (.inl rfl))).trans ?_
        rw [hs.inf, X.D.leibniz_inv, smul_eq_mul]
        by_cases h : X.D (C e).z = 0
        · simp [h]
        · field_simp
      · rw [show (C e).red (-1) = -(C e).red 1 from hV.reduce_neg2 (i := ()) (by simp), r1, Place5.order_neg_one _ hC.existence3]
    by_cases h : l = 0
    · refine ⟨1, ?_, by simp, by rw [r1, Place5.order_one13 _ hC.existence3]⟩
      refine (g1 _ ((hs.nodes.2 e _).mpr (.inr (by rw [h])))).trans ?_
      rw [hs.fin, h]
      simp
    · refine ⟨(C e).z⁻¹, ?_, by simp [hMidOne], ?_⟩
      · refine (g2 _ fun h' => by simpa [h] using (hs.nodes.2 e _).mp h').trans ?_
        rw [hs.fin, map_sub, X.D.map_algebraMap, sub_zero]
        field_simp
      · have := (C e).line.fin l 0
        rw [if_neg h, map_zero, sub_zero] at this
        rw [show (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ from hV.red_inv (i := ()) hMidOne,
          Place5.valuation_order_inv _ hC.existence3 ((hV.val_eq_one_iff_reduce_ne_zero (i := ()) hMidOne.le).mp hMidOne),
          show (C e).toReductionData.red () (C e).z = (C e).X.x from (hV.frame ()).2, this, neg_zero]
  have m1 := (hc e).mid.2 _ hO
  have hTSpec := (T.localBounds2 L Ω F t₀ hB X b S M hM e.1 _ _ c0 (hc e).lower_bound (hc e).mid).1 _ hO
  have hValTrans := ((hV.red_eq_red_iff (i := ()) m1 ((hV.ext () _).trans_le (b.valuation_algebra_map_le_one12 _))).mpr hTSpec).trans
    (hV.chartRegular () _)
  have hPowLe : (C e).m (κ ^ n) ≤ 1 := by simp [hKappaOne]
  have hRedNe : (C e).red κ ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero (i := ()) hKappaOne.le).mp hKappaOne
  have hRedEq : (C e).red (s * (M.gen X e.1 * κ) ^ n) =
      algebraMap L (C e).K (e.1.2.val (sectionReduction X M n e.1 s)) * (C e).red κ ^ n := by
    rw [mul_pow, ← mul_assoc]
    exact (hV.addLe () _ _ m1 hPowLe).trans (congrArg₂ (· * ·) hValTrans (hV.red_pow (i := ()) hKappaOne.le n))
  change ((C e).pt l).val ((C e).red (s * (M.modelWithSpecializationAndParameters I sp p).gen X (S.insertedLinePlace C e l) ^ n)) ≠ 0
  have hPtZero : ((C e).pt l).order3 (algebraMap L (C e).K (e.1.2.val (sectionReduction X M n e.1 s)) * (C e).red κ ^ n) = 0 := by
    rw [Place5.order_const_mul _ hC.existence3 hC.valZero h, Place5.order_pow18 _ hC.existence3 hRedNe, hProjector, mul_zero]
  rw [hGenMul, hRedEq]
  exact (Place5.val_ne_zero_iff2 _ hC (mul_ne_zero ((map_ne_zero _).mpr h) (pow_ne_zero _ hRedNe)) (.inr hPtZero.ge)).mpr hPtZero

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
