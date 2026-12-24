/- Reading edition
Shows the natural quadratic form at a point grows at most quadratically in its norm and
combines this with definability bounds to establish the size property at the iterated
scale.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.PureShimura.P.PeriodDomainEquivalence
import P.PureShimura.S.SiegelDomainGeometricEstimates
import P.PureShimura.B.BoundedDomainChartGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open PureShimura2 PureShimura2.Datum2 K K.P Filter Matrix

theorem exists_form_quadratic_bound (D : Datum2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Vec2 D.n ℝ, ∀ i j, |D.twistedKillingForm y i j| ≤ K * (1 + ‖y‖) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := PureShimura2.FunctionalTranscendence.BoundedDomainChart.exists_ad_mulVec_bound D.L
  set f := LinearMap.toContinuousLinearMap (killingMatrix2 D.L ℝ).mulVecLin
  refine ⟨‖f‖ * (1 + 2 * C ^ 2), by positivity, fun y i j => ?_⟩
  set e : Vec2 D.n ℝ := Pi.single j 1
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, Pi.single_apply, hk]
  have hMulVecNegEq : D.twistedKillingForm y *ᵥ e = -(f (e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)))) := by
    have hFAsMulVec : ∀ v, f v = killingMatrix2 D.L ℝ *ᵥ v := fun v => by simp [f]
    rw [hFAsMulVec, Datum2.twistedKillingForm, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  set w : Vec2 D.n ℝ := e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))
  have hw : ‖w‖ ≤ 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by
    have a1 := hC y e
    have a2 := hC y (ad D.L ℝ y *ᵥ e)
    calc ‖w‖ ≤ ‖e‖ + ‖(2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))‖ := norm_add_le _ _
      _ = ‖e‖ + 2 * ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ := by rw [norm_smul]; norm_num
      _ ≤ 1 + 2 * (C * ‖y‖ * (C * ‖y‖ * 1)) := by
          gcongr
          calc ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ ≤ C * ‖y‖ * ‖ad D.L ℝ y *ᵥ e‖ := a2
            _ ≤ C * ‖y‖ * (C * ‖y‖ * 1) := by
                gcongr
                exact a1.trans (by gcongr)
      _ = 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by ring
  have m1 : D.twistedKillingForm y i j = (D.twistedKillingForm y *ᵥ e) i := by simp [e, mulVec_single_one]
  calc |D.twistedKillingForm y i j| = ‖(D.twistedKillingForm y *ᵥ e) i‖ := by rw [m1, Real.norm_eq_abs]
    _ ≤ ‖D.twistedKillingForm y *ᵥ e‖ := norm_le_pi_norm _ i
    _ = ‖f w‖ := by rw [hMulVecNegEq, norm_neg]
    _ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2 * ‖y‖ ^ 2) := by gcongr
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2 :=         by
        have q : (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2         - (1 + 2 * C ^ 2 * ‖y‖ ^ 2) =
            2 * ‖y‖ + ‖y‖ ^ 2 + 2 * C ^ 2 + 4 * (C       ^ 2 * ‖y‖) := by ring
        have hSqMulNormNonneg : (0 : ℝ) ≤ C ^ 2 * ‖y‖ := by positivity
        have hQuadraticBound : 1 + 2 * C ^ 2 * ‖y‖ ^ 2 ≤ (1 +    2 * C ^ 2) * (1 + ‖y‖) ^ 2 := by
          nlinarith [norm_nonneg y, sq_nonneg ‖y‖,       sq_nonneg C]
        exact (mul_le_mul_of_nonneg_left hQuadraticBound (norm_nonneg f)).trans (le_of_eq (by ring))

theorem A_one_comp_eq_succ {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem sizeBound_scale {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : QuadraticFormGrowthAtPeriodPoints (hxPolar F) := by
  intro D R b h l
  have := equivalenceExtension.hcLe3 everyAtom.real_equivalence_extension h.1
  have : DomainSizeBound (hcLe3 h.1) D 0 := ⟨h⟩
  have B : ScaleAtLeast65536 (A 200 R) := (hcLe3 h.1).exists_model_with_given_periods 200
  have hNestedALeB : A 1 (A 200 R) ≤ b := (A_one_comp_eq_succ 200).trans_le ((A_iterate_le_iterate g R (j := 201) (i := 0) (k := 99)).trans (iterate_le_of_scale_le g l))
  have d : PointedDifferentialAlgebra (A 200 R) fun u : ℝ => (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ u * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.twistedKillingForm y *ᵥ x)) ∧
      (∀ i j, |D.twistedKillingForm y i j| ≤ u * (1 + ‖y‖) ^ 2) ∧ ∀ a, N.isAutomorphismMatrix D a → ∀ i j, |a i j| ≤ u * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧
      ‖D.y₀‖ ≤ u ∧ ∀ x : Vec2 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ u * ‖D.pm D.y₀ *ᵥ permutationTags x‖ := predicate_bound_of_prod_unit (hcLe3 h.1) 200
  obtain ⟨K1, -, h1⟩ := PureShimura2.FinitenessEstimates.encodedChartWitness.low D
  obtain ⟨K2, -, h2⟩ := exists_form_quadratic_bound D
  obtain ⟨auxWitness, -, h3⟩ := PureShimura2.FinitenessEstimates.encodedChartWitness.partitionEntropy D
  obtain ⟨zWitness, -, h5⟩ := PureShimura2.Z.Lattice5.nilpotent_norm_bound_by_projection (D := D)
  refine real_eventual_of_bound B d ?_ hNestedALeB
  filter_upwards [eventually_ge_atTop K1, eventually_ge_atTop K2, eventually_ge_atTop auxWitness, eventually_ge_atTop ‖D.y₀‖,
    eventually_ge_atTop zWitness] with u u1 hLeMul3 hWLe11 u4 hNLe23
  refine ⟨fun y hy => ⟨fun x => ?_, fun i j => (h2 y i j).trans (by gcongr), fun a ha i j => ?_⟩, u4, fun x hx => ?_⟩
  · exact (h1 y hy x).trans (mul_le_mul_of_nonneg_right (by gcongr) (PureShimura2.FinitenessEstimates.encodedChartWitness.twistedKillingForm_nonneg hy x))
  · exact (h3 a ha y hy i j).trans (mul_le_mul_of_nonneg_right hWLe11 (by positivity))
  · exact (h5 x hx).trans (mul_le_mul_of_nonneg_right hNLe23 (norm_nonneg _))

end PureShimuraBounds2.ValuationMatrixBounds
