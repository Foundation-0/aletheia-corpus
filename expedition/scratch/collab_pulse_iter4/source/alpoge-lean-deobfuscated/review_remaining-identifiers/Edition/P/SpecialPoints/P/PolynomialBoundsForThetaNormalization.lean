/- Reading edition
Bounds polynomial evaluations and coordinate products at algebraically bounded inputs and
combines expansion and base hypotheses to obtain normalized theta systems.
-/

import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.SpecialPoints.L.LinearApproachMonomialReindexing
import P.SpecialPoints.W.WronskianMinorNonvanishing
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.ThetaNormalization2
open PureShimura2 PureShimuraBounds2.K MvPolynomial
theorem eval_homogeneous_scaled_coords {σ : Type} [Fintype σ] {j : ℕ} {P : MvPolynomial σ ℂ} (p : P.IsHomogeneous j) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = j := by rw [← p (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem bounded_polynomial_eval2 {Z r : ℕ} {P : MvPolynomial (Fin r) ℂ} (z : ScaleAtLeast65536 Z) (l : r ≤ Z) (p : productCoeff Z P) {x : Fin r → ℂ} (s : ∀ i, flagWeightsSatisfy Z (x i)) :
    flagWeightsSatisfy (A 1 Z) (eval x P) := by
  have : levelPowerOperator (hFrame7 z) r 0 := ⟨l⟩
  have : smallCols ℂ (hFrame7 z) x 0 := ⟨fun y => s y.1⟩
  have := Place2.eval_poly (s := hFrame7 z) p
  exact weight_mono4 (K.degreeBlock (K := ℂ) (hFrame7 z) 99 (b := eval x P) (by decide) ()) (double_ack_level_le_ack_six z 99)
theorem bounded_coordinate_product {Z j r : ℕ} (z : ScaleAtLeast65536 Z) (l : j ≤ Z) {x : Fin r → ℂ} (s : ∀ i, flagWeightsSatisfy Z (x i)) (I : Fin j → Fin r) :
    flagWeightsSatisfy (A 1 Z) (∏ l, x (I l)) := by
  have : levelPowerOperator (hFrame7 z) j 0 := ⟨l⟩
  have : ∀ i, smallCols ℂ (hFrame7 z) (x i) 0 := fun i => ⟨fun _ => s i⟩
  exact weight_mono4 (K.degreeBlock (K := ℂ) (hFrame7 z) 99 (b := ∏ l, x (I l)) (by decide) ()) (double_ack_level_le_ack_six z 99)
theorem normalized_theta_from_faithful (hDistLe6 : ThetaBaseExistence) (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (pr : SubdataAndModularForms.QuotientGrowthBound) (channelSide : SingletonBaseCriterion) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (wr : BoundedWronskianPowerExpansion F) : NormalizedThetaFromFaithful F := by
  intro D R q h B l M m v m0 hM0
  obtain ⟨w, r, η, d, sz, coordTransforms, va⟩ := h B l M m v m0 hM0
  obtain ⟨β, hβ⟩ := (monoElt D).1
  obtain ⟨cd, c⟩ := ModelValuationsAndHeights.K.ex monoElt hβ
  obtain ⟨t, P, t0, hP⟩ := wr D R q h (F B) (l.trans (le_apply_of_ground_relation g B)) M w r η β (level_bound_mono2 v (le_apply_of_ground_relation g B)) sz coordTransforms
    (fun B' b => va B' ((le_apply_of_ground_relation g B).trans b)) hβ
  have hIter : MonotoneWithAckermannLowerBound (hxPolar F) := ground_iterated_scale g (j := 99) (by omega)
  have hLeIter : ∀ x, F x ≤ hxPolar F x := ground_iterate_mono_index g (j := 1) (k := 99) (by omega)
  generalize hxPolar F = G at hP hIter hLeIter ⊢
  have a1 : ∀ x, A 1 x ≤ G x := fun x => (ack_iterate_mono_index2 (by omega) x).trans (hIter.le x)
  have top : ∀ x, G (G (G x)) ≤ hxPolar G x := ground_iterate_mono_index hIter (j := 3) (k := 99) (by omega)
  have nz : ∀ y ∈ D.X, ∃ I, eval (η y) (P I) ≠ 0 := fun y x => (WronskianPowerBounds.theta_tangent_eq_zero_of_proportional c hDistLe6 v.1 v.2.1 coordTransforms.2 x).imp fun I n =>
    right_ne_zero_of_mul (((hP I).2.2 y x).symm.trans_ne (pow_ne_zero w n))
  obtain ⟨k, hK, e, u, θ, u0, hWronskian, hθ⟩ := WronskianPowerBounds.exists_normalized_monomial_reindex channelSide v.1 v.2.1 coordTransforms.2 (Nat.succ_pos _) (Q := P) (fun I => ⟨(hP I).1, fun t' =>
    WronskianPowerBounds.linear_approach_const_mul_pow (pr D M w r η β I v.1 v.2.1 (WronskianPowerBounds.homogeneous_coefficients_coord coordTransforms.2) hβ).2.1 (t' / t) fun y x =>
      ((congrArg (t' / t * ·) ((hP I).2.2 y x)).trans (by rw [← mul_assoc, div_mul_cancel₀ _ t0])).symm⟩) nz
  have b : ScaleAtLeast65536 (F B) := q.sd.1.trans (l.trans (le_apply_of_ground_relation g B))
  have : levelPowerOperator (hFrame7 b) w 0 := ⟨le_of_add_le_left sz⟩
  have : levelPowerOperator (hFrame7 b) r 0 := ⟨le_of_add_le_right sz⟩
  have : levelPowerOperator (hFrame7 b) (W.domainComplexDimension D) 0 := ⟨((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans (q.sd.2.1.1.trans (l.trans (le_apply_of_ground_relation g B)))⟩
  have n1 : w * (W.domainComplexDimension D + 1) + 1 ≤ A 1 (F B) := le_ack_six_of_scale_bound b _
  have hSizeLe : w * (w * (W.domainComplexDimension D + 1) + 1) + (Fintype.card (Fin (W.domainComplexDimension D + 1) → Fin r) + r ^ (w * (W.domainComplexDimension D + 1) + 1)) ≤ A 1 (F B) := le_ack_six_of_scale_bound b _
  refine ⟨_, k, θ, d.mul_right _, (((Nat.add_le_add_left hK _).trans hSizeLe).trans (a1 _)).trans
    ((hIter.mono ((hLeIter B).trans (le_apply_of_ground_relation hIter _))).trans (top B)), hWronskian, fun B' l' y cm => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨I, n⟩ := nz y cm.1.1
    obtain ⟨Q, hDefinable, hIsFormula⟩ := hWronskian.1.2.2.2.2 1 (fun y => eval (η y) (P I)) (by rw [mul_one]; exact WronskianPowerBounds.homogeneous_coefficients_eval (WronskianPowerBounds.homogeneous_coefficients_coord coordTransforms.2) (hP I).1)
    refine n ((hIsFormula y cm.1.1).trans ?_)
    rw [z, eval_zero]
    exact hDefinable.coeff_eq_zero (by simp)
  obtain ⟨-, s, s0, hs⟩ := va B' l' y cm
  have m1 : G (F B) ≤ G (F B') := hIter.mono (g.mono l')
  have z : ScaleAtLeast65536 (G (F B')) := b.trans ((le_apply_of_ground_relation hIter _).trans m1)
  have hs' := fun i => weight_mono4 (hs i) (le_apply_of_ground_relation hIter _)
  refine ⟨s ^ (w * (W.domainComplexDimension D + 1) + 1) / u, div_ne_zero (pow_ne_zero _ s0) u0, fun i =>
    weight_mono4 (R := A 1 (G (F B'))) ?_ ((a1 _).trans ((hIter.mono (hIter.mono (hLeIter B'))).trans (top B')))⟩
  rw [hθ, ← mul_assoc, div_mul_cancel₀ _ u0]
  rcases e i with I | I
  · rw [Sum.elim_inl, ← eval_homogeneous_scaled_coords (hP I).1]
    exact bounded_polynomial_eval2 z ((le_of_add_le_right sz).trans ((le_apply_of_ground_relation hIter _).trans m1))
      ⟨(hP I).1.totalDegree_le.trans (n1.trans ((a1 _).trans m1)), fun μ => weight_mono4 ((hP I).2.1 μ) m1⟩ hs'
  · have := bounded_coordinate_product z (n1.trans ((a1 _).trans m1)) hs' I
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    simpa only [Sum.elim_inr, map_prod, eval_X] using this

end PureShimuraBounds2.ThetaCoordinateBounds.ThetaNormalization2
