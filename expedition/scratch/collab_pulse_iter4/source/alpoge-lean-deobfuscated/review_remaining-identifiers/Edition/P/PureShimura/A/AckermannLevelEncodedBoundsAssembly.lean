/- Reading edition
Shows explicit polynomial bound functions are encoded at Ackermann levels twenty and
twenty-one, then combines component constants to give a uniform schedule constant for the
main statement.
-/

import P.SpecialPoints.G.GrowthBoundExistentials
import P.PureShimura.M.MatrixTwistAndBoundPolynomialAssembly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.IntegralityAndLevelBounds
open MvPolynomial W V K Matrix LevelReduction
open BoundedIntegralClosure (AlgebraicIntegers bounded_integrality_closure)
open Closure4 (boundedIntegral_mono)
open Siegel2.F (AlgNumbers)
theorem bound_polynomial_encoded {bound23 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 bound23) {e a b c : ℕ} (_ : e ≤ bound23) (_ : a ≤ bound23) (_ : b ≤ bound23) (_ : c ≤ bound23) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 20 bound23) fun x => adjugateTracePairing e a b c x := by
  simp only [adjugateTracePairing, boundPolynomial, auxiliaryBound6]
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
theorem nested_power_bound_encoded {bound23 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 bound23) {a b : ℕ} (_ : a ≤ bound23) (_ : b ≤ PureShimuraBounds2.A 20 bound23) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 21 bound23) fun x => ((x + 3) ^ a + 1 + x + 2) ^ b := by
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
end PureShimura2.ModelValuationsAndHeights.H.IntegralityAndLevelBounds
namespace PureShimura2.ModelValuationsAndHeights.H.IntegralityAndLevelBounds
open MvPolynomial W V K Matrix LevelReduction
open BoundedIntegralClosure (AlgebraicIntegers bounded_integrality_closure)
open Closure4 (boundedIntegral_mono)
open Siegel2.F (AlgNumbers)
set_option maxHeartbeats 800000 in
theorem uniform_schedule_of_component_bounds {bound23 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 bound23) (bs : ThetaBaseExistence) (monoElt : ModelChartReductionBridge) (pr : SubdataAndModularForms.QuotientGrowthBound) (down2 : PrimeZeroLocusOpenDense) (hAnalytic2 : WronskianJacobianBound) {n : ℕ} (h0 : n ≤ bound23)
    (slotDegree : ∀ e ≤ n, ∃ c ≤ bound23, PureShimuraBounds2.Schedule.rowSchedule (fun h : analyticFiber => h e) c) (ch : ∃ c ≤ bound23, PureShimuraBounds2.Schedule.rowSchedule (fun h : ModelValuationsAndHeights.heightBound24 => h n) c)
    (hRowSchedule : ∃ c ≤ bound23, PureShimuraBounds2.Schedule.rowSchedule (fun h : ChartIntegralityStatement => h n) c) (size2 : ∀ e ≤ n, ∃ c ≤ bound23, PureShimuraBounds2.Schedule.rowSchedule (fun h : IntegralScalingExists => h e (e + 2)) c) :
    ∃ c ≤ PureShimuraBounds2.A 21 bound23, PureShimuraBounds2.Schedule.rowSchedule (fun h : H.EstimateStatement => h n) c := by
  classical
  obtain ⟨c₁, s₁, ch⟩ := ch
  obtain ⟨c₃, s₃, hRowSchedule⟩ := hRowSchedule
  choose! c₂ s₂ slotDegree using slotDegree
  choose! c₄ s₄ size2 using size2
  replace ch := fun D => ch D
  replace hRowSchedule := fun D => hRowSchedule D
  obtain ⟨growthExponent, s₅, h₅⟩ : ∃ c ≤ PureShimuraBounds2.A 20 bound23, ∀ e ≤ n, ∀ x : ℝ, x ≥ 0 → |adjugateTracePairing e (c₂ e) c₃ (c₄ e) x| ≤ (x + 2) ^ c :=
    ⟨_, le_rfl, fun e l => bound_polynomial_encoded hContainsSL (l.trans h0) (s₂ e l) s₃ (s₄ e l)⟩
  obtain ⟨c, s₆, h₆, l₁⟩ : ∃ c ≤ PureShimuraBounds2.A 21 bound23, (∀ x : ℝ, x ≥ 0 → |((x + 3) ^ c₁ + 1 + x + 2) ^ growthExponent| ≤ (x + 2) ^ c) ∧ c₁ ≤ c :=
    ⟨_, le_rfl, nested_power_bound_encoded hContainsSL s₁ s₅, PureShimuraBounds2.Setup6.standardProductBasis s₁⟩
  refine ⟨c, s₆, fun D r M w z Δ hn hM E β lam B hBSpec ⟨l1, hLambdaSpec, S, hSSpec, hSCondition⟩ => ?_⟩
  have en : domainComplexDimension D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₁ s₂ s₃ s₄ s₅ s₆ h0 hContainsSL
  obtain ⟨cd, cc⟩ := ex monoElt l1
  obtain ⟨s, P, ⟨⟨A₀, a1, a2⟩, ⟨d₁, hFirstCoeffSpec, hFirstCoeffBound, hFirstCoeffRelation⟩, p1, p2, hStep16, hEvalNeZero, hPolynomialSpec⟩, ⟨h, -, -, hAuxSpec⟩, d₂, hSecondCoeffNeZero, hSecondCoeffBound, hDistBound⟩ := ch D r M w z Δ hn hM E β lam
    B hBSpec ⟨l1, hLambdaSpec, S, ⟨hSSpec.1, fun k u => hSSpec.2 k (u.trans (Nat.pow_le_pow_right (by omega) l₁))⟩, hSCondition⟩ {D.y₀} (by simpa using EntrywiseAnalyticAt.P.base_point_mem_domain)
  obtain ⟨Y, hPowerLeY, y2, hYUpperBound⟩ : ∃ Y : ℕ, (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ ≤ Y ∧ Δ ≤ Y ∧
      adjugateTracePairing (domainComplexDimension D) (c₂ (domainComplexDimension D)) c₃ (c₄ (domainComplexDimension D)) Y ≤ (Δ + B + 2) ^ c := by
    have a := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    have b := Real.log_nonneg (one_le_two (α := ℝ))
    refine ⟨⌈((Δ : ℝ) + B + 3) ^ c₁⌉₊ + Δ, ?_, Nat.le_add_left _ _, (le_abs_self _).trans ((h₅ _ ((Nat.div_le_self _ _).trans
      ((rank_le_width _).trans hn)) _ (Nat.cast_nonneg _)).trans (le_trans ?_ ((le_abs_self _).trans (h₆ _ (by positivity)))))⟩
    · rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Nat.cast_add]
      exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right Δ.cast_nonneg))
    · rw [Nat.cast_add]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ ((Δ : ℝ) + B + 3) ^ c₁ by positivity)]) _
  generalize (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ = B₁ at *
  generalize ((Δ : ℝ) + B + 2) ^ c = F at *
  clear h₅ h₆ ch hSSpec hSCondition
  obtain ⟨-, M0, -, hPosParam, wr'⟩ := E.pos
  replace hEvalNeZero := hEvalNeZero _ (Finset.mem_singleton_self _)
  obtain ⟨p, p0, hPLe, hPSpec, hPRelation⟩ := exists_dehomogenization3 p2 (fun z => hEvalNeZero (by rw [z, map_zero])) hStep16
  obtain ⟨U, q₀, u1, hUSpec, hQZeroSpec, u4⟩ := slotDegree _ en p Y (Y + Y) p0 (hPLe.trans (Nat.cast_le.1 (p1.trans hPowerLeY))) (by positivity)
    fun μ => CramerKernelSpan.mono (hPSpec μ) (by linarith)
  obtain ⟨q, hq⟩ := exists_algebraic_coeff_shift hQZeroSpec
  obtain ⟨T, T', t1, t2, hMatrixBound, hInverseBound⟩ := matrixBlock U u1 (c := (Y + 2) ^ c₂ (domainComplexDimension D)) (Nat.one_le_pow _ _ (by omega)) fun i j => by
    exact_mod_cast hUSpec i j
  have mm : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (X' : Matrix (Fin b) (Fin c) ℤ) (v : Fin c → ℂ),
      X.map Int.cast *ᵥ X'.map Int.cast *ᵥ v = (X * X').map Int.cast *ᵥ v := fun X X' v =>
    (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (Matrix.map_mul (f := Int.castRingHom ℂ)).symm)
  have hMulVecLeftInverse : ∀ v : _ → ℂ, T.map Int.cast *ᵥ T'.map Int.cast *ᵥ v = v := fun v => by
    rw [mm, t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  obtain ⟨A, hAEntriesAlgebraic, e1⟩ : ∃ A : Fin (domainComplexDimension D + 1) → Fin r → ℂ, (∀ j i, A j i ∈ AlgNumbers) ∧ ∀ y, linearCoordinates z A y = T'.map Int.cast *ᵥ s y :=
    ⟨fun j i => (T' * A₀) j i, fun _ _ => intCast_mem _ _, fun y => ((congrArg _ (a2 y)).trans (mm T' A₀ _)).symm⟩
  have e2 : ∀ y, s y = T.map Int.cast *ᵥ linearCoordinates z A y := fun y => by rw [e1, hMulVecLeftInverse]
  have hValuesEqOnX : ∀ y ∈ D.X, directionalJetDet D β (linearCoordinates z A) y = directionalJetDet D β s y := fun y m => by
    rw [funext e2, det_functional_matrix_mul cc (fun j => (combination_homogeneous E A j).1.1) _ m, ← Int.cast_det, t2, Int.cast_one, one_mul]
  have hYCastNonneg : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have hScaledWLeScaledY : w * (domainComplexDimension D + 1) + 1 ≤ Y * (domainComplexDimension D + 1) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))
  have hCastRLeY : (r : ℝ) ≤ Y := Nat.cast_le.2 (by omega)
  have n1 : (0 : ℝ) ≤ domainComplexDimension D * (Y + 2) ^ c₂ (domainComplexDimension D) + (Y + (Y + Y) + 2) ^ c₂ (domainComplexDimension D) := by positivity
  have hYTermNonneg : (0 : ℝ) ≤ Y + (Y * (domainComplexDimension D + 1) + 1) * (domainComplexDimension D + 1 + (Y + 2) ^ c₂ (domainComplexDimension D)) := by positivity
  have up : ∀ k a, k ≤ Y * (domainComplexDimension D + 1) + 1 → IntegralBoundedRelation D.X B₁ k a s → IntegralBoundedRelation D.X (boundPolynomial (domainComplexDimension D) (c₂ (domainComplexDimension D)) Y) k a (linearCoordinates z A) := fun k a l u => by
    have := (bounded_integrality_closure _ _ _ _ _ _ k 1 a s (linearCoordinates z A) one_pos u).1 fun j => span_products_congr_on_set (spanProductsNonzero_int_combo (T j) fun i => (hMatrixBound j i).1)
      fun y _ => congrFun (e2 y) j
    rw [mul_one, Fintype.card_fin] at this
    refine boundedIntegral_mono this (le_add_of_nonneg_of_le n1 (add_le_add hPowerLeY ?_))
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
  replace hFirstCoeffRelation := fun i => up _ _ (Nat.le_add_left _ _) (hFirstCoeffRelation i)
  replace hDistBound := span_products_congr_on_set (up _ _ hScaledWLeScaledY hDistBound) fun y m => congrArg (fun t => d₂ * (lam * t ^ w)) (hValuesEqOnX y m)
  have hZASpec : IntegralOverCoordinates z A := fun i => int_of_scaled_span_products (hFirstCoeffRelation i) hFirstCoeffSpec
  have hLambdaMulPow := homogeneous_const_mul lam (homogeneous_pow3 (wronskian_combination_homogeneous pr E l1 A) w)
  have hBoundImpliesAlgebraic : ∀ {B d}, IsBoundedAlgebraic B d → d ∈ AlgNumbers := fun h => algInt_mem_algebraicNumbers ⟨_, h.1⟩
  have hEstimateNonneg : 0 ≤ boundPolynomial (domainComplexDimension D) (c₂ (domainComplexDimension D)) Y := add_nonneg n1 hYTermNonneg
  have sz : ∀ j, SizeAtMost2 (boundPolynomial (domainComplexDimension D) (c₂ (domainComplexDimension D)) Y) (auxiliaryBound6 (domainComplexDimension D) (c₂ (domainComplexDimension D)) c₃ Y) (q j) := fun j => (hq j).2.1.le
    (by push_cast; exact le_add_of_nonneg_right hYTermNonneg) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hScaledYLeBound : Y * (domainComplexDimension D + 1) + 1 ≤ auxiliaryBound6 (domainComplexDimension D) (c₂ (domainComplexDimension D)) c₃ Y := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hPowerLeBound : ∀ k ≤ Y * (domainComplexDimension D + 1) + 1, (Δ + M + k + 2) ^ c₃ ≤ auxiliaryBound6 (domainComplexDimension D) (c₂ (domainComplexDimension D)) c₃ Y := fun k l =>
    (Nat.pow_le_pow_left (Nat.add_le_add_right (add_le_add (add_le_add y2 (hM.trans y2)) l) 2) _).trans (Nat.le_add_left _ _)
  rw [adjugateTracePairing, show auxiliaryBound6 (domainComplexDimension D) (c₂ (domainComplexDimension D)) c₃ (Y : ℝ) = (auxiliaryBound6 (domainComplexDimension D) (c₂ (domainComplexDimension D)) c₃ Y : ℕ) by simp [auxiliaryBound6]] at hYUpperBound
  generalize auxiliaryBound6 (domainComplexDimension D) (c₂ (domainComplexDimension D)) c₃ Y = Q at *
  generalize boundPolynomial (domainComplexDimension D) (c₂ (domainComplexDimension D)) Y = B₃ at *
  have hCoordinateSpec := fun y (v : zeroLocus4 D.X (fun x (o : Option _) => o.elim (lam * directionalJetDet D β (linearCoordinates z A) x ^ w) (z x)) y) k (t : AlgNumbers) (o : Option _) f =>
    hRowSchedule D r M w z Δ hn hM E A M k (fun x => t * o.elim (lam * directionalJetDet D β (linearCoordinates z A) x ^ w) (z x)) y hZASpec M0 dvd_rfl f
      (v.isBetweenAt_of_affine 1 (fun o' : Option _ => o'.elim (C t * X o) fun j => ∑ i, C ⟨_, hAEntriesAlgebraic j i⟩ * X (some i)) 0 (by simp) v.1 fun x m =>
        ⟨m, by simp, fun o' => by
          cases o' <;> simp only [Option.elim_none, Option.elim_some, map_sum, map_mul, aeval_C, aeval_X, map_one, one_pow, div_one] <;> rfl⟩)
  have f1 : ∀ (t : ℂ) i, D.IsAutomorphicForm M (w * 1) fun x => t * z x i := fun t i => homogeneous_const_mul t ((mul_one w).symm ▸ E.coordForm i)
  have hLambdaMulPowNeZero : ∀ y, zeroLocus4 D.X (fun x (o : Option _) => o.elim (lam * directionalJetDet D β (linearCoordinates z A) x ^ w) (z x)) y → lam * directionalJetDet D β (linearCoordinates z A) y ^ w ≠ 0 :=
    fun y v u => mul_ne_zero hLambdaSpec (pow_ne_zero w (hValuesEqOnX _ EntrywiseAnalyticAt.P.base_point_mem_domain ▸ right_ne_zero_of_mul (hAuxSpec _ EntrywiseAnalyticAt.P.base_point_mem_domain ▸ hEvalNeZero)))
      ((aeval_X _ none).symm.trans (v.2 (X none) ((aeval_X _ none).trans u) _ EntrywiseAnalyticAt.P.base_point_mem_domain))
  have := liftData7.countable4
  have := liftData7.countable_mvPolynomial2 (Option (Fin r)) AlgNumbers
  obtain ⟨y₀, v₀⟩ : ∃ y, zeroLocus4 D.X (fun x (o : Option _) => o.elim (lam * directionalJetDet D β (linearCoordinates z A) x ^ w) (z x)) y :=
    cc.modelPoint _ (analytic_eval (algebraMap AlgNumbers ℂ) fun o : Option _ => o.rec hLambdaMulPow.1.1 fun i => (E.coordForm i).1.1)
  obtain ⟨s0, ind, hBaseCoordinateSpec⟩ := hCoordinateSpec y₀ v₀ _ ⟨_, hBoundImpliesAlgebraic hSecondCoeffBound⟩ none (homogeneous_const_mul _ hLambdaMulPow)
  have al : ∀ i o, firstRadius Q (extendProfiles (linearCoordinates z A y₀)) (chartCoordinates5 w z β A lam d₁ d₂ i y₀ o) ∧ IntegralRootBound B₃ Q (chartCoordinates5 w z β A lam d₁ d₂ i y₀ o) (extendProfiles (linearCoordinates z A y₀)) := by
    rintro i (_ | _ | j)
    · have a := admissible_setup_at_chart hDistBound v₀.1 s0
      exact ⟨isAlgebraicOverCoords_mono5 (hBaseCoordinateSpec (isIntegral_of_admissible_setup a)).1 (hPowerLeBound _ hScaledWLeScaledY), a.le le_rfl (hScaledWLeScaledY.trans hScaledYLeBound)⟩
    · have a := admissible_setup_at_chart (hFirstCoeffRelation i) v₀.1 s0
      have b := ((hCoordinateSpec y₀ v₀ 1 ⟨_, hBoundImpliesAlgebraic hFirstCoeffBound⟩ (some i) (f1 _ i)).2.2 (isIntegral_of_admissible_setup a)).1
      rw [pow_one] at a b
      exact ⟨isAlgebraicOverCoords_mono5 b (hPowerLeBound _ (Nat.le_add_left _ _)), a.le le_rfl ((Nat.le_add_left _ _).trans hScaledYLeBound)⟩
    · exact ⟨isAlgebraicOverCoords_mono5 (coord_algebraic_and_admissible j).1 ((Nat.le_add_left _ _).trans hScaledYLeBound), (coord_algebraic_and_admissible j).2.le hEstimateNonneg ((Nat.le_add_left _ _).trans hScaledYLeBound)⟩
  have hQuotientNeZero := div_ne_zero (mul_ne_zero hSecondCoeffNeZero (hLambdaMulPowNeZero y₀ v₀)) (pow_ne_zero (w * (domainComplexDimension D + 1) + 1) s0)
  have hCoveringMapOn : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • linearCoordinates z A p.1) {x | eval (T.map Int.cast *ᵥ x) P ≠ 0} := by
    simp only [e1, ← mulVec_smul]
    exact hPolynomialSpec.homeomorph_comp ⟨⟨(T'.map Int.cast *ᵥ ·), (T.map Int.cast *ᵥ ·), hMulVecLeftInverse, fun v => by
      beta_reduce; rw [mm, mul_eq_one_comm.1 t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]⟩,
      continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
  choose d d0 d1 d2 using fun i => size2 _ en _ (chartCoordinates5 w z β A lam d₁ d₂ i y₀) (some ∘ some) (some none) none q Q w B₃ (by simp)
    ⟨⟨Nat.succ_pos'.trans_le hScaledYLeBound, ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_of_succ_le hScaledWLeScaledY)).trans hScaledYLeBound, hEstimateNonneg⟩, ⟨ind, hQuotientNeZero⟩, al i,
      fun j => ⟨sz j, eval_int_poly_ne_zero_of_indep ind (hq j).1, fun v c u => by rw [(hq j).2.2.2, u]; fin_cases c <;> simp⟩,
      analyticOnNhd_of_differentiableOn bs down2 pr hAnalytic2 cc E hZASpec hCoveringMapOn (fun y m l u o => u (by
        rw [mulVec_smul, ← e2]
        exact (estimates6.eval_scale_homogeneous (RingHom.id ℂ) p2 l _).trans (mul_eq_zero_of_right _ ((hAuxSpec y m).trans (by rw [← hValuesEqOnX y m, o, mul_zero]))))) (C := (Y + 2) ^ c₂ (domainComplexDimension D)) (fun x u => by
        obtain ⟨ρ, ψ, a, b, c, e, f⟩ := u4 x fun j => left_ne_zero_of_mul ((hq j).2.2.2 x ▸ u j)
        refine ⟨ρ - x, ψ, fun j => ?_, b, c, fun v m o => e v m ((hPRelation _).trans ((congrArg (eval · P) (hInverseBound (Fin.cons 1 (ψ v))).symm).trans o)),
          by simpa only [norm_prod, Pi.sub_apply, norm_sub_rev (ρ _)] using f⟩
        rw [(hq j).2.2.2, show x + Pi.single j ((ρ - x) j) = Function.update x j (ρ j) from funext fun i => by
          by_cases y : i = j <;> simp [y], a, zero_mul]) (core_sides_of_base_property hAEntriesAlgebraic (hBoundImpliesAlgebraic hFirstCoeffBound) (hBoundImpliesAlgebraic hSecondCoeffBound) v₀ s0) hQuotientNeZero fun o => (al i o).2⟩
  have hPowerNonneg : 0 ≤ (Q + B₃ + 2) ^ c₄ (domainComplexDimension D) := by positivity
  generalize (Q + B₃ + 2) ^ c₄ (domainComplexDimension D) = B₄ at *
  have hProductNonneg := mul_nonneg hYCastNonneg hPowerNonneg
  have hQCastNonneg : (0 : ℝ) ≤ Q := Q.cast_nonneg
  have d3 : ∀ I : Finset (Fin r), IsBoundedAlgebraic (Y * B₄) (∏ i ∈ I, d i) := fun I => CramerKernelSpan.mono (CramerKernelSpan.abelianProd I d _ fun i _ => d1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (I.card_le_univ.trans_eq (Fintype.card_fin r))).trans hCastRLeY) hPowerNonneg)
  have li := fun j => (bounded_integrality_closure _ _ _ D.X _ _ 1 1 _ s z one_pos (span_products_congr_on_set (spanProductsNonzero_int_combo (T' j) fun i => (hMatrixBound j i).2) fun y _ =>
    congrFun (e1 y) j)).1 fun j => span_products_congr_on_set (spanProductsNonzero_int_combo (A₀ j) (a1 j)) fun y _ => congrFun (a2 y) j
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_mul] at li
  have hFactorialTermNonneg : (0 : ℝ) ≤ domainComplexDimension D + 1 + (domainComplexDimension D + 1).factorial * ((Y + 2) ^ c₂ (domainComplexDimension D)) ^ (domainComplexDimension D + 1) := by positivity
  generalize (domainComplexDimension D + 1 + (domainComplexDimension D + 1).factorial * ((Y + 2) ^ c₂ (domainComplexDimension D)) ^ (domainComplexDimension D + 1) : ℝ) = tBadSet at *
  refine ⟨Q, A, q, d₁ * (∏ i, d i) * d₂, ⟨mul_ne_zero (mul_ne_zero hFirstCoeffSpec (Finset.prod_ne_zero_iff.2 fun i _ => d0 i)) hSecondCoeffNeZero,
    CramerKernelSpan.mono (CramerKernelSpan.mul (CramerKernelSpan.mul hFirstCoeffBound (d3 _)) hSecondCoeffBound) (by linarith), by linarith⟩, ⟨hZASpec, hAEntriesAlgebraic, fun j => boundedIntegral_mono (li j) (by linarith)⟩,
    boundedIntegral_mono (span_products_congr_on_set (span_products_mul_bounded2 hDistBound (CramerKernelSpan.mul hFirstCoeffBound (d3 _))) fun _ _ => mul_assoc _ _ _) (by linarith),
    fun j => ⟨(sz j).1, (hq j).2.2.1⟩, fun y v => ?_⟩
  obtain ⟨s1, hIndexSpec, -⟩ := hCoordinateSpec y v _ 1 none (homogeneous_const_mul _ hLambdaMulPow)
  have g1 := hLambdaMulPowNeZero y v
  refine ⟨g1, s1, fun j => eval_int_poly_ne_zero_of_indep hIndexSpec (hq j).1, fun i => ⟨?_, ?_⟩⟩
  · have a := (isIntegral_algebraMap (x := (⟨_, le_sup_left (a := AlgNumbers) (inv_mem (hBoundImpliesAlgebraic hFirstCoeffBound))⟩ : codeBit_closed (extendProfiles (linearCoordinates z A y))))).mul
      (isIntegral_of_admissible_setup (admissible_setup_at_chart (hFirstCoeffRelation i) v.1 s1))
    have b := ((hCoordinateSpec y v 1 1 (some i) (f1 _ i)).2.2 ((congrArg (IsIntegral _) (show d₁⁻¹ * (d₁ * z y i / _) = 1 * z y i / _ by
      rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hFirstCoeffSpec])).mp a)).1
    rw [pow_one] at b
    exact isAlgebraicOverCoords_mono5 (one_mul (z y i) ▸ b :) (hPowerLeBound _ (Nat.le_add_left _ _))
  · obtain ⟨φ, hPhiSpec, hPhiCoordinates⟩ := v₀.isAut_unipotent_real v
    have hPhiMapSum : ∀ j, φ (linearCoordinates z A y₀ j) = linearCoordinates z A y j := fun j => (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => by
      rw [map_mul, hPhiSpec _ (hAEntriesAlgebraic j k)]; exact congrArg _ (hPhiCoordinates (some k)))
    have a := heightBoundedAtRoots_mul (box_input_map_of_fixes_algebraics (d2 i) φ hPhiSpec) (CramerKernelSpan.mul (CramerKernelSpan.mul hSecondCoeffBound (d3 (Finset.univ.erase i))) hSecondCoeffBound)
    rw [show φ ∘ chartCoordinates5 w z β A lam d₁ d₂ i y₀ ∘ some ∘ some = extendProfiles (linearCoordinates z A y) from funext fun j => (map_div₀ φ _ _).trans (congrArg₂ _ (hPhiMapSum _) (hPhiMapSum _))] at a
    refine heightBoundedAtRoots_mono ((congrArg (HeightBoundedAtRoots q _ _ w) ?_).mp a) (by linarith)
    change _ * φ (d i * (d₁ * z y₀ i / _ / (d₂ * _ / _ ^ _))) = _
    rw [map_mul, map_div₀, map_div₀, map_div₀, map_pow, map_mul, map_mul φ d₂, hPhiMapSum, hPhiSpec _ (hBoundImpliesAlgebraic hFirstCoeffBound), hPhiSpec _ (hBoundImpliesAlgebraic hSecondCoeffBound), hPhiSpec _ (hBoundImpliesAlgebraic (d1 i)),
      show φ (z y₀ i) = z y i from hPhiCoordinates (some i), show φ (lam * _) = lam * directionalJetDet D β (linearCoordinates z A) y ^ w from hPhiCoordinates none,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    generalize lam * directionalJetDet D β (linearCoordinates z A) y ^ w = G, linearCoordinates z A y 0 = t at g1 s1
    field_simp
    ring
end PureShimura2.ModelValuationsAndHeights.H.IntegralityAndLevelBounds
