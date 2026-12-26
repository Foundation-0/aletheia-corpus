/- Reading edition
Establishes unit values for bounded families without common zeros at suitable primes and
bounds ratios of evaluations using scaled products of theta coordinates.
-/

import P.SpecialPoints.B.BoundedPeriodMapExtensions
import P.SpecialPoints.B.BoundedInvariantAndVanishingStatements
import P.SpecialPoints.N.NormalizedThetaChartsAndCongruences
import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.C.ChartReductionAtGoodPrimes
import P.PureShimura.T.ThetaBaseFromNondegenerateJets
import P.PureShimura.M.ModularAlgebraicityOfSlashes

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.ThetaRatiosAndUnitValues
open MvPolynomial PureShimuraBounds2.K AlgebraicHeight PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimuraBounds2.Setup6
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
variable {T : AuxiliaryBounds} {m : T.termModel} {R : ℕ} {ι : Type} {b : ι → T.R}
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem isTypeInvariant_no_unit_solution {κ : Type} [Fintype κ] (B : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) {G : (κ → ℂ) → Prop} (g : coeffBound2 R G) {P : ι → MvPolynomial κ ℂ}
    (p : ∀ I, productCoeff R (P I)) (s : Finset κ) : isTypeInvariant valuationOrder (A 1 R) fun O (_ : Unit) => ¬ ∃ u, G u ∧ (∀ i, u i ∈ O.1 ∧ (i ∈ s → O.1.valuation (u i) = 1)) ∧
      ∀ I, ¬ O.1.valuation (eval u (P I)) = 1 := by
  classical
  have : levelPowerOperator (hFrame7 B) (Fintype.card κ) 0 := ⟨n⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g).intCast_mulVec_eq.comp
  have := fun I => Place2.eval_poly (s := hFrame7 B) (p I)
  exact predicate_bound_ack_six B
theorem exists_unit_eval_of_no_common_zero [Fintype ι] (h : FrobeniusNorm m R) (s : ∀ I, SubFamily m R (b I)) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    Ab (A 1 R) fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.CoordinateFamily V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose P p e using s
  have ev : ∀ x I, T.ev x (b I) = eval (hCrossIntegral m x) (map (algebraMap AlgNumbers ℂ) (P I)) := fun x I => by rw [e, comp_aeval_apply, eval_map]; rfl
  obtain ⟨N, p0, o⟩ := FrobeniusNorm.B.exists_unit_generator_almost_all_primes (m := m) b (fun I => (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨_, (e I).symm⟩)) n
  refine fun q hq l V v => ⟨fun I => ?_, fun x k => by_contra fun z => ?_⟩
  · rw [e, (P I).as_sum, map_sum]
    exact sum_mem fun μ _ => by
      rw [aeval_monomial]
      exact mul_mem (algebraMap_mem5 _ (large_primes_mem_valuation (K.P.height_bound_map (algebraMap AlgNumbers ℂ) ((p I).2 μ)) q hq ((standardProductBasis le_rfl).trans_lt l) V v :))
        (prod_mem fun i _ => pow_mem (m.z_mem2 _ _) _)
  obtain ⟨c, c1, c2⟩ := (membership_iff.1 k).2
  refine everyAtom.equivariant_exponent_bounds _ (fun O _ => ¬ ∃ u, u ∈ Set.range (hCrossIntegral m) ∧ (∀ i, u i ∈ O ∧ (i ∈ c.support → O.valuation (u i) = 1)) ∧
    ∀ I, ¬ O.valuation (eval u (map (algebraMap AlgNumbers ℂ) (P I))) = 1) (hundred_le_lam h.1) (isTypeInvariant_no_unit_solution h.1 h.2.1 h.2.2.2.2.2 (fun I => ⟨le_trans (Finset.sup_mono
      (support_map_subset (algebraMap AlgNumbers ℂ) (P I))) (p I).1, fun μ => by rw [coeff_map]; exact K.P.height_bound_map _ ((p I).2 μ)⟩) _) (fun n => ?_) q hq l V v
    ⟨_, ⟨x, rfl⟩, fun i => ⟨k.1 i, c2 i⟩, fun I t => z ⟨I, ev x I ▸ t⟩⟩
  obtain ⟨q, hq, l, O, v, -⟩ := Z.ThetaRatiosAndUnitValues.sum_product_of_injective_placement 1 (N + n) one_pos
  refine ⟨q, hq, by omega, O, v, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, u, z⟩
  obtain ⟨I, t⟩ := (o q hq (Nat.not_dvd_of_pos_of_lt p0 (by omega)) O v).2 x (membership_iff.2 ⟨fun i => (u i).1, c, c1, fun i => (u i).2⟩)
  exact z I (ev x I ▸ t)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem bounded_ratio_of_theta_products (B : ScaleAtLeast65536 R) {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ} {f : ι → Fin a → Fin r}
    {f' : m.κ → Fin a' → Fin r'} {π : T.X → Y} (p : ∀ x, π x ∈ U) (unitaryLieAlgebra : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y) (fx : ∀ I, b I ∈ T.fixedPoints m.Γ)
    (v : ∀ x, ∃ s ≠ 0, ∀ I, T.ev x (b I) = s * ∏ k, θ (π x) (f I k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, hCrossIntegral m x i = s * ∏ k, θ' (π x) (f' i k))
    (g : coeffBound2 R (scaledThetaPairs U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R) (ξ I J) :
    firstRadius ℂ (A 2 (A 1 R)) (hCrossIntegral m ξ) (T.ev ξ (b I) / T.ev ξ (b J)) := by
  have k : ∀ x (s : ℂ), s ≠ 0 → T.ev x (b I) / T.ev x (b J) = (∏ k, (s • θ (π x)) (f I k)) / ∏ k, (s • θ (π x)) (f J k) := fun x s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [q, Finset.prod_mul_distrib, mul_div_mul_left, c0, n]
  refine ((everyAtom.complex_fiber_witnesses (m.κ → ℂ) ℂ _ (hundred_le_lam B) (standardProductBasis (by simpa [lexKey, FiniteCoords.ι] using l.2.2.2.2)) (P.eq_zero_of_zsmul_eq_zero (hundred_le_lam B) (k := 1)) (fun _ u => ∃ p q s, scaledThetaPairs U θ' θ (p, q) ∧
    ¬ s = 0 ∧ (∀ i, u.1 i = s * ∏ k, p (f' i k)) ∧ (∏ k, q (f J k) = 0 → u.2 = 0) ∧ (¬ ∏ k, q (f J k) = 0 → u.2 * ∏ k, q (f J k) = ∏ k, q (f I k)))
      ?_ () _ _ ?_).2 ((Set.countable_singleton (T.ev ξ (b I) / T.ev ξ (b J))).mono ?_)).1
  · generalize scaledThetaPairs U θ' θ = G at g
    have : levelPowerOperator (hFrame7 B) r 0 := ⟨l.1⟩
    have : levelPowerOperator (hFrame7 B) r' 0 := ⟨l.2.1⟩
    have : levelPowerOperator (hFrame7 B) a 0 := ⟨l.2.2.1⟩
    have : levelPowerOperator (hFrame7 B) a' 0 := ⟨l.2.2.2.1⟩
    have : levelPowerOperator (hFrame7 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2⟩
    have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g).comp
    exact predicate_bound_ack_six B
  · obtain ⟨s, n, w⟩ := v' ξ
    exact ⟨_, _, s, ⟨_, p ξ, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (w i).trans (by rw [one_smul]),
      fun z => (k ξ 1 one_ne_zero).trans (div_eq_zero_iff.2 (.inr z)), fun z => (eq_div_iff z).1 (k ξ 1 one_ne_zero)⟩
  rintro d ⟨_, _, s, ⟨y, o, t', t, n', n, ⟨⟩⟩, s0, q, z, z'⟩
  obtain ⟨x, w⟩ := unitaryLieAlgebra y o
  obtain ⟨c, c0, w'⟩ := v' x
  obtain ⟨u, e⟩ : ∃ u : ℂˣ, hCrossIntegral m ξ = hCrossIntegral m (u • x) := ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0),
    _root_.funext fun i => (q i).trans (Eq.trans (by
      rw [show T.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
      simp [Finset.prod_mul_distrib, mul_assoc]) (ev_smul_z _ x i).symm)⟩
  replace e : ∀ I, T.ev ξ (b I) = T.ev (u • x) (b I) := fun I => by
    obtain ⟨P, i⟩ := (aeval m.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (fx I)))
    rw [← i, comp_aeval_apply, comp_aeval_apply]; exact congrArg (aeval · P) e
  rw [Set.mem_singleton_iff, e, e, k _ t n, w]
  exact (em _).elim (fun y => (z y).trans (div_eq_zero_iff.2 (.inr y)).symm) fun y => (eq_div_iff y).2 (z' y)
theorem reducedFourVertexData_one {n : ℕ} (B : ScaleAtLeast65536 R) : ReducedFourVertexData R (1 : SquareMatrix n ℚ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  exacts [Int.cast_one (R := ℚ) ▸ of_int_cast_abs_le (by exact_mod_cast P.eq_zero_of_zsmul_eq_zero B (k := 1)) (P.eq_zero_of_zsmul_eq_zero B), bounded_zero3 (P.eq_zero_of_zsmul_eq_zero B)]
end PureShimuraBounds2.M.ThetaRatiosAndUnitValues
namespace PureShimura2.FrobeniusNorm.B
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel MvPolynomial PureShimura2.isBoundedMeasurable2 PureShimuraBounds2 PureShimuraBounds2.Setup6
open normProduct (IsBoundedIsogeny translateWitt queryKey ratMatrixToComplex Place2 LocalAlgebraicChart inSomeLocalChart Control SubFamily affineLineGrading)
theorem scheme_bound_of_theta_model_estimates {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (fl : PureShimura2.F.CanonicalHeights2) (exceptionRateNNReal : ModularFormStatement) (invariant_integrality_holds : invariantIntegralityAtPrimes) (b1 : ModelProjectionProperties) (fr : explicitStabilizerConstants) (ta : KummerInertiaRootGeneration) {S : Scheme2} (nm : ExplicitInequalities2 F S) (hDim10 : M.ExistsJointDomainModels F S)
    (hk : M.DomainModelTransitionAndLift F S) (sp : M.GoodReductionOutsideModelBound F) (sr : M.ModelTransitionBounds F) (noether_normalization2 : M.PrimeAvoidanceFiniteness F) (hLt2 : M.BoundedCommonDenominator F) : M.ModelChartReductionBridge (hxPolar F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩
  obtain ⟨B, -, ⟨p0, t0, hSizeCond⟩, ms, d, h⟩ := I.sz
  have is := I.is
  have hThreeAdmissible : PureShimuraBounds2.logT 3 R := ⟨three_pos, dvd_rfl, K.P.eq_zero_of_zsmul_eq_zero B.1⟩
  have e : ∀ x, o.pr x = point2 (D' := D) o 1 x := fun x => (rational_action_one _).symm
  obtain ⟨T', o', q⟩ := hDim10 D R 2 (fun _ => D) (fun _ => 1) ![3, M] two_pos (K.P.eq_zero_of_zsmul_eq_zero B.1) B
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, B, hThreeAdmissible⟩, ⟨d, h⟩, B, p0, t0, hSizeCond⟩)
  obtain ⟨m₃, I₃⟩ : ∃ m, PureShimuraBounds2.M.Support2 (F R) o' 1 (S.C D) 3 m := q 0
  obtain ⟨m', I'⟩ : ∃ m, PureShimuraBounds2.M.Support2 (F R) o' 1 (S.C D) M m := q 1
  have inducedMap := nm.inducedMap D D 1 0 M 3 R B B ⟨p0, t0, hSizeCond⟩ hThreeAdmissible (PureShimuraBounds2.M.ThetaRatiosAndUnitValues.reducedFourVertexData_one B.1) (fun _ => AlgebraicHeight.bounded_zero3 (K.P.eq_zero_of_zsmul_eq_zero B.1)) ⟨fun x => by simp,
    ⟨by simp [ad], eq_bot_iff.2 (Submodule.span_le.2 (by
      rintro _ ⟨x, -, x', b, rfl⟩
      obtain rfl : x' = 0 := (show D.partner 0 ≤ ⊥ from sInf_le ⟨fun _ _ _ t => t ▸ mulVec_zero _, zero_mem _⟩) b
      exact mulVec_zero _))⟩, fun y k => by rwa [add_zero, show realMatrix 1 *ᵥ y = y from rational_action_one y]⟩
  have hInductionAtOne := (hk _ _ _ _ _ _ _ _ I₃).1 _ _ _ m' 1 1 I' (PureShimuraBounds2.M.ThetaRatiosAndUnitValues.reducedFourVertexData_one I'.sz.1.1) (by rw [map_one])
  have cm := (hk _ _ _ _ _ _ _ _ I).2
  obtain ⟨⟨hImageEq, ⟨w, hWidthBound, -, hWCond, hWEstimate, -, hWSpec⟩, -⟩, i₃, i', s₃, s'⟩ := And.intro (nm.nm D 3 R B hThreeAdmissible) (And.intro I₃.is (And.intro I'.is
    (And.intro I₃.sz.2.2.2.1 I'.sz.2.2.2.1)))
  clear I I₃ I' q
  generalize S.C D = C at *
  obtain ⟨A', l', hLiftCond, al⟩ := (b1 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := exists_chart_context exceptionRateNNReal h i₃
  obtain ⟨A₃, l₃⟩ := exists_level_subgroup (D' := D) o 1 3
  have := exceptionRateNNReal T D D o 1 C M m 3 w ⟨d, h⟩ p0 t0 is three_pos dvd_rfl ⟨hWCond, fun j f => ⟨hWSpec j f, fun ⟨P, a, b⟩ =>
    EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.homogeneous_congr fl (scaleFactor5.K.homogeneousCoefficients_eval hWEstimate a) b⟩⟩ A₃ l₃
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 hWCond
  obtain ⟨a, hKEqSucc⟩ := Nat.exists_eq_add_one.2 T.kpos
  have a1 := (hKEqSucc.ge.trans ms.1.2.2.2.2.1).trans (g.le_apply_self R)
  rw [hKEqSucc] at this
  obtain ⟨b₀, s, q, -⟩ := this
  have ne := fun x => Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (pointToModel_mem2 (o := o) h x))
  have v₀ : ∀ x, IsPowerProductForm (fun I => T.ev x (b₀ I)) (C.θ 3 (point2 o 1 x)) := fun x => ⟨s x, ((q fun _ => (ne x).choose).2.2 x).1, fun I => ((q I).2.2 x).2⟩
  have fx := fun I γ k => (q I).2.1 γ ((l₃ γ).2 (((is.level2 γ).1 k).imp fun _ => And.imp_left fun s => LinearGroup.roundedWeight_le_scaled t0 s))
  obtain ⟨ξ, hXiSpec⟩ := (noether_normalization2 T m R ms.1).2.1
  obtain ⟨r1, a', a2, f', v'⟩ := PureShimuraBounds2.M.ThetaRatiosAndUnitValues.exists_theta_product_form is (ms.1.2.1.trans (g.le_apply_self R))
  have B' : ScaleAtLeast65536 (F R) := B.1.trans (g.le_apply_self R)
  obtain ⟨c, c0, scaleChain⟩ := hLt2 T m _ (ms.1.up (standardProductBasis (standardProductBasis (g.le_apply_self R)))) _ b₀ ξ _ (standardProductBasis (standardProductBasis hWidthBound)) (standardProductBasis (by simpa using scale2 (j := 0) B' hImageEq a1)) hXiSpec (fun I => ⟨fx I, (q I).1,
    PureShimuraBounds2.M.ThetaRatiosAndUnitValues.bounded_ratio_of_theta_products B' (f := id) (π := o.pr) proj_mem2 (fun y k => ⟨o.sec y, fun u => ((o.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o.sc y k).1⟩) fx
      (fun x => by simp only [add_zero]; exact v₀ x) v' inducedMap ⟨hImageEq, r1, a1, a2, ms.1.2.1.trans (g.le_apply_self R)⟩ ξ I⟩)
    fun x => let ⟨l, n⟩ := ne x; ⟨_, ((v₀ x).discriminant_ne_zero_of_adjoint l).2 n⟩
  obtain ⟨b, dg, vr, scaleChain⟩ : ∃ b : (Fin (a + 1) → Fin (C.r 3)) → T.R, (∀ I, T.extendedDegree (w + 1) (b I) ∧ True) ∧ (∀ x, IsPowerProductForm (fun I => T.ev x (b I)) (C.θ 3 (point2 o 1 x))) ∧
      ∀ I, PureShimuraBounds2.M.SubFamily m (F (F (F R))) (b I) := ⟨fun I => c • b₀ I, fun I => ⟨by simpa [Algebra.smul_def] using degree_mul4 (homogeneous_algebraMap c) (q I).1, trivial⟩,
    fun x => let ⟨s, n, e⟩ := v₀ x; ⟨c * s, mul_ne_zero (fun z => c0 (Subtype.ext z)) n, fun I => (map_smul _ _ _).trans
      ((congrArg (c.1 * ·) (e I)).trans (mul_assoc _ _ _).symm)⟩, fun I => (scaleChain I).up (g.mono ((A_comp_eq_add.trans_le (ack_iterate_mono_index (by omega))).trans (g.le _)))⟩
  simp only [Lattice3.ValuationSeparates, e, Set.mem_setOf_eq]
  refine ⟨fun y k s => (cm y k s).imp fun _ => And.imp_right (·.up (g.hMax2 1)), fun p hp z V lt _ => ?_⟩
  have hSpecialization := sp T m R ms p hp ((g.hMax2 1).trans_lt z) V lt
  have hSpecializationThree := sp T' m₃ _ s₃ p hp ((g.hMax2 2).trans_lt z) V lt
  have un := PureShimuraBounds2.M.ThetaRatiosAndUnitValues.exists_unit_eval_of_no_common_zero (ms.1.up ((g.le_apply_self _).trans ((g.le_apply_self _).trans (g.le_apply_self _)))) scaleChain (fun x => let ⟨l, n⟩ := ne x; ⟨_, ((vr x).discriminant_ne_zero_of_adjoint l).2 n⟩) p hp
    ((((ack_iterate_mono_index (by omega)).trans (g.le _)).trans (g.hMax2 4)).trans_lt z) V lt
  have iso := ((sr T' m₃ _ (s₃.1.up (g.le_apply_self _))).1 m' 1 (s'.1.up (g.le_apply_self _)) hInductionAtOne).2.2.2 p hp ((g.hMax2 3).trans_lt z) V lt
  have nd := al p hp (PureShimuraBounds2.M.large_primes_valid_act g R D.n p0 B.2.1.1 hSizeCond B.1 p hp ((g.hMax2 1).trans_lt z) V lt)
  replace c₃ := c₃ p ⟨V, lt⟩ hSpecializationThree
  have c : fiberTranslationCentralizer o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, thetaChar_of_generated_invariants h p0 t0 is exceptionRateNNReal, hSpecialization, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := pointToModel_surjective h o' (pointToModel_mem2 (o := o) h x)
    rw [exists_scaled_good_iff_chart h p0 t0 is, ← r, ← exists_scaled_good_iff_chart h p0 t0 i', ← c₃.orbit_iff]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨hSpecialization, fun x => (c.orbit_iff x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l hLevelCond => ?_⟩
  · obtain ⟨j, f, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, hFSpec⟩ := c.exists_finite_valuation_conditions invariant_integrality_holds three_pos dvd_rfl (ratio_poly_isChartFunction hP i) (S := D.level2 M) is.level2 (fun _ s => LinearGroup.roundedWeight_le_scaled t0 s)
      ⟨hSpecialization, m.op.1, le_rfl, c.etale_chart_of_tame_assumption ta⟩ r s
    exact ⟨j, f, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, fun x' r t u => ⟨i, hFSpec x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := exists_chart_context exceptionRateNNReal h is
    exact ⟨reduce2 (z p _ hSpecialization) invariant_integrality_holds ta is.level2, fun _ _ => exists_homogeneous_criterion (z p _ hSpecialization)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : correspondsToLevelSet o 1 (affineLineGrading ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := subgroup_le_base_of_level is.level2 (Dvd.intro _ rfl) l
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant⟩ := c.automorphyFactor4 invariant_integrality_holds fr ta p0 t0 is.level2 p1 (Dvd.intro _ rfl) l hLevelCond
  obtain ⟨hFirstCond, hSum, -⟩ := c₃.automorphyFactor4 invariant_integrality_holds fr ta three_pos dvd_rfl i₃.level2 p0 t0 (corresponds_level_zero l') (ta _ _ _ _ hSpecializationThree _ hLiftCond nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => alpha_add_three_le_two_pow_I_two y γ (hSum y γ k (one_le_second_constant _ _ s)).1 s⟩, c.related_iff_scaled_sameValue p1 (t0.mul_right _) invariant_integrality_holds l le hLevelCond, fun i F hFCond x =>
    c.exists_finite_valuation_conditions invariant_integrality_holds (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) hFCond l (fun _ s => LinearGroup.roundedWeight_le_scaled (mul_dvd_mul_right t0 N) s.1)
      ⟨hSpecialization, (c.sub2 p1 l).2.1, le, hLevelCond⟩⟩
  obtain ⟨γ, k, s⟩ := hFirstCond _ _ s
  obtain ⟨γ', k', s⟩ := one_le_I_two _ _ s
  exact ⟨γ' * γ, mul_mem (LinearGroup.roundedWeight_le_scaled t0 k') k, (PrimeFiltrationFamily.arithmeticAction_mul_apply γ' γ y).symm ▸ s⟩

end PureShimura2.FrobeniusNorm.B
