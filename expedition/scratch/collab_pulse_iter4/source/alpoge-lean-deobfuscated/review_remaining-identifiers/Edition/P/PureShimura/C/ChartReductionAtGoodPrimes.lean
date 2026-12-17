/- Reading edition
Proves that theta charts behave well at almost all primes, giving integral homogeneous
expansions, lifts of chart points, unit-detecting forms, and level compatibility, then
assembles these into a model chart reduction bridge.
-/

import P.PureShimura.T.ThetaChartContextAndLevelRelations
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusNorm.B
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel MvPolynomial PureShimura2.isBoundedMeasurable2
open PureShimura2.DerivationTools (aeval_mul_const_of_homogeneous)
open PureShimura2.AsympMonotone.T (valuation_eq_one_iff6)
open normProduct (IsBoundedIsogeny translateWitt queryKey ratMatrixToComplex Place2 LocalAlgebraicChart inSomeLocalChart Control SubFamily affineLineGrading)
variable {T : AuxiliaryBounds} {D D' : Datum2} {o : TorsionExponents T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.ThetaFamilyData} {m : T.termModel} {x x' : T.X}
  {d M N a j p w : ℕ} {A : Subgroup T.G} {v : Place2 p} {i : Fin (C.r 3)} {y y' : Vec2 D'.n ℝ} {F : Vec2 D'.n ℝ → ℂ} {V : ValuationSubring ℂ}

theorem exists_unit_generator_almost_all_primes {ι : Type} [Fintype ι] (b : ι → T.R) (fx : ∀ I, b I ∈ T.fixedPoints m.Γ) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    ForAlmostAllPrimes fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.CoordinateFamily V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose N hN using fun c : m.χ => m.radius2 m.op.1 _ (Set.range_subset_iff.2 fx) (IsTrivialOn _).one_mem
    (fun x q => let ⟨I, z⟩ := n x; absurd (q _ ⟨I, rfl⟩) z) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine large_primes_mono_imp (large_primes_and_max (large_primes_forall_index fun I => large_primes_mem_of_invariant m (fx I)) (large_primes_forall_index fun c => large_primes_forall_index fun I => large_primes_isIntegral m (a c I))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => by_contra fun q => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x)] at this
  have s := fun I => m.mem_of_isIntegral (T.ev x : T.R →+* ℂ) V (m.ev_mem_of_coords_mem z) (j ⟨c, k⟩ I)
  exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => by_contra fun r => q ⟨I, (valuation_eq_one_of_mul3 (s I) (m.ev_mem_of_coords_mem z _ (i I))
    ((valuation_eq_one_iff6 V (mul_mem (s I) (m.ev_mem_of_coords_mem z _ (i I)))).2 r)).2⟩).ne this
theorem good_reduction_almost_all_primes (sp : ReductionDenominatorBound) (m : T.termModel) : ForAlmostAllPrimes fun p V => ModPFrobenius.TaggedIndex m V p :=
  let ⟨K, π, s, d, k⟩ := sp T m; large_primes_mono_imp (k K le_rfl d.1).2 fun _ _ hp _ g => ⟨hp, K, π, s, d, g⟩
theorem exists_integral_homogeneous_poly {f} (k : f ∈ m.A V ⊤) (dg : T.extendedDegree j f) :
    ∃ P : MvPolynomial m.κ V, P.IsHomogeneous j ∧ ∀ x, T.ev x f = aeval (fun i => T.ev x (m.z i)) P := by
  classical
  obtain ⟨P, e⟩ := m.aLeM (S := (aeval (R := V) fun i x => T.ev x (m.z i)).range.toSubring.comap (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))
    (fun c q => ⟨.C ⟨c, q⟩, (aeval_C _ _).trans (_root_.funext fun x => ((T.ev x).commutes c).symm)⟩) (fun i => ⟨X i, aeval_X _ _⟩) k
  have q : ∀ x c (r : V), aeval (fun i => T.ev x (m.z i)) (monomial c r) = r * T.ev x (m.generatorMonomial c) := fun x c r => by
    simp [aeval_monomial, termModel.generatorMonomial, Finsupp.prod]
  refine ⟨_, homogeneousComponent_isHomogeneous j P, fun x => (eval_eq_sum_homogeneous_coeff (a := fun c : P.support => (P.coeff c).1) (b := fun c => m.generatorMonomial c) dg
    (fun x => ?_) x).trans ?_⟩
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x (m.generatorMonomial c)]
    simp only [← q, ← map_sum, ← P.as_sum]
    exact (congrFun e x).symm.trans (aeval_apply_pointwise _ P x)
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x ((T.indicatorWeight (m.generatorMonomial c)).coeff j), homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [torusCoaction_homogeneous (m.monomial_homogeneous c), Polynomial.coeff_monomial, q]
    split_ifs <;> simp
theorem ratio_poly_isChartFunction {h : MvPolynomial _ v.V} (k : h.IsHomogeneous j) (i) : Control v C 3 i fun y => aeval (fun j => C.θ 3 y j / C.θ 3 y i) h :=
  ⟨fun y q => (aeval_algebraMap_apply ℂ (fun l => (⟨_, q.2.2.1 l⟩ : v.V)) h).symm.subst (motive := (· ∈ v.V)) (Subtype.prop _),
    fun y _ n => ⟨j, _, X i ^ j, k.map (algebraMap _ ℂ), isHomogeneous_X_pow i j, by simp [n], fun y _ n => by
      simp only [map_pow, eval_X, ← aeval_mul_const_of_homogeneous k, div_mul_cancel₀ _ n, eval_map, ← aeval_def]⟩⟩
namespace fiberTranslationCentralizer
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : fiberTranslationCentralizer o α C m v w b) (invariant_integrality_holds : invariantIntegralityAtPrimes)
include c
theorem etale_chart_of_tame_assumption (ta : KummerInertiaRootGeneration) : m.EtaleIdentityChart v.V m.Γ := ta T m _ p c.hRelation3 _ ⟨m.op.1, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩
  (by rw [Subgroup.relIndex_self]; exact c.hRelation3.1.not_dvd_one)
theorem exists_lifts_of_related (q : SubFamily v C N j y y') : ∃ x x', point2 o α x = y ∧ point2 o α x' = y' :=
  let ⟨_, s, t, _⟩ := q; let ⟨x, e, _⟩ := c.exists_preimage_point s; let ⟨x', e', _⟩ := c.exists_preimage_point t; ⟨x, x', e, e'⟩
include invariant_integrality_holds
theorem exists_finite_valuation_conditions (p0 : 0 < N) (t0 : 3 ∣ N) (rowSchedule : Control v C N i F) {S} (l : correspondsToLevelSet o α S A) (s : ∀ γ ∈ S, γ ∈ D'.level2 N) (e : logT m v.V p A)
    (k : m.CoordinateFamily v.V x) (q : LocalAlgebraicChart v C i (point2 o α x) ∧ v.V.valuation (F (point2 o α x)) = 1) : ∃ j, ∃ f ∈ m.B v.V A, T.extendedDegree j f ∧
      v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.CoordinateFamily v.V x' → m.CoordinatesIn AlgNumbers x' → v.V.valuation (T.ev x' f) = 1 →
        LocalAlgebraicChart v C i (point2 o α x') ∧ v.V.valuation (F (point2 o α x')) = 1 :=
  let ⟨j, f, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux⟩ := exists_unit_form_for_function invariant_integrality_holds e (c.hasGraphSizeBound_of_invariant p0 t0 rowSchedule l fun γ r _ => chart_function_invariant p0 t0 rowSchedule (s γ r)) k (c.diagonal_generator_unit k q.1) q.2
  ⟨j, f, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, fun x' r t u => (scaled_second_constant_le_aux x' r t u).imp_left (c.chart_of_diagonal_generator_unit r)⟩
theorem automorphyFactor4 (fr : explicitStabilizerConstants) (ta : KummerInertiaRootGeneration) (p1 : 0 < M) (t1 : 3 ∣ M) (l₀ : GradingRep o α M m.Γ) (p0 : 0 < N) (t : M ∣ N)
    (l : correspondsToLevelSet o α (affineLineGrading v D' N j) A) (intervalProjection2 : m.EtaleIdentityChart v.V A) : (∀ y y', SubFamily v C M 0 y y' → ∃ γ ∈ D'.level2 M, SubFamily v C N j (act2 γ y) y') ∧
      (∀ y, ∀ γ ∈ D'.level2 M, SubFamily v C N j (act2 γ y) y → γ ∈ affineLineGrading v D' N j) ∧ ∀ y y', SubFamily v C N j y y' → SubFamily v C M 0 y y' := by
  have le := subgroup_le_base_of_level l₀ t l
  have s0 := c.related_iff_scaled_sameValue p1 t1 invariant_integrality_holds (corresponds_level_zero l₀) le_rfl (c.etale_chart_of_tame_assumption ta)
  have s1 := c.related_iff_scaled_sameValue p0 (t1.trans t) invariant_integrality_holds l le intervalProjection2
  have op := (c.sub2 p0 l).2.1
  refine ⟨fun y y' q => ?_, fun y γ k q => ?_, fun y y' q => ?_⟩
  · obtain ⟨x, x', rfl, rfl⟩ := c.exists_lifts_of_related q
    obtain ⟨s, s', k⟩ := (s0 _ _).1 q
    obtain ⟨B, r, u⟩ := m.exists_normal_level_subgroup op
    obtain ⟨g, z, k⟩ := (fr T m _ p c.hRelation3 B).2 u _ _ k
    exact ((l₀ g).1 z).imp fun γ => And.imp_right fun e => pointToModel_equivariant e x ▸ (s1 _ _).2 ⟨s, s', T.stabilizer_proj_eq_of_cond_indep g s x ▸ sameValue_mono r k⟩
  · obtain ⟨-, x, -, rfl⟩ := c.exists_lifts_of_related q
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o k
    obtain ⟨s, s', q⟩ := (s1 _ _).1 (pointToModel_equivariant r x ▸ q)
    have z := (l₀ g).2 ⟨γ, k, r⟩
    obtain ⟨n, u⟩ := exists_unit_coordinate2 q.1
    have one_le_I_two := eval_pair_mem_congruent q (m.A_top_le_B le (m.z_mem2 _ n))
    have u' := valuation_eq_one_of_congruent one_le_I_two u
    have e : (s' * s⁻¹).1 = (T.ev (s • g • x) (m.z n))⁻¹ * T.ev (s' • x) (m.z n) := by
      rw [eq_inv_mul_iff_mul_eq₀ (ne_zero_of_valuation_eq_one4 u), ev_smul_z, ev_smul_z, ev_smul_of_invariant2 (m.z_mem_invariants n) z, mul_right_comm, ← Units.val_mul, mul_comm s', mul_inv_cancel_left]
    have := sameValue_smul q (t := s' * s⁻¹) (t' := 1) (by
      rw [e, Units.val_one, ← inv_mul_cancel₀ (ne_zero_of_valuation_eq_one4 u')]; exact mul_mem (inv_mem_congruent one_le_I_two u) (diag_mem_congruent one_le_I_two.2.1)) (by simp only [e, map_mul, map_inv₀, u, u']; simp)
    rw [mul_smul, inv_smul_smul, one_smul, ← T.stabilizer_proj_eq_of_cond_indep] at this
    obtain ⟨γ', alpha_add_three_le_two_pow_I_two, one_le_second_constant⟩ := (l g).1 ((fr T m _ p c.hRelation3 A).1 op le intervalProjection2 g z _ this)
    exact arith_lift_injective c.hk.choose_spec (one_le_second_constant.symm.trans r) ▸ alpha_add_three_le_two_pow_I_two
  · obtain ⟨x, x', rfl, rfl⟩ := c.exists_lifts_of_related q
    exact (s0 _ _).2 (((s1 _ _).1 q).imp fun _ => Exists.imp fun _ => sameValue_mono le)
end fiberTranslationCentralizer
section
variable {e : m.κ ≃ (Fin (a + 1) → Fin (C.r 3))} (c : fiberTranslationCentralizer o α C m v 0 fun I => m.z (e.symm I))
include c
theorem norm2 (q : LocalAlgebraicChart v C i y) : ∃ x, point2 o α x = y ∧ m.CoordinateFamily v.V x ∧ ∀ I, T.ev x (m.z (e.symm I)) = ∏ l, C.θ 3 y (I l) / C.θ 3 y i := by
  obtain ⟨x, rfl, k⟩ := c.exists_preimage_point q
  have u := c.diagonal_generator_unit k q
  exact ⟨(Units.mk0 _ (ne_zero_of_valuation_eq_one4 u))⁻¹ • x, pointToModel_units_smul _ _, k.eq_one_of_unit (by simp [u]), fun I => by
    rw [ev_smul_z, (c.vr x).eq q.2.1 I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one4 u)]⟩
theorem reduce2 (invariant_integrality_holds : invariantIntegralityAtPrimes) (ta : KummerInertiaRootGeneration) (l : GradingRep o α 3 m.Γ) (y y') : SubFamily v C 3 0 y y' ↔ ∃ i, LocalAlgebraicChart v C i y ∧ LocalAlgebraicChart v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1 := by
  refine ⟨Exists.imp fun i q => ⟨q.1, q.2.1, fun j => ?_⟩, fun ⟨i, q, q', r⟩ => ?_⟩
  · have rowSchedule := ratio_poly_isChartFunction (v := v) (isHomogeneous_X _ j) i
    simpa only [aeval_X] using q.2.2 _ (by rwa [pow_zero, mul_one]) fun γ k _ => chart_function_invariant three_pos dvd_rfl rowSchedule k.1
  obtain ⟨x, s, k, z⟩ := norm2 c q
  obtain ⟨x', s', k', z'⟩ := norm2 c q'
  obtain ⟨-, _, _, _, -, g⟩ := c.hRelation3
  refine s ▸ s' ▸ c.subFamily_of_sameValue three_pos dvd_rfl invariant_integrality_holds (corresponds_level_zero l) le_rfl (c.etale_chart_of_tame_assumption ta) ⟨k, k', fun f t => (m.aLeM (S := (congruentPairs v.V).comap (evalPair2 x x'))
    (fun a u => ?_) (e.symm.surjective.forall.2 fun I => ?_) (g.inv2 (m.mem_integral_iff.1 t).1 (m.mem_integral_iff.1 t).2)).2.2⟩ <;>
      change (T.ev x _, T.ev x' _) ∈ congruentPairs v.V
  · rw [AlgHom.commutes, AlgHom.commutes]; exact diag_mem_congruent u
  · rw [z, z', prod_mk_prod]
    exact prod_mem fun _ _ => ⟨q.2.2.1 _, q'.2.2.1 _, r _⟩
theorem exists_homogeneous_criterion {f} (k : f ∈ m.A v.V ⊤) (dg : T.extendedDegree j f) : ∃ k h, IsHomogeneous h k ∧ ∀ x, m.CoordinateFamily v.V x →
    (normProduct.UniformResiduesBelowDepth v C h (point2 o α x) ↔ v.V.valuation (T.ev x f) = 1) := by
  obtain ⟨P, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := exists_integral_homogeneous_poly k dg
  obtain ⟨Q, hFirstCond, hSum8⟩ := exists_homogeneous_of_product_substitution v.V (one_le_I_two.rename_isHomogeneous (f := e))
  refine ⟨_, Q, hFirstCond, fun x r => ?_⟩
  have := fun i (q : LocalAlgebraicChart v C i (point2 o α x)) => congrArg v.V.valuation (hSum8 (fun l => _ / _) _ _ ((c.vr x).eq q.2.1))
  simp only [aeval_rename, Function.comp_def, e.symm_apply_apply, ← alpha_add_three_le_two_pow_I_two, map_mul, map_pow] at this
  exact ⟨fun ⟨i, q, u⟩ => by rw [this i q, u, c.diagonal_generator_unit r q, one_pow, one_mul], fun u => (c.exists_chart_of_good r).imp fun i q => ⟨q, by
    rw [← u, this i q, c.diagonal_generator_unit r q, one_pow, mul_one]⟩⟩
end
theorem model_chart_reduction_bridge_holds (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : PureShimura2.F.InertiaFiniteness) (exceptionRateNNReal : ModularFormStatement) (invariant_integrality_holds : invariantIntegralityAtPrimes) (hDim10 : ExistsJointDomainModels) (sp : ReductionDenominatorBound) (sr : ModelTransitionBounds) (b1 : ModelProjectionProperties)
    (fr : explicitStabilizerConstants) (ta : KummerInertiaRootGeneration) : Lattice3.ModelChartReductionBridge := by
  intro D C M T o m p0 t0 is
  obtain ⟨d, h⟩ := hkBound5 D
  have e : ∀ x, o.pr x = point2 (D' := D) o 1 x := fun x => (rational_action_one _).symm
  obtain ⟨T', o', q⟩ := hDim10 D 2 (fun _ => D) (fun _ => C) (fun _ => 1) ![3, M] two_pos
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, three_pos, dvd_rfl⟩, ⟨d, h⟩, p0, t0⟩)
  obtain ⟨m₃, i₃⟩ : ∃ m, Is o' 1 C 3 m := q 0
  obtain ⟨m', i'⟩ : ∃ m, Is o' 1 C M m := q 1
  obtain ⟨A', l', hApproximation, -⟩ := (b1 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := exists_chart_context exceptionRateNNReal h i₃
  obtain ⟨A₃, l₃⟩ := exists_level_subgroup (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := thetaChar_of_generated_invariants h p0 t0 is exceptionRateNNReal 3 A₃ three_pos dvd_rfl l₃
  simp only [Lattice3.ValuationSeparates, e, Set.mem_setOf_eq]
  refine ⟨fun y k => exists_preimage_algebraic h p0 t0 is k.1 (LinearGroup.SubmoduleModel.theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C p0 t0 k), large_primes_mono_imp (large_primes_and_max (large_primes_and_max (good_reduction_almost_all_primes sp m) (good_reduction_almost_all_primes sp m₃))
    (large_primes_and_max (exists_unit_generator_almost_all_primes (m := m) b (fun I g k => (dg I).2 g ((l₃ g).2 (((is.level2 g).1 k).imp fun _ => And.imp_left fun s => LinearGroup.roundedWeight_le_scaled t0 s)))
      fun x => let ⟨l, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (pointToModel_mem2 (o := o) h x)); ⟨_, ((vr x).discriminant_ne_zero_of_adjoint l).2 n⟩)
      (large_primes_and_max ((sr T' m₃ m').1 1) (Q := fun p _ => ¬ p ∣ A'.relIndex m₃.Γ) ⟨_, Nat.pos_of_ne_zero (m₃.op.2 _ hApproximation.op), fun _ _ k _ _ => k⟩)))
    fun p V hp _ ⟨⟨hRelation3, hSecondBound⟩, un, iso, nd⟩ lt => ?_⟩
  replace c₃ := c₃ p ⟨V, lt⟩ hSecondBound
  have c : fiberTranslationCentralizer o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, thetaChar_of_generated_invariants h p0 t0 is exceptionRateNNReal, hRelation3, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := pointToModel_surjective h o' (pointToModel_mem2 (o := o) h x)
    rw [exists_scaled_good_iff_chart h p0 t0 is, ← r, ← exists_scaled_good_iff_chart h p0 t0 i', ← c₃.orbit_iff]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨hRelation3, fun x => (c.orbit_iff x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l intervalProjection2 => ?_⟩
  · obtain ⟨j, f, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux⟩ := c.exists_finite_valuation_conditions invariant_integrality_holds three_pos dvd_rfl (ratio_poly_isChartFunction hP i) (S := D.level2 M) is.level2 (fun _ s => LinearGroup.roundedWeight_le_scaled t0 s)
      ⟨hRelation3, m.op.1, le_rfl, c.etale_chart_of_tame_assumption ta⟩ r s
    exact ⟨j, f, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, fun x' r t u => ⟨i, scaled_second_constant_le_aux x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := exists_chart_context exceptionRateNNReal h is
    exact ⟨reduce2 (z p _ hRelation3) invariant_integrality_holds ta is.level2, fun _ _ => exists_homogeneous_criterion (z p _ hRelation3)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : correspondsToLevelSet o 1 (affineLineGrading ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := subgroup_le_base_of_level is.level2 (Dvd.intro _ rfl) l
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant⟩ := c.automorphyFactor4 invariant_integrality_holds fr ta p0 t0 is.level2 p1 (Dvd.intro _ rfl) l intervalProjection2
  obtain ⟨hFirstCond, hSum8, -⟩ := c₃.automorphyFactor4 invariant_integrality_holds fr ta three_pos dvd_rfl i₃.level2 p0 t0 (corresponds_level_zero l') (ta _ _ _ _ hSecondBound _ hApproximation nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => alpha_add_three_le_two_pow_I_two y γ (hSum8 y γ k (one_le_second_constant _ _ s)).1 s⟩, c.related_iff_scaled_sameValue p1 (t0.mul_right _) invariant_integrality_holds l le intervalProjection2, fun i F rowSchedule x =>
    c.exists_finite_valuation_conditions invariant_integrality_holds (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) rowSchedule l (fun _ s => LinearGroup.roundedWeight_le_scaled (mul_dvd_mul_right t0 N) s.1)
      ⟨hRelation3, (c.sub2 p1 l).2.1, le, intervalProjection2⟩⟩
  obtain ⟨γ, k, s⟩ := hFirstCond _ _ s
  obtain ⟨γ', k', s⟩ := one_le_I_two _ _ s
  exact ⟨γ' * γ, mul_mem (LinearGroup.roundedWeight_le_scaled t0 k') k, (PrimeFiltrationFamily.arithmeticAction_mul_apply γ' γ y).symm ▸ s⟩

end PureShimura2.FrobeniusNorm.B
