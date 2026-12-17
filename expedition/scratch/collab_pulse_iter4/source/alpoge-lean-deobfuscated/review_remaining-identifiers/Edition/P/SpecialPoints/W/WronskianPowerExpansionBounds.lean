/- Reading edition
Derives height domination from homogeneous expansions and combines iterated numerical
bounds with contracting stabilizers to control polynomial representations of Wronskian
powers.
-/

import P.SpecialPoints.T.TwistedWronskianScaledExpansion
import P.SpecialPoints.A.ArithmeticActionHeightTransport
import P.SpecialPoints.W.WronskianMinorNonvanishing
import P.SpecialPoints.L.LinearApproachMonomialReindexing
import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial Filter Topology ModelValuationsAndHeights.K
open W (domainComplexDimension reindexRat)
open Morphism3 (hom)
variable {D : Datum2} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {y₀ : Vec2 D.n ℝ}
  {η : Vec2 D.n ℝ → Fin r → ℂ} {𝒞 : Vec2 D.n ℝ → Prop}
open Morphism3 (growthBound_scale finiteIndex vanishing_of_bounds hb bounded_projective_coords_smul)
open SubdataAndModularForms.J (mem_coeff_space_inf_level grading_rep)
structure PointCountHypotheses : Prop where
  (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (hDistLe6 : ThetaBaseExistence) (it : HasLocalProductExpansion.AlgebraicRelationProperty) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (ja : ModelValuationsAndHeights.existsUnitJacobianMinor)
  (pr : SubdataAndModularForms.QuotientGrowthBound) (id : scaleFactor5.ChartAnalyticityLaws) (dg : HeightDominationExtension) (li : LocalConstancyOfEigenfunction)
variable {F : ℕ → ℕ}
theorem height_dominated_of_expansions (hCubeMul : 3 ∣ M) (h : HasLocalProductExpansion.LaurentPoly D M η w) : Db D w η := ⟨h.1, fun j f a =>
  let ⟨_, p1, p2⟩ := (h.2 j f).1 (homogeneous_of_dvd_level a hCubeMul); (hb p1).imp fun _ c y m => (congrArg norm (p2 y m)).trans_le (c _)⟩
theorem selectCoordinateBlock (g : MonotoneWithAckermannLowerBound F) {R : ℕ} (z : ScaleAtLeast65536 R) : ∃ L : ℕ → ℕ, Monotone L ∧ L 0 = R ∧ (∀ i, L (i + 1) = F (L i)) ∧ (∀ i, ScaleAtLeast65536 (L i)) ∧
    (∀ i k, k ≤ 9 → A k (L i) ≤ L (i + 1)) ∧ ∀ i, L i = F^[i] R :=
  ⟨fun i => F^[i] R, fun _ _ h => ground_iterate_mono_index g h R, rfl, fun i => Function.iterate_succ_apply' F i R, fun i => le_trans z (ground_iterate_mono_index g i.zero_le R),
    fun i _ h => ((ack_iterate_mono_index2 h _).trans (g.le _)).trans_eq (Function.iterate_succ_apply' F i R).symm, fun _ => rfl⟩
theorem budget {e N K : ℕ} (z : ScaleAtLeast65536 Z) (a : e ≤ Z) (b : w ≤ Z) (c : r ≤ Z) (d : N ≤ Z) (k : K ≤ Z) : w * (N.factorial ^ 2 * K) ≤ A 1 Z ∧
    e + 1 + 1 ≤ A 1 Z ∧ (e + 1) * (N * (w * (e + 1) + 1) ^ e + 1) ≤ A 1 Z ∧ w * (e + 1) + 1 ≤ A 1 Z ∧ r ^ (e + 1) ≤ A 1 Z ∧
      (r + r) * (w * N) + (w * K + w * K) ≤ A 1 Z ∧ w * K + (N + r ^ K) ≤ A 1 Z :=
  have : levelPowerOperator (hFrame7 z) e 0 := ⟨a⟩
  have : levelPowerOperator (hFrame7 z) w 0 := ⟨b⟩
  have : levelPowerOperator (hFrame7 z) r 0 := ⟨c⟩
  have : levelPowerOperator (hFrame7 z) N 0 := ⟨d⟩
  have : levelPowerOperator (hFrame7 z) K 0 := ⟨k⟩
  ⟨le_ack_six_of_scale_bound z _, le_ack_six_of_scale_bound z _, le_ack_six_of_scale_bound z _, le_ack_six_of_scale_bound z _, le_ack_six_of_scale_bound z _, le_ack_six_of_scale_bound z _, le_ack_six_of_scale_bound z _⟩
theorem bounded_wronskian_power_expansion (H : PointCountHypotheses) (add7 : BoundedContractingStabilizers (A 20)) (g : MonotoneWithAckermannLowerBound F) : BoundedWronskianPowerExpansion F := fun D R q hs B b M w r η β m l u v hβ => by
  obtain ⟨L, normExponent, hBlockCondition, hSelect5, exists_model_with_given_periods, la, li⟩ := selectCoordinateBlock g (le_trans q.sd.1 b)
  have lb : ∀ i, B ≤ L i := fun i => hBlockCondition.ge.trans (normExponent i.zero_le)
  have sd := fun i => isBoundedDatum_mono3 q.sd (b.trans (lb i))
  have hRightSummandLe := fun i => (le_of_add_le_left l).trans (lb i)
  have r1 := fun i => (le_of_add_le_right l).trans (lb i)
  have e1 : ∀ i, domainComplexDimension D ≤ L i := fun i => ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (sd i).2.1.1
  obtain ⟨cd, c⟩ := ex H.monoElt hβ
  obtain ⟨y₀, c₀⟩ : ∃ y, fiberTranslationCentralizer D (L 2) y := by_contra fun n => one_ne_zero (growthBound_scale H.lv g q b m (Nat.zero_le _) (homogeneousCoefficients_const 1)
    (fun y c => absurd ⟨y, by rwa [hSelect5, hSelect5, hBlockCondition]⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨α, a1, -, hAlphaSpec⟩ := add7 D _ y₀ (sd 2) c₀
  replace a1 : ReducedFourVertexData (L 5) α := rational_matrix_bound_mono a1 (by rw [li 5, li 2]; exact (aLeM g (n := 3) (by omega) _).trans_eq (Function.iterate_add_apply F 3 2 B).symm)
  obtain ⟨δ, h⟩ := height_properties_of_number_field_eq c H.ja hAlphaSpec.1.1 (fun i k => den_dvd_factorial_of_height_bound (a1 i k)) (Nat.factorial_pos _)
  have q0 := mul_pos (Nat.pow_pos (n := 2) (L 5).factorial_pos) (nat_abs_killing_det_pos (D := D))
  have m1 : logT (M * _) (L 6) := ⟨mul_pos m.1 q0, m.2.1.mul_right _, (budget (exists_model_with_given_periods 5) (e1 5) (m.2.2.trans (lb 5)) (r1 5) le_rfl
    ((nat_abs_killing_det_le (sd 4)).trans (la 4 1 (by omega)))).1.trans (la 5 1 (by omega))⟩
  generalize (L 5).factorial ^ 2 * _ = q₀ at h q0 m1
  obtain ⟨_, r', η', ⟨a, rfl⟩, l', u', v'⟩ := hs _ (b.trans (lb 6)) _ w m1 u.2.1 (hRightSummandLe 6)
  rw [← hSelect5] at l'
  have a0 : 0 < a := Nat.pos_of_mul_pos_left u'.2.1
  have a7 : a ≤ L 7 := (Nat.le_mul_of_pos_left a u.2.1).trans (le_of_add_le_left l')
  obtain ⟨-, s1, s2, mulVec_eq_zero_of_det_ne_zero, hBudget6, -⟩ := budget (exists_model_with_given_periods 8) (e1 8) (hRightSummandLe 8) (r1 8) le_rfl le_rfl
  have hLevelStep := la 8 1 (by omega)
  have hVanishOnX : ∀ k ≤ A 1 (L 9), ∀ f, D.IsAutomorphicForm (M * q₀) k f → (∀ y, fiberTranslationCentralizer D (L 11) y → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun k p f a => by
    rw [hSelect5, hSelect5]
    exact growthBound_scale H.lv g q (b.trans (lb 9)) (level_bound_mono2 m1 (normExponent (by omega))) (p.trans ((la 9 1 (by omega)).trans_eq (hSelect5 9))) a
  have im := fun y => theta_tangent_eq_zero_of_proportional (y := y) c H.hDistLe6 m.1 m.2.1 u.2
  have d1 := height_dominated_of_expansions m.2.1 u.2
  have t : ∀ f : Vec2 D.n ℝ → Fin r → ℂ, (∀ i, D.IsAutomorphicForm (M * q₀) w (f · i)) → Db D w f → (∀ y, fiberTranslationCentralizer D (L 11) y → HasBoundedProjectiveCoords (L 13) (f y)) →
      HasScaledHomogeneousExpansion D (flagWeightsSatisfy (L 15)) 1 η' fun y i => f y i ^ a := fun f x y z => (vanishing_of_bounds H.lv H.hDistLe6 H.it H.ho (𝒞 := fiberTranslationCentralizer D (L 11)) m1.1 (exists_model_with_given_periods 14)
    ⟨(le_of_add_le_right l').trans (normExponent (by omega)), le_trans (by decide) (exists_model_with_given_periods 14), (Fintype.card_fin r).trans_le (r1 14)⟩ u'.2
    (fun i => by rw [mul_one, mul_comm w]; exact homogeneous_pow3 (x i) a) (by rw [mul_one]; exact heightDominated_pow y a0)
    (fun k p => hVanishOnX k ((p.trans (by rw [mul_one]; exact Nat.le_add_left _ _)).trans
      (budget (exists_model_with_given_periods 9) (e1 9) (hRightSummandLe 9) (r1 9) le_rfl (a7.trans (normExponent (by omega)))).2.2.2.2.2.1))
    fun x p => ⟨p.1.1, (v' _ (normExponent (by omega)) x p).mono ((hSelect5 11).ge.trans (normExponent (by omega))),
      (pow_coords_bound (exists_model_with_given_periods 13) (a7.trans (normExponent (by omega))) (z x p)).mono (la 13 1 (by omega))⟩).mono fun _ p => weight_mono4 p (la 14 4 (by omega))
  obtain ⟨k, hkBound, hkSpec⟩ := scaled_coordinate_bound (exists_model_with_given_periods 15) a0 ⟨a7.trans (normExponent (by omega)), (le_of_add_le_right l').trans (normExponent (by omega))⟩
    (t η (fun i => homogeneous_of_dvd_level (homogeneous_coefficients_coord u.2 i) (dvd_mul_right _ _)) d1 fun y p => (v _ (lb 11) y p).mono ((hSelect5 11).ge.trans (normExponent (by omega))))
    (t (fun y i => δ y ^ w * η (reindexRat α y) i) (fun i => h.coordForm M w _ (homogeneous_coefficients_coord u.2 i)) (heightDominated_twisted_pullback c H.ja hAlphaSpec.1.1 h u.2.1 (fun i => (homogeneous_coefficients_coord u.2 i).1.1) im
      fun M j f p a => (H.dg D w _ η d1).2 _ _ j f (grading_rep H.lv p) (mem_coeff_space_inf_level a)) fun y p => bounded_projective_coords_smul ((v _ (lb 12) _ ((fiber_translation_bound_after_action H.overflow_le_bucket_capacity H.map_arithmeticAction2 H.frameworkInput (sd 11)
        hAlphaSpec.1.1 (rational_matrix_bound_mono a1 (normExponent (by omega))) p).mono (la 11 1 (by omega)))).mono (hSelect5 12).ge) (pow_ne_zero w (h.ne.1 y p.1.1).1))
  obtain ⟨I₀, n₀⟩ := im y₀ c₀.1.1
  have hLevelUpper := hLevelStep.trans (normExponent (show 9 ≤ 16 by omega))
  refine (hasScaledHomogeneousExpansion_pow (𝒞 := fiberTranslationCentralizer D (L 11)) (Δ := L 8) c H.id H.pr (exists_model_with_given_periods 16) m.1 m.2.1 u.2 h q0 hkBound (c₀.mono (normExponent (by omega))) hAlphaSpec.2.2.1
    (fun f a => H.li D α f a y₀ c₀.1.1 hAlphaSpec) I₀ n₀ rfl rfl ⟨s1.trans hLevelUpper, s2.trans hLevelUpper, hRightSummandLe 16⟩ ⟨r1 16, mulVec_eq_zero_of_det_ne_zero.trans hLevelUpper, hBudget6.trans hLevelUpper⟩
    (fun k n f x y => hSelect5 7 ▸ q.dim _ (b.trans (lb 7)) _ k n f (subgroup_bound_mono (grading_rep H.lv m1.1) ((finiteIndex g (sd 6) m1).trans (hSelect5 6).ge)) (fun i => mem_coeff_space_inf_level (x i)) y)
    (fun k p => hVanishOnX k (p.trans (budget (exists_model_with_given_periods 9) (e1 9) (hRightSummandLe 9) (r1 9) (s2.trans hLevelStep) (mulVec_eq_zero_of_det_ne_zero.trans hLevelStep)).2.2.2.2.2.1)) fun y p => ⟨p.1.1,
      (hkSpec y p.1.1 ((v' _ (normExponent (by omega)) y p).mono ((hSelect5 11).ge.trans (normExponent (by omega))))).imp fun _ x =>
        ⟨x.1, fun i => weight_mono4 (x.2.1 i) (la 15 3 (by omega)), fun i => weight_mono4 (x.2.2 i) (la 15 3 (by omega))⟩⟩).mono fun _ p => weight_mono4 p ?_
  exact ((ack_iterate_comp 2 9 _).ge.trans ((ack_monotone 2 (la 16 9 le_rfl)).trans (la 17 2 (by omega)))).trans ((normExponent (show 18 ≤ 99 by omega)).trans_eq (li 99))
theorem normalized_theta_from_faithful (hDistLe6 : ThetaBaseExistence) (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (pr : SubdataAndModularForms.QuotientGrowthBound) (channelSide : SingletonBaseCriterion) (g : MonotoneWithAckermannLowerBound F) (wr : BoundedWronskianPowerExpansion F) : NormalizedThetaFromFaithful F := fun D R q hs B b M m lv m0 powerFourBound => by
  obtain ⟨w, r, η, hWitnessCondition, l, u, v⟩ := hs B b M m lv m0 powerFourBound
  obtain ⟨β, hβ⟩ := (monoElt D).1
  obtain ⟨cd, c⟩ := ex monoElt hβ
  have hBLe := le_apply_of_ground_relation g B
  obtain ⟨t, Q, t0, e⟩ := wr D R q hs _ (b.trans hBLe) M w r η β (level_bound_mono2 lv hBLe) l u (v.mono le_rfl hBLe) hβ
  obtain ⟨n, n1, ι, s, θ, s0, bs, hθ⟩ := exists_normalized_monomial_reindex channelSide lv.1 lv.2.1 u.2 (Nat.succ_pos _) (Q := Q) (fun I => ⟨(e I).1, fun s =>
    linear_approach_const_mul_pow (pr D M w r η β I lv.1 lv.2.1 (homogeneous_coefficients_coord u.2) hβ).2.1 (s * t⁻¹) fun y p => by
      rw [show W.directionalJetDet D β _ y ^ w = _ from (e I).2.2 y p, mul_assoc, inv_mul_cancel_left₀ t0]⟩) fun y p =>
    (theta_tangent_eq_zero_of_proportional c hDistLe6 lv.1 lv.2.1 u.2 p).imp fun I x => right_ne_zero_of_mul (((e I).2.2 y p).symm.trans_ne (pow_ne_zero w x))
  have z : ScaleAtLeast65536 (F B) := le_trans (le_trans q.sd.1 b) hBLe
  have e1 : domainComplexDimension D ≤ F B := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (isBoundedDatum_mono3 q.sd (b.trans hBLe)).2.1.1
  obtain ⟨-, -, -, mulVec_eq_zero_of_det_ne_zero, hBudget6, -⟩ := budget z e1 (le_of_add_le_left l) (le_of_add_le_right l) le_rfl le_rfl
  have a1 := ThetaCoordinateBounds.le_ack_iterate2 1 (F B)
  have nn : ∀ x, F^[102] x ≤ hxPolar (hxPolar F) x := fun x => (ground_iterate_mono_index g (by norm_num) x).trans_eq (congrFun (iterNinetyNine_iterate F 2) x).symm
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at n1
  refine ⟨_, n, θ, hWitnessCondition.mul_right _, ((Nat.add_le_add_left n1 _).trans (budget (le_trans z a1) (e1.trans a1) ((le_of_add_le_left l).trans a1)
    ((le_of_add_le_right l).trans a1) hBudget6 mulVec_eq_zero_of_det_ne_zero).2.2.2.2.2.2).trans (((ack_iterate_comp 1 1 _).trans_le ((ack_iterate_mono_index2 (by omega) _).trans (g.le _))).trans
      ((ground_iterate_mono_index g (j := 2) (by omega) B).trans (nn B))), bs, fun B' b' y p => ⟨bs.1.1.elim fun _ x => x.1.model.ne y p.1.1, ?_⟩⟩
  obtain ⟨L, normExponent, -, hSelect5, exists_model_with_given_periods, la, li⟩ := selectCoordinateBlock g (le_trans (le_trans q.sd.1 b) b')
  obtain ⟨-, σ, hSigmaCondition, σ1⟩ := v B' b' y p
  have hFBLeLevel : F B ≤ L 1 := (g.mono b').trans_eq (li 1).symm
  have hLevelBound := (mulVec_eq_zero_of_det_ne_zero.trans ((ack_monotone 1 hFBLeLevel).trans (la 1 1 (by omega)))).trans (normExponent (show 2 ≤ 100 by omega))
  have r1 := fun i (x : 1 ≤ i) => (Fintype.card_fin r).trans_le (((le_of_add_le_right l).trans hFBLeLevel).trans (normExponent x))
  have : ∀ a : _ ⊕ (Fin (w * (domainComplexDimension D + 1) + 1) → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous (w * (domainComplexDimension D + 1) + 1) ∧
      productCoeff (L 101) (a.elim Q fun I => ∏ l, X (I l)) := Sum.rec (fun I => ⟨(e I).1, (e I).1.totalDegree_le.trans (hLevelBound.trans (normExponent (by omega))),
    fun μ => weight_mono4 ((e I).2.1 μ) (((ground_iterate_monotone g 100 b').trans_eq (li 100).symm).trans (normExponent (by omega)))⟩) fun I => ⟨isHomogeneous_prod_X3 I, AlgebraicHeight.permutation_expansion_mono
        (AlgebraicHeight.boundedPoly_prod (r1 100 (by omega)) (by simpa using hLevelBound) fun l _ => AlgebraicHeight.poly_bound_X (le_trans (by decide) (exists_model_with_given_periods 100)) _)
          ((((hFrame7 (exists_model_with_given_periods 100)).intStep 0 8).trans (double_ack_level_le_ack_six _ 1)).trans (la 100 1 (by omega)))⟩
  refine ⟨σ ^ (w * (domainComplexDimension D + 1) + 1) * s⁻¹, mul_ne_zero (pow_ne_zero _ hSigmaCondition) (inv_ne_zero s0), fun i => ?_⟩
  rw [hθ, mul_assoc, inv_mul_cancel_left₀ s0, ← hom (this _).1]
  exact weight_mono4 (height_bound_eval (exists_model_with_given_periods 101) (r1 101 (by omega)) (this _).2 fun i => weight_mono4 (σ1 i) ((li 1).ge.trans (normExponent (by omega))))
    (((la 101 1 (by omega)).trans_eq (li 102)).trans (nn B'))
end PureShimuraBounds2.ThetaCoordinateBounds.WronskianPowerBounds
