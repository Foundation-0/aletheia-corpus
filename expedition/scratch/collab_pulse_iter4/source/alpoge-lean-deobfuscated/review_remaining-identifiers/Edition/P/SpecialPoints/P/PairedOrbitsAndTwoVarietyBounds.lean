/- Reading edition
Combines linear definability of paired congruence orbits, monotonicity of model bounds and
Ackermann estimates to derive the two variety statement.
-/

import P.SpecialPoints.P.ProjectiveOrbitsAndGraphDenominators

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.G
open PureShimura2 PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace Matrix Set PureShimuraBounds2.U.isDefinedAtLevel PureShimuraBounds2.K
open GrowthBounds (IsCutOutByHomogeneousEquations)
open Siegel2.F (GaloisRelated)
variable {D E : Datum2} {M R R' d δ : ℕ} {K : IntermediateField ℚ ℂ}

theorem paired_orbit_defined_by_linear_forms (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (lv : F.CanonicalHeights2) {S : Scheme2} (N : ExplicitInequalities2 hFirstFamily S) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : IsProductDatum e) (sd : isBoundedDatum D R)
    (isFormula_set_eq : isBoundedDatum E R) (l : logT M R) (c : Countable K.toSubfield) (k : ∀ z, flagWeightsSatisfy (hFirstFamily R) z → z ∈ K) {x y} (z : hJT e x y ∈ E.X)
    (u : IsCutOutByHomogeneousEquations D.X ((S.C D).θ M) K δ (orbitSet (D.level2 M) {x})) (w : IsCutOutByHomogeneousEquations D.X ((S.C D).θ M) K δ (orbitSet (D.level2 M) {y})) :
    IsCutOutByHomogeneousEquations E.X ((S.C E).θ M) K 1 (orbitSet (E.level2 M) {hJT e x y}) := by
  have B := ((S.C E).base M l.1 l.2.1).1
  obtain ⟨α, a1, a2, a3⟩ := coordinate_map_of_bracket_preserving (D := D) (fun i => e (.inl i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := exists_concat_eq e s
    obtain ⟨a', b', rfl⟩ := exists_concat_eq e t
    rw [ad_concat_mulVec h, concat_left_part, concat_left_part, concat_left_part]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := exists_concat_eq e s
    exact (concat_left_part a b).symm ▸ ((concat_mem_domain_iff h a b).1 m).1) sd.1
  obtain ⟨β, hScaledLe, hTagCapacity, hBetaSpec⟩ := coordinate_map_of_bracket_preserving (D := D) (fun i => e (.inr i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := exists_concat_eq e s
    obtain ⟨a', b', rfl⟩ := exists_concat_eq e t
    rw [ad_concat_mulVec h, concat_right_part, concat_right_part, concat_right_part]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := exists_concat_eq e s
    exact (concat_right_part a b).symm ▸ ((concat_mem_domain_iff h a b).1 m).2) sd.1
  refine cutOut_over_subfield_of_stable dq c (orbit_defined_by_linear_equations lv B z) fun σ f p m => ?_
  obtain ⟨γ, g, _, rfl, rfl⟩ := id m
  obtain ⟨p, ⟨-, p1, p2⟩, -, -, hPSpec⟩ := exists_galois_conjugate_pair (N.inducedMap E D α 0 M M R isFormula_set_eq sd l l a1 (fun _ => bounded_polynomial_root_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2)
    (fun t o => f t (k t o)) (arithmeticAction_mem_of_terms lv g z)
  obtain ⟨q, ⟨-, hDefinable, hIsFormula⟩, -, -, hDeltaLe⟩ := exists_galois_conjugate_pair (N.inducedMap E D β 0 M M R isFormula_set_eq sd l l hScaledLe (fun _ => bounded_polynomial_root_of_idempotent sd.1 (mul_zero (0 : ℝ))) hTagCapacity)
    (fun t o => f t (k t o)) (arithmeticAction_mem_of_terms lv g z)
  obtain ⟨η, i, rfl⟩ := (B.sep q hDefinable p p1).1 (projectively_equivalent_trans (projectively_equivalent_symm hIsFormula) p2)
  obtain ⟨γ₁, g1, γ₂, g2, rfl⟩ := (mem_congruence_product_iff h lv l.2.1 γ).1 g
  obtain ⟨η₁, -, η₂, hEta2, rfl⟩ := (mem_congruence_product_iff h lv l.2.1 η).1 i
  obtain ⟨a, b, rfl⟩ := exists_concat_eq e q
  simp only [a3, hBetaSpec, action_pair_concat, concat_left_part, concat_right_part] at p1 hPSpec hDeltaLe
  obtain ⟨s, s1, _, rfl, s2⟩ := mem_of_projective_field_conjugate u f ⟨_, g1, _, rfl, rfl⟩ ((concat_mem_domain_iff h _ _).1 p1).1 hPSpec
  obtain ⟨t, t1, _, rfl, t2⟩ := mem_of_projective_field_conjugate w f ⟨_, g2, _, rfl, rfl⟩ ((concat_mem_domain_iff h _ _).1 hDefinable).2 hDeltaLe
  exact ⟨_, m, ⟨_, (mem_congruence_product_iff h lv l.2.1 _).2 ⟨s, s1, η₂ * t, mul_mem hEta2 t1, rfl⟩, _, rfl, by
    rw [action_pair_concat, action_pair_concat, s2, arithmeticAction_mul_apply, t2]⟩, p2⟩
theorem imported_model_bound_mono2 {n r : ℕ} {L : LieLattice2 n} {J} {θ : Fin r → Frame2 L J → ℂ} {ζ} (h : ImportedModel L J θ M R ζ) (l : R ≤ R') : ImportedModel L J θ M R' ζ :=
  have k : ∀ {κ : Type} {P : MvPolynomial κ ℤ}, SizeAtMost2 R P → SizeAtMost2 R' P := fun p => ⟨p.1.trans l, fun m => (p.2 m).trans (Int.ofNat_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.ne, h.sep, h.alg.imp fun _ a => ⟨a.1, k a.2.1, a.2.2⟩,
    h.eqn.imp fun _ a => a.imp fun _ a => ⟨fun P p => k (a.1 P p), a.2⟩⟩
theorem scale_at_ninety_nine_le_ack_bound {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (h : ∀ R, ScaleAtLeast65536 R → F R ≤ ack 18 R) (s : ℕ) (b : ScaleAtLeast65536 (s + 65536)) : (scaleOfGrowthBound g b).affineLineGrading 99 ≤ ackermannBound2 s := by
  have k : ∀ j, (scaleOfGrowthBound g b).affineLineGrading j ≤ ack 19 (s + 65536 + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((scaleOfGrowthBound g b).succ_of_scale_by_q j).trans_le ((h _ ((scaleOfGrowthBound g b).exists_model_with_given_periods j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
  refine (k 99).trans ((ack_mono_right 19 ?_).trans_eq (ack_succ_succ 19 (s + 8)).symm)
  refine le_trans ?_ ((ack_le_ack (show 3 ≤ 19 by omega) (add_add_one_le_ack 20 (s + 7))).trans_eq (ack_succ_succ 19 (s + 7)).symm)
  have := Nat.lt_two_pow_self (n := s)
  rw [ack_three, show 20 + (s + 7) + 1 + 3 = s + 31 by omega, pow_add]
  omega

theorem two_variety_of_orbit_and_model_bounds (n1 : Siegel2.F.hNPos4) (tensor2 : Siegel2.F.ModelDimensionFormula) (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (algRoot : CharacterizationStatement) (hOrderAux : AutomorphicClosedSetCriterion) (fa : LocalStructureStatement) (fr : AnalyticFrameCoordinates)
    (ho : HolomorphicFunctionAxioms) (al : ThetaAlgebraicityFromTorsion) (fl : boundedPrimitiveElementStatement) (ms : MinimalSubspaceSpanBound) (hInvExt : BoundedDenominator) (mv : G.transferAcrossDomain) {F : ℕ → ℕ} (g1 : StrongGrowth F) (g2 : ∀ R, ScaleAtLeast65536 R → F R ≤ ack 18 R)
    (hFinMod : existsAdmissibleThetaChoice hFirstFamily) (hyPos : approxPoint F) (boxFinset : GeneratorBounds F) (zero_add_shift_eq_mixed_add_zero : PeriodCoordinatesSatisfyDomain F) : importedTwoVarietyStatement := fun n L J M s m scaleChain M0 hNilpotent hGrowth => by
  have g := g1.toMonotoneWithAckermannLowerBound
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (scaleOfGrowthBound g b).affineLineGrading i := fun i => le_self_add.trans ((scaleOfGrowthBound g b).up (Nat.zero_le i))
  have hScaleBound : ∀ i, Small2 L ((scaleOfGrowthBound g b).affineLineGrading i) := fun i => ⟨scaleChain.1.trans (o i), fun a j k => (scaleChain.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', hFirstCond, hSum⟩ := hyPos n L _ b (hScaleBound 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ hFirstCond⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : isBoundedDatum D ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨(scaleOfGrowthBound g b).exists_model_with_given_periods 1, hScaleBound 1, hSum⟩
  obtain ⟨E, e, h, isFormula_set_eq⟩ := exists_bounded_double_domain sd
  replace sd := is_bounded_datum_mono sd ((scaleOfGrowthBound g b).up (j := 2))
  replace isFormula_set_eq := is_bounded_datum_mono isFormula_set_eq (le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 2)
  have l : logT M ((scaleOfGrowthBound g b).affineLineGrading 2) := ⟨M0, hNilpotent, hGrowth.trans (o 2)⟩
  obtain ⟨S, N, hAdmissible⟩ := exists_choice_with_source hFinMod
  obtain ⟨a, a1, r, θ, ζ, z, normExponent, hPeriodSpec⟩ := zero_add_shift_eq_mixed_add_zero D _ M _ sd (hAdmissible D) l
  obtain ⟨c, k, x1, hScaledLe2, hBox⟩ := boxFinset D _ M _ sd (hAdmissible D) l
  obtain ⟨c', k', hOneLeY, y2, hCubeAux⟩ := boxFinset E _ M _ isFormula_set_eq (hAdmissible E) l
  have hUpBound := scale_at_ninety_nine_le_ack_bound g g2 s b
  have up : hFirstFamily ((scaleOfGrowthBound g b).affineLineGrading 2) ≤ (scaleOfGrowthBound g b).affineLineGrading 3 := (g1.hAtZero3 _).trans ((scaleOfGrowthBound g b).succ_of_scale_by_q 2).ge
  refine ⟨r, (mv _ _ J m _ hFirstCond M _ r θ ζ _ (imported_model_bound_mono2 normExponent (((scaleOfGrowthBound g b).succ_of_scale_by_q 2).ge.trans ((scaleOfGrowthBound g b).up.trans hUpBound)))
    fun d K f t p v => ?_).imp fun _ w => ⟨ζ, w⟩⟩
  have := iterate_growth_scale_bound g b
  have : levelPowerOperator (scaleOfGrowthBound g b) a 3 := ⟨a1.trans ((scaleOfGrowthBound g b).succ_of_scale_by_q 2).ge⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (A 1 ((scaleOfGrowthBound g b).affineLineGrading 3)) 4 := ⟨ack_iterate_le g b 3 1 le_rfl⟩
  have hAck9Le : A 9 ((scaleOfGrowthBound g b).affineLineGrading 2) ≤ (scaleOfGrowthBound g b).affineLineGrading 30 := ack_iterate_le g b 2 28 le_rfl
  have d0 := (generated_field_countable_degree_pos f).2
  have y : 3 ≤ ackermannBound2 s * d := le_trans (by decide) ((((scaleOfGrowthBound g b).exists_model_with_given_periods 99).trans hUpBound).trans (Nat.le_mul_of_pos_right _ d0))
  have hOver := fun p (v : Over D.L D.y₀ θ K p) => (hPeriodSpec K t 1 _).1 (model_orbit_defined_over_field lv fa ho normExponent v)
  have mt : ∀ p ∈ D.X, isMinimalLieSpan D.L D.y₀ (D.partner p) p := fun p u => ⟨⟨(L.admissible_minimal_subspace u).2.1, u, (L.admissible_minimal_subspace u).2.2⟩, fun _ w => sInf_le ⟨w.1, w.2.2⟩⟩
  refine ⟨?_, fun U φ i j w => ?_⟩
  · obtain ⟨γ, i, j⟩ := exists_orbit_rep_with_bounded_span n1 tensor2 lv algRoot hOrderAux fr al ms l sd ((S.C D).base M M0 hNilpotent).1 x1 f
      (IntermediateField.adjoin_simple_le_iff.2 t z) (hOver p v)
    replace j := HeightBoundedSubspaces.mono j ((pow_le_slot_degree_two y ((Nat.pow_le_pow_left (Nat.mul_le_mul_right d ((hBox _).trans ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 99).trans hUpBound))) k).trans
      (Nat.pow_le_pow_right (by omega) (hScaledLe2.trans (le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 30)))) hAck9Le).trans
        (Nat.pow_le_pow_right (by omega) ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 99).trans hUpBound)))
    refine ⟨γ, i, {t | matrixCentralizer t ∈ D.partner (act2 γ p) ∧ ∀ i, |t i| ≤ ((ackermannBound2 s * d) ^ ackermannBound2 s : ℕ)}, fun t u i => by exact_mod_cast u.2 i,
      (congrArg (isMinimalLieSpan D.L D.y₀ · _) (le_antisymm (Submodule.span_le.2 (forall_mem_image.2 fun _ => And.left))
        (HeightBoundedSubspaces.indicator2 j fun t u w => Submodule.subset_span ⟨t, ⟨u, w⟩, rfl⟩))).mpr (mt _ (arithmeticAction_mem_of_terms lv i v.1))⟩
  · obtain rfl := i.unique (mt p v.1)
    obtain ⟨K', f1, f2, hKSpec⟩ := extend_field_by_bounded_elements fl ((scaleOfGrowthBound g b).exists_model_with_given_periods 3) f
    have normExponent : ∀ {V}, IsCutOutByHomogeneousEquations D.X ((S.C D).θ M) K (a * 1) V → IsCutOutByHomogeneousEquations D.X ((S.C D).θ M) K' (a * 1) V := fun u =>
      u.imp fun _ u => ⟨fun P q => ⟨(u.1 P q).1, fun m => f2 ((u.1 P q).2 m)⟩, u.2⟩
    have q := (concat_mem_domain_iff h _ _).2 ⟨v.1, w.1⟩
    obtain ⟨γ, i, u⟩ := exists_orbit_rep_with_bounded_span n1 tensor2 lv algRoot hOrderAux fr al ms l isFormula_set_eq ((S.C E).base M M0 hNilpotent).1 hOneLeY f1 (hKSpec _ (bounded_polynomial_root_mono (N.nm E M _ isFormula_set_eq l).ζ up))
      (paired_orbit_defined_by_linear_forms dq lv N h sd isFormula_set_eq l (generated_field_countable_degree_pos f1).1 (fun t o => hKSpec t (bounded_polynomial_root_mono o up)) q (normExponent (hOver p v)) (normExponent (hOver _ w)))
    obtain ⟨α, -, β, -, rfl⟩ := (mem_congruence_product_iff h lv hNilpotent γ).1 i
    refine (den lv map_arithmeticAction2 hInvExt h isFormula_set_eq j q i u).imp fun T t => ⟨t.1, t.2.1.trans ((pow_le_slot_degree_two y (pow_le_slot_degree_two y ((Nat.pow_le_pow_left ?_ k').trans
      (Nat.pow_le_pow_right (by omega) (y2.trans (le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 30)))) hAck9Le) hAck9Le).trans
        (Nat.pow_le_pow_right (by omega) ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 99).trans hUpBound))), t.2.2⟩
    rw [mul_comm d, ← mul_assoc]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul_right _ (hCubeAux 1)).trans ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 99).trans hUpBound))
theorem top (n1 : Siegel2.F.hNPos4) (tensor2 : Siegel2.F.ModelDimensionFormula) (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (algRoot : CharacterizationStatement) (hOrderAux : AutomorphicClosedSetCriterion) (fa : LocalStructureStatement) (fr : AnalyticFrameCoordinates)
    (ho : HolomorphicFunctionAxioms) (al : ThetaAlgebraicityFromTorsion) (fl : boundedPrimitiveElementStatement) : uniformFromCore := fun symplecticMap hParam ms hInvExt mv _ ok =>
  two_variety_of_orbit_and_model_bounds n1 tensor2 dq lv map_arithmeticAction2 algRoot hOrderAux fa fr ho al fl ms hInvExt mv ok.inducedMap.1 ok.inducedMap.2 ok.hFinMod ok.hyPos (boxFinset symplecticMap hParam ok)

end PureShimuraBounds2.G
