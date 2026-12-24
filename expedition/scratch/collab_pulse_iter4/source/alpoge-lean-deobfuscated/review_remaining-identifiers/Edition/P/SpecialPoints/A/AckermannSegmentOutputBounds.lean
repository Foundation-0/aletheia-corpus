/- Reading edition
Constructs a shifted Ackermann growth function, verifies the required counting hypotheses,
and bounds the resulting segment outputs by the eighth Ackermann level.
-/

import P.SpecialSubvarieties.F.FinitenessBranchBridge
import P.SpecialPoints.F.FiniteFiberCoordinateBounds
import P.SpecialPoints.F.FiniteDegreeReductionAssembly
import P.PureShimura.D.DeltaBoundFromSubgroupCounting
import P.SpecialPoints.A.AckermannIterationScaleCalculus

set_option autoImplicit false
set_option exponentiation.threshold 999
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2 PureShimura2.LatticeModel PureShimura2.TangentSymplecticCorrespondence PureShimuraBounds2.Y FinitenessBranchBridge
@[reducible] def projectiveNumerator (R₀ : ℕ) : TenVarPoly where
  F x := ack 6 (x + R₀)
  mono _ _ h := ack_mono_right 6 (Nat.add_le_add_right h _)
  le x := ack_mono_right 6 (x.le_add_right _)
  local_chart_of_integral_point a := ⟨(PureShimuraBounds2.C.RankPresentation · a), BoundedMatrixModels.rank_presentation_mono⟩
  hxBound3 D := .of_dist_le2 fun R => SubdataAndModularForms.hasBoundedRepresentationData D → ∃ c ≤ R, restrictedStabilizerWitness D c
  lc S D := .of_dist_le2 (Support2 S D)
  hModLoc _ _ _ := fun ⟨_, l, h⟩ => ⟨let ⟨_, _, h, _⟩ := h.env; h.2.1.trans l, height_bound_mono2 h.seq2 l⟩
variable {R₀ R : ℕ}
theorem matchesActivity (j : ℕ) (h : R₀ ≤ R) : A j R₀ ≤ A j R := (ack_mono_right 6 : Monotone (ack 6)).iterate j h
theorem top {P : ℕ → Prop} (h : ∃ c ≤ R₀, P c) : letI := projectiveNumerator R₀; ExponentVector .top (affineLineGrading 1) Condition P :=
  letI := projectiveNumerator R₀
  let ⟨c, a, b⟩ := h
  .intro c (b := ⟨fun R _ => (a.trans ((R₀.le_add_left R).trans (lt_ack_right 6 _).le)).trans (monotone_A (j := 1) (by decide) le_rfl)⟩) b
theorem hyperUltrafilter (o : Hypotheses) (a : Setup6.absoluteConstsBounded R₀) : @PointCountHypotheses (projectiveNumerator R₀) :=
  letI := projectiveNumerator R₀
  { env := fun S D s => by
      obtain ⟨⟨g, c, ζ⟩, u, h⟩ := (stageChoice (S := (paddedTensor S D).conj2 (Condition D)) (k := affineLineGrading 1) (F := fun x => (Condition x.1).conj2 ((Condition x.2.1).conj2 (Condition x.2.2)))
        (P := fun x : DominatesLogIterates D (S.C D) × ℕ × ℂ => IsAlgebraic ℚ x.2.2 ∧ ∀ (p : ℕ) [Fact p.Prime] (v : Transfer4.RulePiece p), x.2.1 < p → PadicFrobeniusLift.tailComplementSum v →
          v.σ x.2.2 = x.2.2 → ∃ e : Environment D (S.C D) p, e.v = v ∧ e.toDominatesLogIterates = x.1) 0 (let ⟨g, c, ζ, h⟩ := bridge_filtration_refined o S D s; ⟨(g, c, ζ), h⟩)
        fun R _ ⟨⟨R', l, i⟩, _⟩ => let ⟨g, ζ, u, v, w⟩ := i.env; let u := BoundedMatrixModels.monomial_dominance_mono u l
          ⟨(g, R', ζ), ⟨⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, fun a => u.2.2.2.2.2.2 _ a.2⟩, l, height_bound_mono2 v l⟩, BoundedMatrixModels.is_algebraic_rat_of_height_bound v, w⟩).ex
      exact .intro g (b := ⟨fun R s => (u.le R s).1⟩) (.intro c (b := ⟨fun R s => (u.le R s).2.1⟩) (.intro ζ (b := ⟨fun R s => (u.le R s).2.2⟩) h))
    joint_consequence_of_inputs := fun S D c => bracket2 0 (double_cover_small_boundary o S D c) fun _ _ ⟨⟨_, l, i⟩, _⟩ => (i.reduction_lemma c).1.imp fun _ h => ⟨h.1.trans l, h.2⟩
    uniform_bound_of_inputs := fun D c => bracket2 0 (uniform_restricted_stabilizer o D c) fun _ _ ⟨_, _, l, i⟩ => (i c).imp fun _ h => ⟨h.1.trans l, h.2⟩
    ch := top a.2.1
    hd := top a.2.2
    embedding6 := fun D C s K N g d J f => bracket2 7 (lift_coeff_height_bound o D C s K N g d J f) fun R b ⟨c, t, u, v, w⟩ =>
      ⟨_, le_rfl, embedding6 (PolynomialValueDescent.periodPoints2 PureShimuraBounds2.K.everyAtom.complex_fiber_witnesses) D C s K N g R f b c t d J u v w⟩
    gen := fun {D C} s {K N} g f ζ z => pair_bound_of_step 5 (Db.gen (finiteness_top_orbit_consequence o) g z) fun R b ⟨c, t, u, v⟩ =>
      let ⟨n, l, h⟩ := PolynomialValueDescent.gen PureShimuraBounds2.K.everyAtom.affineHeight2 (PolynomialValueDescent.periodPoints2 PureShimuraBounds2.K.everyAtom.complex_fiber_witnesses) D C s K N g R f b c t ζ u v; ⟨n, Setup6.standardProductBasis l, _, le_rfl, h⟩
    hb := fun S D s t => bracket2 30 (lattice_model_bound o S D s t) fun _ _ ⟨⟨R, l, i⟩, _⟩ => (hOneLe12 (base_frame_input o) (projective_theta_image_invariance2 o) (aux_generator_special_linear o)
      (model_valuation_lower_bound o) (bridge_domain_step_input o) (rank_embeddings_from_sampling o) (norm_form_degree_bound o) S D R s t i).imp fun _ h => ⟨h.1.trans (matchesActivity _ l), h.2⟩
    cn := Reduction16.small_point_gap_and_counting3
    hbMem := Reduction16.reduction_from_subgroup_counting (estimates_upper_branch o) (bridge_orbit_aux_input o) (aux_final_consequence o) (Reduction16.reduction_from_matrix_bound (gamma_orbit_input o))
    ce := Reduction16.deltaBound_from_counting (estimates_upper_branch o) (bridge_orbit_aux_input o) }
theorem ground_iterate_mono_count {h : ℕ} (b : ScaleAtLeast65536 R) (e : h ≤ 99 := by decide) : letI := projectiveNumerator R; PortIndex (affineLineGrading h) R ≤ ack 8 R := by
  letI := projectiveNumerator R
  have t : ∀ x, 2 ^ (x + 2) ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add, pow_add]; omega
  have a : ∀ k, PortIndex k R ≤ A (2 * k) R := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k i =>
      have := le_ack_iterate2 k R
      have := @Nat.lt_two_pow_self (PortIndex k R)
      rw [PortIndex, Function.iterate_succ_apply', mul_add, Setup6.A_succ_eq, Setup6.A_succ_eq]
      exact ack_mono_right 6 (le_trans (by rw [pow_add]; unfold PortIndex at *; omega) ((t _).trans (ack_le_ack (by decide) i)))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((by decide : 1 ≤ 65536).trans b)
  have c : affineLineGrading h ≤ 2 ^ (r - 1) := ((Nat.pow_le_pow_left (show Nat.pow 10 100 ≤ 2 ^ 400 by decide) h).trans_eq (pow_mul 2 400 h).symm).trans
    (Nat.pow_le_pow_right two_pos (by unfold ScaleAtLeast65536 at b; omega))
  have d := @Nat.lt_two_pow_self r
  have f : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (r.sub_le 1)
  rw [ack_succ_succ 7]
  exact (a _).trans ((J.ack_iterate_le_next_level 6 _ _).trans (ack_mono_right 7 (le_trans (by rw [pow_add]; omega) ((t r).trans (ack_mono_left r (by decide))))))
theorem exit : BoundedReductionWitnessesFromFrobenius := fun w S D R r₀ _ s i r2 l => by
  letI := projectiveNumerator R
  have o : Hypotheses := ⟨w.zeroFreeRegion, w.ch⟩
  haveI := hyperUltrafilter o i.abs
  have x : ((paddedTensor S D).conj2 ((Condition D).conj2 (Condition r₀))).p R :=
    ⟨⟨R, le_rfl, i⟩, ⟨⟨R, le_rfl, let ⟨_, _, h, _⟩ := i.env; h.1⟩, R, le_rfl, fun c => (i.reduction_lemma c).2.1⟩, l⟩
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨c, h⟩ := (uniform_generators_for_scheme o S D s r₀ r2).to_combined_input
    obtain ⟨c', a, h⟩ := h.outputMatrix x
    obtain ⟨ζ, b, h⟩ := h.outputMatrix x
    exact ⟨c, c', a.trans (ground_iterate_mono_count i.abs.1), ζ, height_bound_mono2 b (ground_iterate_mono_count i.abs.1), h⟩
  · obtain ⟨c, h⟩ := (finiteness_branch_for_scheme o S (uniform_dedekind_zeta_zero_free_region o) D s t r₀ r2).to_combined_input
    obtain ⟨c', a, h⟩ := h.outputMatrix x
    exact ⟨c, c', a.trans (ground_iterate_mono_count i.abs.1), h⟩
end PureShimuraBounds2.QuantitativeReduction
