/- Reading edition
Shows the span of brackets of an admissible subspace remains admissible and idempotent,
tracks arithmetic actions on frames, and combines these to prove reduction and
defining-matrix statements.
-/

import P.SpecialPoints.Z.ZilberPinkReductionStatements
import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.SpecialPoints.K.KillingFormBounds
import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.SpecialPoints.V.VanishingIdealGeneratorBounds
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.SpecialPoints.T.ThetaLevelCountingTransfer
import P.SpecialPoints.B.BoundedEquationsForPeriodModels
import P.PureShimura.I.IntegralSubalgebraEmbedding
import P.PureShimura.C.CompatibleLiftComposition
import P.PureShimura.E.ExponentialOrbitDescriptions

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.Q
open PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.DomainOrbitGeometry PureShimura2.Top.KernelBound Matrix MvPolynomial PureShimuraBounds2.K LatticeExpressionJoinBound
variable {D H : Datum2} {U : RationalSubspace D.n} {y z : Vec2 D.n ℝ} {α : Matrix (Fin D.n) (Fin H.n) ℚ} {R : ℕ}

theorem ad_mul_vec_mem_bracket_span {x x'} (a : x ∈ U) (b : x' ∈ U) : ad D.L ℚ x *ᵥ x' ∈ D.shiftDerivation U := Submodule.subset_span ⟨x, a, x', b, rfl⟩
theorem bracket_span_le_of_sub (h : D.Sub U) : D.shiftDerivation U ≤ U := Submodule.span_le.2 (by rintro _ ⟨x, a, x', b, rfl⟩; exact h x a x' b)
theorem ad_mul_vec_mem_real_bracket_span : ∀ x ∈ project2 U, ∀ x' ∈ project2 U, ad D.L ℝ x *ᵥ x' ∈ project2 (D.shiftDerivation U) := bracket_mem_of_generators fun _ a _ b => cast_mem_realSpan (ad_mul_vec_mem_bracket_span a b)
theorem derived_span_admissible (h : D.IsAdmissibleExtension U y) : D.TorsionMatrixCompatibility (D.shiftDerivation U) y :=
  ⟨h.1, fun _ a _ b => ad_mul_vec_mem_bracket_span (bracket_span_le_of_sub h.2.1 a) (bracket_span_le_of_sub h.2.1 b), fun _ a => ad_mul_vec_mem_real_bracket_span y h.2.2 _ (cast_mem_realSpan (bracket_span_le_of_sub h.2.1 a))⟩
theorem exists_scaled_trace_projection (h : D.IsAdmissibleExtension U y) {x} (a : x ∈ U) : ∃ v ∈ D.shiftDerivation U, ∀ u ∈ U, ad D.L ℚ u *ᵥ x = ad D.L ℚ u *ᵥ v := by
  obtain ⟨v, v1, v2⟩ := exists_killing_orthogonal_projection (D.shiftDerivation U) (fun w => PrimeFiltrationFamily.trace_form_nondegenerate (derived_span_admissible h)) x
  refine ⟨v, v1, fun u b => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (PrimeFiltrationFamily.trace_form_nondegenerate (compatible_of_admissible h)
    (h.2.1 u b _ (sub_mem a (bracket_span_le_of_sub h.2.1 v1))) fun c q => ?_))⟩
  rw [killing_ad_mulVec_left, v2 _ (ad_mul_vec_mem_bracket_span b q), neg_zero]
theorem hInvol (h : D.IsAdmissibleExtension U y) : D.shiftDerivation (D.shiftDerivation U) = D.shiftDerivation U := (bracket_span_le_of_sub (derived_span_admissible h).2.1).antisymm (Submodule.span_le.2 (by
  rintro _ ⟨x, a, x', b, rfl⟩
  obtain ⟨v, v1, v2⟩ := exists_scaled_trace_projection h a
  obtain ⟨w, hwBound, hwEval⟩ := exists_scaled_trace_projection h b
  rw [hwEval x a, ad_mul_vec_antisymm, v2 w (bracket_span_le_of_sub h.2.1 hwBound)]
  exact neg_mem (ad_mul_vec_mem_bracket_span hwBound v1)))
theorem commutant_bound_of_pow_sub (h : D.IsAdmissibleExtension U y) (hq : ∀ x, α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α) (hr : ∀ x, realMatrix α * ad H.L ℝ x = ad D.L ℝ (realMatrix α *ᵥ x) * realMatrix α)
    (e : D.shiftDerivation U = Submodule.map α.mulVecLin ⊤) (z : ad D.L ℝ (y - realMatrix α *ᵥ H.y₀) * realMatrix α = 0) :
    SymplecticGrowth H D α (y - realMatrix α *ᵥ H.y₀) ∧ domain2 D.L D.y₀ U = (realMatrix α *ᵥ · + (y - realMatrix α *ᵥ H.y₀)) '' H.X := by
  have x0 : H.y₀ ∈ H.X := mem_connectedComponentIn H.mem
  have hMemReduceIff : ∀ x, x ∈ project2 (D.shiftDerivation U) ↔ ∃ z, realMatrix α *ᵥ z = x := fun x => by
    rw [e, map_real_span_mem]; exact exists_congr fun z => and_iff_right mem_realSpan_top
  have le : ∀ x, realMatrix α *ᵥ x ∈ project2 U := fun x => realSpan_le_realSpan_iff.2 (bracket_span_le_of_sub h.2.1) ((hMemReduceIff _).2 ⟨x, rfl⟩)
  have k : ∀ Y, realMatrix α *ᵥ NormedSpace.exp (ad H.L ℝ Y) *ᵥ H.y₀ + (y - realMatrix α *ᵥ H.y₀) = NormedSpace.exp (ad D.L ℝ (realMatrix α *ᵥ Y)) *ᵥ y := fun Y => by
    have := intertwine_exp_sub (V := ⊤) (A := ad H.L ℝ Y) (y := H.y₀) (α := realMatrix α) (A' := ad D.L ℝ (realMatrix α *ᵥ Y)) (y' := y) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by
        rw [ad_sub, Matrix.sub_mul, sub_eq_zero, ← hr] at z
        rw [ad_mul_vec_antisymm, ad_mul_vec_antisymm (realMatrix α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec, z])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    rw [← this]; abel
  have mem : ∀ x ∈ H.X, realMatrix α *ᵥ x + (y - realMatrix α *ᵥ H.y₀) ∈ D.X := fun x p => by
    obtain ⟨Y, -, -, rfl⟩ := exists_exp_orbit_rep (V := ⊤) x0 (fun _ _ _ _ => trivial) (fun _ _ => trivial) p trivial
    exact k Y ▸ exp_ad_mem_hermitianDomain _ h.1
  refine ⟨⟨hq, ⟨z, Top.U.shiftDerivation_eq_bot_iff.2 fun φ ψ => ?_⟩, mem⟩, Set.Subset.antisymm (fun x p => ?_)
    (Set.image_subset_iff.2 fun x p => ⟨mem x p, add_mem (le x) (sub_mem h.2.2 (le _))⟩)⟩
  · have m := mem_real_span_iff_rho_add_central.1 (sub_mem h.2.2 (le H.y₀))
    obtain ⟨v, v1, v2⟩ := exists_scaled_trace_projection h (m ψ)
    obtain ⟨w, o⟩ := (hMemReduceIff _).1 (cast_mem_realSpan v1)
    rw [v2 _ (m φ), ← functional_comp_ad_mulVec, ← o, mulVec_mulVec, z, zero_mulVec]
    exact funext fun _ => map_zero φ
  · obtain ⟨Y, a, b, rfl⟩ := exists_exp_orbit_rep h.1 (realSpan_isSub h.2.1) (realSpan_isSub h.2.1 y h.2.2) p.1 (sub_mem p.2 h.2.2)
    obtain ⟨Y, rfl⟩ := (hMemReduceIff Y).1 (neg_mem_iff.1 (isOdd_iff_ad_sq.1 b ▸ ad_mul_vec_mem_real_bracket_span y h.2.2 _ (realSpan_isSub h.2.1 y h.2.2 Y a)))
    exact ⟨_, exp_ad_mem_hermitianDomain Y x0, k Y⟩
theorem ignoreExtra (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (sp : BoundedSymplecticDiagonalization) : LieReductionFromGrowth := fun F g hReduction sub D R U sd u s ⟨y, theta_mem_projective_cone⟩ => by
  have sl := (bounded_datum_iff_lattice_and_point.1 sd).1
  obtain ⟨-, -, u1, -, -, m, φ, p1, p2, hPhiSpec⟩ := (hReduction D R U U sl).2.2.2 u
  have hMemReduceIff : ∀ x, x ∈ project2 U ↔ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x := fun x => by
    rw [eq_map_of_mem_iff hPhiSpec, map_real_span_mem, realCast_intToRat]; exact exists_congr fun z => and_iff_right mem_realSpan_top
  have := everyAtom.real_equivalence_extension.scaleOfGrowthBound g sd.1
  have : DomainSizeBound (scaleOfGrowthBound g sd.1) D 0 := ⟨sd⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) m 0 := ⟨p1.ge.trans (φ.rank_le_height.trans sd.2.1.1)⟩
  have : smallCols ℝ (scaleOfGrowthBound g sd.1) (φ.map (Int.cast : ℤ → ℝ)) 1 := ⟨fun j => height_bound_map (Int.castRingHom ℝ) (p2 j.1 j.2.1)⟩
  obtain ⟨y, ⟨theta_mem_projective_cone, y2⟩, hySpec⟩ := (ValuationMatrixBounds.real_bounded_witness (S := fun x => x ∈ D.X ∧ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x) (large_growth_iterate g sd.1 60)
    (le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) _ 60) (predicate_bound_of_prod_unit (scaleOfGrowthBound g sd.1) 60) ⟨theta_mem_projective_cone.1, (hMemReduceIff y).1 theta_mem_projective_cone.2⟩).1
  have h : D.IsAdmissibleExtension U y := ⟨theta_mem_projective_cone, s, (hMemReduceIff y).2 y2⟩
  replace hySpec : IsIrreducibleClosed (F^[61] R) y := (has_bounded_coords_iff.1 hySpec).mono ((ack_le_ground g _).trans (Function.iterate_succ_apply' F 60 R).ge)
  obtain ⟨H, φ, inj, hom, la, z⟩ := exists_sub_domain_embedding overflow_le_bucket_capacity sp (derived_span_admissible h) (hInvol h)
  have e : D.shiftDerivation U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (eq_map_of_mem_iff la).trans (Submodule.map_top _)
  have hq := lieHom_cast hom ℚ
  rw [← realCast_intToRat] at z
  obtain ⟨H', β, β', ψ, b1, -, -, -, hFirstCostBound, hFirstSizeBound, hFirstBound, hSecondBound, hBBound⟩ := sub D H _ (φ.map Int.cast) y (sl.mono (up g R 0 61)) (HeightLinearAlgebra.growthRate (ker_ratCast_eq_bot inj)) hq
    (e ▸ u1.mono (up g R 1 61)) hySpec z
  rw [← e] at hBBound
  have hom' : ∀ x, ψ.map (Int.cast : ℤ → ℚ) * ad H'.L ℚ x = ad D.L ℚ (ψ.map (Int.cast : ℤ → ℚ) *ᵥ x) * ψ.map (Int.cast : ℤ → ℚ) := fun x => by
    rw [hSecondBound, Matrix.mul_assoc, b1.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]
  have l : ∀ k, k ≤ 38 → F^[k] (F^[61] R) ≤ hxPolar F R := fun k l => (Function.iterate_add_apply F k 61 R).ge.trans (up g R _ 99)
  obtain ⟨s1, s2⟩ := bounded_datum_iff_lattice_and_point.1 hFirstSizeBound
  refine ⟨H', ψ.map Int.cast, _, bounded_datum_mono (l 1 (by omega)) hFirstSizeBound, (hFirstBound.map (Int.castRingHom ℚ)).mono (l 1 (by omega)), has_bounded_coords_iff.2 fun k =>
    AlgebraicHeight.alg_bound_mono (height_bound_sub g (exists_model_with_given_periods g s1.1) (hySpec.mono (up g _ 0 2) k) (vector_height_bound_mul_vec g s1.1 ((Fintype.card_fin _).trans_le s1.2.1)
      ((hFirstBound.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) s2 k)) (l 3 (by omega)), commutant_bound_of_pow_sub h hom' (fun x => ?_) (eq_map_of_mem_iff hBBound) ?_⟩
  · induction (mem_realSpan_top : x ∈ project2 ⊤) using Submodule.span_induction with
    | mem _ h => obtain ⟨x, -, rfl⟩ := h; rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, hom']
    | zero => simp [ad_zero]
    | add x y _ _ a b => rw [ad_add, mulVec_add, ad_add, Matrix.mul_add, Matrix.add_mul, a, b]
    | smul c x _ a => rw [ad_smul, mulVec_smul, ad_smul, Matrix.mul_smul, Matrix.smul_mul, a]
  · rw [hSecondBound, ratMatrixToReal_mul, ← mulVec_mulVec, ← Matrix.mul_assoc, show realMatrix β *ᵥ _ = _ from hFirstCostBound]
    exact (congrArg (· * realMatrix β) z).trans (Matrix.zero_mul _)

theorem arithmetic_action_compat {t : IntGL D.n} (a : IsAut2 D.L D.y₀ t) (h : SymplecticGrowth H D α z) :
    SymplecticGrowth H D (hgZero2 ℚ t * α) (act2 t z) ∧ ∀ x, realMatrix (hgZero2 ℚ t * α) *ᵥ x + act2 t z = act2 t (realMatrix α *ᵥ x + z) := by
  have e : realMatrix (hgZero2 ℚ t) = hgZero2 ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, realMatrix (hgZero2 ℚ t * α) *ᵥ x + act2 t z = act2 t (realMatrix α *ᵥ x + z) := fun x => by
    rw [ratMatrixToReal_mul, e, ← mulVec_mulVec]; exact (mulVec_add _ _ _).symm
  refine ⟨⟨fun x => by rw [Matrix.mul_assoc, h.lie, ← Matrix.mul_assoc, cast_matrix_intertwines_ad a, mulVec_mulVec, Matrix.mul_assoc], ⟨?_, Top.U.shiftDerivation_eq_bot_iff.2 fun φ ψ => ?_⟩,
    fun x u => k x ▸ a.2.le ⟨_, h.mem x u, rfl⟩⟩, k⟩
  · rw [ratMatrixToReal_mul, e, ← Matrix.mul_assoc, show ad D.L ℝ (act2 t z) * hgZero2 ℝ t = _ from (cast_matrix_intertwines_ad a z).symm, Matrix.mul_assoc, h.lieCenter.1, Matrix.mul_zero]
  · rw [show act2 t z = realMatrix (hgZero2 ℚ t) *ᵥ z from e ▸ rfl, functional_comp_realMatrix_mulVec, functional_comp_realMatrix_mulVec, mulVec_mulVec, ← cast_matrix_intertwines_ad a, ← mulVec_mulVec, Top.U.shiftDerivation_eq_bot_iff.1 h.lieCenter.2,
      mulVec_zero]
variable (lv : PureShimura2.F.CanonicalHeights2) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion)
include lv
theorem admissible_of_index {M Γ} (M0 : 0 < M) (u : D.level2 M ≤ Γ) (v : Γ ≤ D.level2 1) : IsArithmeticSubgroup D.L D.y₀ Γ := let ⟨_, T, _, h⟩ := PureShimuraBounds2.F.index (D := D) lv M0
  ⟨fun _ g => HasLocalProductExpansion.isAut_unipotent_real lv (v g), T, T.finite_toSet, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩
include coordForm exists_bezout_on_zero_locus
theorem composeLeft (n1 : Siegel2.F.hNPos4) : HolomorphicCoordinateHeightComparison := fun D M Γ M0 u v S V W o l => by
  obtain ⟨n, -⟩ := exists_bezout_on_zero_locus D Γ (admissible_of_index lv M0 u v)
  obtain ⟨-, -, -, hFirstEstimate, hSecondEstimate⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, Set.subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  have e : Subvariety2 D.L D.y₀ Γ = Siegel2.F.Subvariety2 D.X (HasLocalProductExpansion.adjugateTracePairing D Γ) := by
    unfold Subvariety2; rw [show Closed2 D.L D.y₀ Γ = _ from funext fun W => propext (coordForm D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = Siegel2.F.dim D.X (HasLocalProductExpansion.adjugateTracePairing D Γ) := by unfold dim chains2; rw [e]; rfl
  have p := (hSecondEstimate W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, IsSpecialSet D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨S, l.1.1, b.trans Set.inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, IsSpecialSet D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := hFirstEstimate _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold sectionMassDefect at *
  omega
theorem frameEquations (algRoot : CharacterizationStatement) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) : DefiningMatricesFromReduction := fun F g re ignoreExtra D C M R sd hM l Γ u v S ⟨B, b1, b2, e⟩ => by
  obtain ⟨Y, nm, rfl, -⟩ := hM.rankStructure hM
  have g' := g.toMonotoneWithAckermannLowerBound
  have hSpanBound : hasBoundedSpanningSet R (Submodule.span ℚ (matrixCentralizer '' B)) := Submodule.span_mono (Set.forall_mem_image.2 fun a h => ⟨Submodule.subset_span ⟨a, h, rfl⟩,
    fun i => AlgebraicHeight.of_int_cast_abs_le (by exact_mod_cast b1 a h i) (LatticeExpressionJoinBound.b2 sd.1)⟩)
  change D.Sub (Submodule.span ℚ (matrixCentralizer '' B)) at b2
  change S = orbitSet Γ (domain2 D.L D.y₀ (Submodule.span ℚ (matrixCentralizer '' B))) at e
  generalize Submodule.span ℚ (matrixCentralizer '' B) = U at *
  subst e
  have b := large_growth_iterate g' sd.1
  rcases (domain2 D.L D.y₀ U).eq_empty_or_nonempty with o | o
  · refine ⟨{1}, fun P p => p ▸ ⟨totalDegree_one.le.trans (Nat.zero_le _), fun m => ?_⟩, by simp [o, orbitSet]⟩
    classical
    rw [coeff_one]
    split_ifs
    exacts [height_bound_one (b 99), AlgebraicHeight.bounded_zero3 (LatticeExpressionJoinBound.b2 (b 99))]
  have c := (algRoot D M _ _ _ l.1 l.2.1 ((Y.C D).base M l.1 l.2.1).1 _).2 (And.imp_right (fun e => HasLocalProductExpansion.orbit_eq_saturation.2 fun γ h => HasLocalProductExpansion.orbit_eq_saturation.1 e γ (u h))
    (((hOrderAux D Γ v).2.1 _).1 ((coordForm D Γ v _).1 ((exists_bezout_on_zero_locus D Γ (admissible_of_index lv l.1 u v)).2.2.1 _ ⟨U, b2, o, rfl⟩).1)))
  obtain ⟨H, α, z, h1, h2, h3, h4, h5⟩ := ignoreExtra D R U sd hSpanBound b2 o
  have n := (Fintype.card_fin _).trans_le (sd.2.1.1.trans (self_le_ground g' R))
  have hMIterate : logT M (F^[2] R) := ⟨l.1, l.2.1, l.2.2.trans (up g' R 0 2)⟩
  have span_condition_linear_recombine := bounded_datum_mono (up g' R 0 2) sd
  have hIterateBound := bounded_datum_mono (up g' R 1 2) h1
  have r1 := (nm.nm D M _ span_condition_linear_recombine hMIterate).r.trans (g.hAtZero3 _)
  have d : coeffBound2 (A 30 (F^[3] R)) (scaledThetaPairs (orbitSet Γ (domain2 D.L D.y₀ U)) ((Y.C D).θ M) ((Y.C D).θ M)) := by
    rintro _ _ _ q w ⟨_, ⟨γ, a, x, m, rfl⟩, s, s', s0, s1, rfl⟩
    obtain ⟨t, t1, t2, htSpec⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (v a)
    obtain ⟨x, x1, rfl⟩ := h5.le m
    obtain ⟨p1, p2⟩ := arithmetic_action_compat (HasLocalProductExpansion.isAut_unipotent_real lv t2) h4
    have sg : Condition (F R) t.1 := fun i j => AlgebraicHeight.of_int_cast_abs_le (t1 i j).1 (LatticeExpressionJoinBound.b2 (b 1))
    have := everyAtom.complex_equivalence_extension.hcLe3 (b 3)
    have : levelPowerOperator (hcLe3 (b 3)) ((Y.C D).r M) 0 := ⟨r1⟩
    have : levelPowerOperator (hcLe3 (b 3)) ((Y.C H).r M) 0 := ⟨(nm.nm H M _ hIterateBound hMIterate).r.trans (g.hAtZero3 _)⟩
    have : levelPowerOperator (hcLe3 (b 3)) (F (F^[2] R)) 0 := ⟨le_rfl⟩
    have dg := PureShimuraBounds2.F.predicate_bound_mono2 (nm.inducedMap H D (hgZero2 ℚ t * α) (act2 t z) M M _ hIterateBound span_condition_linear_recombine hMIterate hMIterate (matrix_height_bound_mul g' (b 1) n (sg.map (Int.castRingHom ℚ)) h2)
      (has_bounded_coords_iff.2 (vector_height_bound_mul_vec g' (b 1) n (sg.map (Int.castRingHom ℝ)) (has_bounded_coords_iff.1 h3))) p1) (g.hAtZero3 _)
    simp only [p2] at dg
    have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 (b 3)) dg).comp
    obtain ⟨k, hkSep, hSeparation⟩ := (((Y.C D).base M l.1 l.2.1).1.sep _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv t2 m.1) _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv (v a) m.1)).2
      ⟨_, PureShimuraBounds2.F.norm2 lv t t2 _ htSpec, by rw [← HasLocalProductExpansion.arithmeticAction_mul_apply, inv_mul_cancel_right, mul_inv_cancel_left]⟩
    obtain ⟨_, ⟨x', hxCondition, _, j, -, hjCondition, i⟩, c, c0, i'⟩ := (predicate_bound_at_level (hcLe3 (b 3)) 30 : coeffBound2 _ fun p : (_ → ℂ) × (_ → ℂ) => ∃ a, scaledThetaPairs H.X ((Y.C H).θ M)
      (fun x => (Y.C D).θ M (act2 t (realMatrix α *ᵥ x + z))) (a, p.1) ∧ ∃ c : ℂ, ¬ c = 0 ∧ p.2 = c • p.1) _ _ _ q w
      ⟨_, ⟨x, x1, 1, s * k, one_ne_zero, mul_ne_zero s0 hkSep, Prod.ext rfl (by rw [mul_smul, ← hSeparation])⟩, s' / s, div_ne_zero s1 s0, by
        rw [smul_smul, div_mul_cancel₀ _ s0]⟩
    replace i := congrArg Prod.snd i
    exact ⟨_, ⟨t, by simpa using mul_mem a (inv_mem (u htSpec)), _, h5.ge ⟨x', hxCondition, rfl⟩, rfl⟩, j, c * j, hjCondition, mul_ne_zero c0 hjCondition,
      Prod.ext i (i'.trans (by rw [mul_smul]; exact congrArg _ i))⟩
  obtain ⟨T, t, e⟩ := c
  refine ⟨{G | productCoeff (A 11 (A 30 (F^[3] R))) G ∧ ∀ y ∈ orbitSet Γ (domain2 D.L D.y₀ U), ∀ s : ℂ, s ≠ 0 → eval (s • (Y.C D).θ M y) G = 0},
    fun P p => termModel.polynomial_bound_mono2 p.1 ?_, Set.Subset.antisymm (fun y a => ⟨(e.le a).1, fun P p => termModel.eval_zero_of_nonzero_scalings (p.2 y a)⟩) fun y a => e.ge ⟨a.1, fun f o => ?_⟩⟩
  · rw [Setup6.A_comp_eq_add]
    exact (aLeM g' (n := 5) (by omega) _).trans ((Function.iterate_add_apply F 5 3 R).ge.trans (up g' R 8 99))
  · obtain ⟨j, P, p, -, rfl⟩ := t o
    exact PureShimuraBounds2.F.homogeneous_vanishing_of_bounded_tests (everyAtom.right_base_of_compatible_forms ℂ) everyAtom.defectIdeal (Setup6.hundred_le_lam (b 3)) le_rfl (Setup6.standardProductBasis r1) d _ (fun G x w => one_smul ℂ ((Y.C D).θ M y) ▸ a.2 G ⟨x, w⟩ 1) j P p
      fun y w => (e.le w).2 _ o

end PureShimuraBounds2.Q
