/- Reading edition
Constructs coordinate projections for finite powers and combines theta graph bounds,
polynomial estimates and growth inequalities to obtain a uniform level-three bound.
-/

import P.SpecialPoints.H.HomogeneousProductEquationBound
import P.SpecialPoints.A.AckermannReductionPipeline
import P.SpecialPoints.C.CoordinateBoundsFromProjectiveRelations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.U.isDefinedAtLevel
open PureShimura2 PureShimura2.HasLocalProductExpansion Matrix MvPolynomial PureShimuraBounds2.K Set
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm GaloisRelated)
variable {D E : Datum2} {j R R' : ℕ} {e : Fin j × Fin D.n ≃ Fin E.n}

theorem bounded_polynomial_root_mono {K : Type} [CommRing K] {z : K} (h : flagWeightsSatisfy R z) (l : R ≤ R') : flagWeightsSatisfy R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem is_bounded_datum_mono (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => bounded_polynomial_root_mono (h.2.2 i) l⟩
theorem bounded_polynomial_root_of_idempotent {K : Type} [CommRing K] (b : ScaleAtLeast65536 R) {z : K} (h : z * z = z) : flagWeightsSatisfy R z := by
  have : (2 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) b
  refine ⟨.X ^ 2 - .X, fun e => by simpa [Polynomial.coeff_X] using congrArg (·.coeff 2) e,
    le_trans (by compute_degree) (Int.ofNat_le.1 this), fun i => ?_, by simp [sq, h]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, abs_le]
  split_ifs <;> omega
theorem le_ack_scale (R : ℕ) : R ≤ hFirstFamily R := (lt_ack_right _ R).le
theorem flatten_blocks_of_vector {α : Type} (z : Vec2 E.n α) : (shiftedVertexProduct e fun i a => z (e (i, a))) = z := funext fun k => congrArg z (e.apply_symm_apply k)
theorem block_of_flatten_blocks {α : Type} (p : Fin j → Vec2 D.n α) (i) : (fun a => shiftedVertexProduct e p (e (i, a))) = p i := funext fun a => by
  simp only [shiftedVertexProduct, Equiv.symm_apply_apply]
variable (e) in
def blockProjectionMatrix (i : Fin j) : Matrix (Fin D.n) (Fin E.n) ℚ := of fun a k => if e (i, a) = k then 1 else 0
theorem block_projection_properties (h : PowerOfTwoConstraints e) (i) : SymplecticGrowth E D (blockProjectionMatrix e i) 0 ∧ ∀ z, realMatrix (blockProjectionMatrix e i) *ᵥ z + 0 = fun a => z (e (i, a)) := by
  have k : ∀ z, blockProjectionMatrix e i *ᵥ z = fun a => z (e (i, a)) := fun z => funext fun a => by simp [blockProjectionMatrix, mulVec, dotProduct]
  have k' : ∀ z, realMatrix (blockProjectionMatrix e i) *ᵥ z + 0 = fun a => z (e (i, a)) := fun z => funext fun a => by
    simp [blockProjectionMatrix, realMatrix, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun z u => k' z ▸ (h.2.1 _).1 ((flatten_blocks_of_vector z).symm ▸ u) i⟩, k'⟩
  · have := h.1 ℚ (fun i a => x (e (i, a))) fun i a => y (e (i, a))
    rw [flatten_blocks_of_vector, flatten_blocks_of_vector] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, this, k, k, k, block_of_flatten_blocks]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(PrimeFiltrationFamily.bot_compatible (base_proof D)).2.1, zero_mem _⟩ : D.partner 0 ≤ ⊥) u), mulVec_zero]
theorem theta_power_graph_bound (adjugateTracePairing : complexEquivalenceExtension) (hSingle3 : ProductModelCompatibility) {S : Scheme2} (N : ExplicitInequalities2 hFirstFamily S) (h : PowerOfTwoConstraints e) (d : isBoundedDatum D R) (d' : isBoundedDatum E R) (hJCastNonneg : 0 < j) (l : j ≤ hFirstFamily R) :
    coeffBound2 (A 27 (hFirstFamily R)) (scaledThetaPairs E.X ((S.C E).θ 3) (signMatrix e ((S.C D).θ 3))) := by
  have lv : logT 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have B' := ((S.C E).base 3 three_pos dvd_rfl).1
  have := product_tensor_definable (d.1.trans (le_ack_scale R)) ((Fintype.card_fin _).trans_le (N.nm E 3 R d' lv).r)
    ((Fintype.card_fin _).trans_le (N.nm D 3 R d lv).r) adjugateTracePairing l fun i => N.inducedMap E D (blockProjectionMatrix e i) 0 3 3 R d' d lv lv
      (fun a k => bounded_polynomial_root_of_idempotent d.1 (by simp only [blockProjectionMatrix, of_apply]; split_ifs <;> simp)) (fun _ => bounded_polynomial_root_of_idempotent d.1 (mul_zero (0 : ℝ))) (block_projection_properties h i).1
  simp only [(block_projection_properties h _).2] at this
  refine (congrArg (coeffBound2 _) (funext fun p => propext ?_)).mpr this
  refine ⟨fun ⟨y, u, s, t, s0, t0, o⟩ => ⟨t, t0, _, fun i => ⟨y, u, s, 1, s0, one_ne_zero, Prod.ext (congrArg Prod.fst o :)
    (one_smul _ _).symm⟩, congrFun (congrArg Prod.snd o :)⟩, fun ⟨t, t0, u, g, o⟩ => ?_⟩
  choose y m s s' s0 t' q using g
  have x := fun i => (h.2.1 _).1 ((flatten_blocks_of_vector (y i)).symm ▸ m i)
  choose a a0 r using fun i => show NonzeroScalarProportional ((S.C D).θ 3 fun a => y ⟨0, hJCastNonneg⟩ (e (i, a))) ((S.C D).θ 3 fun a => y i (e (i, a))) from
    let ⟨γ, g, k⟩ := (B'.sep _ (m ⟨0, hJCastNonneg⟩) _ (m i)).1 ⟨(s i)⁻¹ * s ⟨0, hJCastNonneg⟩, mul_ne_zero (inv_ne_zero (s0 i)) (s0 _), by
      rw [mul_smul, eq_inv_smul_iff₀ (s0 i)]
      exact (congrArg Prod.fst (q i) :).symm.trans (congrArg Prod.fst (q ⟨0, hJCastNonneg⟩) :)⟩
    let ⟨β, c, _, w, z⟩ := ((hSingle3 D E j e (S.C D) h).2.2.2 _ _).1 ⟨γ, g, _, (flatten_blocks_of_vector _).symm, (flatten_blocks_of_vector _).trans k⟩ i
    (B.sep _ (x _ i) _ (x i i)).2 ⟨β, c, w ▸ z⟩
  refine ⟨_, m ⟨0, hJCastNonneg⟩, _, t * ∏ i, s' i * a i, s0 ⟨0, hJCastNonneg⟩, mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (t' i) (a0 i)), Prod.ext (congrArg Prod.fst (q ⟨0, hJCastNonneg⟩) :) (funext fun c => (o c).trans ?_)⟩
  simp only [show ∀ i, u i = _ from fun i => (congrArg Prod.snd (q i) :), r, signMatrix, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, mul_assoc]
theorem ack_iterate_le {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (i n : ℕ) {k x : ℕ} (h : x ≤ (scaleOfGrowthBound g b).affineLineGrading i) (l : k ≤ 9 * n := by omega) :
    A k x ≤ (scaleOfGrowthBound g b).affineLineGrading (n + i) :=
  (aLeM g l x).trans ((g.mono.iterate n h).trans_eq (Function.iterate_add_apply F n i R).symm)

theorem tower_scale_bound {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (k x i j : ℕ) [levelPowerOperator (scaleOfGrowthBound g b) k i] [levelPowerOperator (scaleOfGrowthBound g b) x j] :
    levelPowerOperator (scaleOfGrowthBound g b) (slotDegree k x) (1 + (max j i + 1)) :=
  ⟨(slot_degree_mono k x).trans ((ack_le_ack (by omega) le_rfl).trans (ack_iterate_le g b _ 1 (k := 1) (le_affineLineGrading_of_le _ _ _ le_rfl)))⟩
theorem iterate_growth_scale_bound {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (n x i : ℕ) [levelPowerOperator (scaleOfGrowthBound g b) x i] : levelPowerOperator (scaleOfGrowthBound g b) (F^[n] x) (n + i) :=
  ⟨(g.mono.iterate n (le_affineLineGrading_of_le (scaleOfGrowthBound g b) x i le_rfl)).trans_eq (Function.iterate_add_apply F n i R).symm⟩
def GeneratorBounds (F : ℕ → ℕ) : Prop := forAllGenerators fun D C M R => ∃ c k, PureShimuraBounds2.F.optimalFinitenessBound D M (C.θ M) (C.ζ M) c k ∧ k ≤ F^[9] R ∧
  ∀ δ, c δ 1 ≤ F^[19] (δ + R)
theorem boxFinset (hFirstInput6 : PureShimuraBounds2.F.SpecialStructureSpec) (left_supplement_of_base : PureShimuraBounds2.F.OptimalFinitenessFromThetaBounds) {F : ℕ → ℕ} (ok : ReductionInputs F) : GeneratorBounds F := fun D C M R sd hNormHeight2 l => by
  obtain ⟨S, N, rfl, -⟩ := hNormHeight2.rankStructure hNormHeight2
  obtain ⟨B, al⟩ := (S.C D).base M l.1 l.2.1
  have g := ok.inducedMap.1.toMonotoneWithAckermannLowerBound
  refine ⟨_, _, left_supplement_of_base D M _ _ _ l.1 l.2.1 B _ _ _ al (hFirstInput6 S D M l.1 l.2.1 _ (IntermediateField.mem_adjoin_simple_self ℚ _))
    (ok.chartData2 D _ M R sd hNormHeight2 l) (ok.hcLe2 D _ M R sd hNormHeight2 l) (le_trans (by decide) ((scaleOfGrowthBound g sd.1).exists_model_with_given_periods 1))
    ((Fintype.card_fin _).trans_le ((N.nm D M R sd l).r.trans (ok.inducedMap.1.hAtZero3 R))), ?_, fun δ => ?_⟩
  · have : levelPowerOperator (scaleOfGrowthBound g sd.1) (F R) 1 := ⟨le_rfl⟩
    exact le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) _ 9
  · have b : ScaleAtLeast65536 (δ + R) := sd.1.trans le_add_self
    have : levelPowerOperator (scaleOfGrowthBound g b) (F R) 1 := ⟨g.mono le_add_self⟩
    have : levelPowerOperator (scaleOfGrowthBound g b) δ 0 := ⟨le_self_add⟩
    have : levelPowerOperator (scaleOfGrowthBound g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
    have := tower_scale_bound g b
    simp only [countingSlotDegree]
    exact le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 19

theorem level_three_bound_of_box_bound (fx : GrowthBounds.IsTrivialOn) (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (lv : F.CanonicalHeights2) (algRoot : CharacterizationStatement) (hOrderAux : AutomorphicClosedSetCriterion) (fr : AnalyticFrameCoordinates) (defectIdeal : LatticeIndexBound) (adjugateTracePairing : complexEquivalenceExtension) (fl : boundedPrimitiveElementStatement)
    (scale2 : auxiliaryStatement2) (hSingle3 : ProductModelCompatibility) (par : HomogeneousProductEquationBound) (key : KeyVanishingStatement) {F : ℕ → ℕ} (g1 : StrongGrowth F) (boxFinset : GeneratorBounds F) (D : Datum2) (C : D.ThetaFamilyData) (R : ℕ) (sd : isBoundedDatum D R)
    (hNormHeight2 : SourceSlot C) : auxiliaryPolynomialExists2 D (C.θ 3) fun d => hxPolar F (d + R) := fun d V v dg => by
  classical
  obtain ⟨hExists, rfl⟩ := hNormHeight2
  have N := hExists.choose_spec
  have hNormHeight2 : ∀ E, SourceSlot (hExists.choose.C E) := fun E => ⟨hExists, rfl⟩
  generalize hExists.choose = S at *
  have g := g1.toMonotoneWithAckermannLowerBound
  have b : ScaleAtLeast65536 (d + R) := sd.1.trans le_add_self
  have up : ∀ i {x}, x ≤ (scaleOfGrowthBound g b).affineLineGrading i → hFirstFamily x ≤ (scaleOfGrowthBound g b).affineLineGrading (i + 1) := fun i x l =>
    (g1.hAtZero3 x).trans ((g.mono l).trans ((scaleOfGrowthBound g b).succ_of_scale_by_q i).ge)
  have hDivByThree : ∀ i, logT 3 ((scaleOfGrowthBound g b).affineLineGrading i) := fun i => ⟨three_pos, dvd_rfl, le_trans (by decide) ((scaleOfGrowthBound g b).exists_model_with_given_periods i)⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) d 0 := ⟨le_self_add⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) R 0 := ⟨le_add_self⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) ((S.C D).r 3) 1 := ⟨(N.nm D 3 _ (is_bounded_datum_mono sd le_add_self) (hDivByThree 0)).r.trans (up 0 le_rfl)⟩
  have := iterate_growth_scale_bound g b
  obtain ⟨j, hj⟩ : ∃ j, j = segmentProfile (Fintype.card (Fin ((S.C D).r 3))) d + D.n + 1 := ⟨_, rfl⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) j 8 := ⟨by rw [hj, segmentProfile]; exact le_affineLineGrading_of_le _ _ _⟩
  obtain ⟨E, e, h, hChain⟩ := scale2 D j
  replace hChain := is_bounded_datum_mono (hChain _ (is_bounded_datum_mono sd (le_affineLineGrading_of_le (scaleOfGrowthBound g b) R 8)) (le_affineLineGrading_of_le _ _ _)) (le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 9)
  have ne := N.nm E 3 _ hChain (hDivByThree 9)
  have : levelPowerOperator (scaleOfGrowthBound g b) ((S.C E).r 3) 10 := ⟨ne.r.trans (up 9 le_rfl)⟩
  have G : ∀ i, 14 ≤ i → coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading i) (scaledThetaPairs E.X ((S.C E).θ 3) (signMatrix e ((S.C D).θ 3))) := fun i l => P.predicate_bound_mono
    (theta_power_graph_bound adjugateTracePairing hSingle3 N h (is_bounded_datum_mono sd (le_affineLineGrading_of_le _ _ _)) hChain (by omega) ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) j 9).trans (le_ack_scale _)))
      ((ack_iterate_le g b 10 3 (up 9 le_rfl)).trans ((scaleOfGrowthBound g b).up (by omega)))
  obtain ⟨⟨𝒯, m⟩, -, cl, -⟩ := hSingle3 D E j e (S.C D) h
  have B := ((S.C E).base 3 three_pos dvd_rfl).1
  have c1 := fun W => (algRoot E 3 _ _ _ three_pos dvd_rfl B W).trans (cl W)
  have hLevelThreeLeOne : E.level2 3 ≤ E.level2 1 := fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv u)
  have c2 : Closed2 E.L E.y₀ (E.level2 3) = Siegel2.F.Closed2 E.X (coordForm (signMatrix e ((S.C D).θ 3))) := funext fun W => propext
    ((fr E _ hLevelThreeLeOne W).trans (((hOrderAux E _ hLevelThreeLeOne).2.1 W).trans (cl W)))
  choose P k p0 k1_2 k2 p1 p2 using par (Fin ((S.C D).r 3)) (complexDimension2 D ((S.C D).θ 3) V) d j _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 8) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _)
  have hZeroLocus : IsCutOutByHomogeneousEquations E.X (signMatrix e ((S.C D).θ 3)) univ ((scaleOfGrowthBound g b).affineLineGrading 15) {z ∈ E.X | ∀ c, eval (signMatrix e ((S.C D).θ 3) z ∘ c) (P c) = 0} :=
    ⟨range fun c => rename c (P c), forall_mem_range.2 fun c => ⟨⟨k c, (k1_2 c).trans (ack_iterate_le g b 10 5 (le_affineLineGrading_of_le _ _ _)),
      (k2 c).rename_isHomogeneous⟩, fun _ => trivial⟩, by simp only [forall_mem_range, eval_rename]⟩
  obtain ⟨K, f1, f2, hKSpec⟩ := exists_countable_field_bounded fl ((scaleOfGrowthBound g b).exists_model_with_given_periods 14)
  have hFiniteBound := cutOut_over_subfield_of_stable dq f2 (transfer_bound ((scaleOfGrowthBound g b).exists_model_with_given_periods 15) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) defectIdeal adjugateTracePairing (PureShimuraBounds2.K.P.predicate_bound_mono (scaledThetaPairs_swap ((scaleOfGrowthBound g b).exists_model_with_given_periods 14) (le_affineLineGrading_of_le _ _ _)
    (le_affineLineGrading_of_le _ _ _) (G 14 le_rfl)) (ack_iterate_le g b 14 1 le_rfl)) hZeroLocus ((c1 _).2 (closed_and_defined_over_univ hZeroLocus).1)) fun σ f y u => by
    obtain ⟨y', a, -, -, t, -, o⟩ := exists_galois_conjugate_pair (G 14 le_rfl) (fun z w => f z (hKSpec z w)) u.1
    refine ⟨y', u, ⟨a.2.1, fun c => ?_⟩, a.2.2⟩
    have := (map_eval σ.toRingHom _ (P c)).symm.trans ((congrArg _ (u.2 c)).trans (map_zero _))
    rw [show map σ.toRingHom (P c) = P c from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans
      (p1 c σ (fun z w => f z (hKSpec z (bounded_polynomial_root_mono w (ack_iterate_le g b 9 5 (le_affineLineGrading_of_le _ _ _))))) n)] at this
    rw [o]
    exact (eval_smul_of_isHomogeneous11 (k2 c) t _).trans (mul_eq_zero_of_right _ this)
  obtain ⟨c, _, boxFinset, -, hBoxProp⟩ := boxFinset E _ 3 _ hChain (hNormHeight2 E) (hDivByThree 9)
  obtain ⟨hWidthBound, ω, hDistBound, hTernaryWeights, hScaleLe⟩ := (boxFinset _ le_rfl hLevelThreeLeOne _ (c2 ▸ (closed_and_defined_over_univ hZeroLocus).1)).2 _ _ 1 K one_pos f1
    (hKSpec _ (bounded_polynomial_root_mono ne.ζ ((up 9 le_rfl).trans (scaleOfGrowthBound g b).up))) hFiniteBound
  have : levelPowerOperator (scaleOfGrowthBound g b) (A 27 ((scaleOfGrowthBound g b).affineLineGrading 15)) 18 := ⟨ack_iterate_le g b 15 3 le_rfl⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (A 1 ((scaleOfGrowthBound g b).affineLineGrading 14)) 15 := ⟨ack_iterate_le g b 14 1 le_rfl⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (A 27 ((scaleOfGrowthBound g b).affineLineGrading 40)) 43 := ⟨ack_iterate_le g b 40 3 le_rfl⟩
  simp only [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul, Nat.cast_le] at hDistBound
  replace hDistBound := hDistBound.trans ((Nat.mul_le_mul_right _ (hBoxProp _)).trans (le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 40))
  unfold Comp2 Optimal2 sectionMassDefect dim chains2 Subvariety2 at hScaleLe
  unfold Optimal2 sectionMassDefect dim chains2 Subvariety2 at hWidthBound hTernaryWeights
  rw [c2] at hWidthBound hTernaryWeights hScaleLe
  obtain ⟨Θ, t1, t2⟩ := key D E j e (S.C D) h _ ((scaleOfGrowthBound g b).affineLineGrading 55) V _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 55) (le_affineLineGrading_of_le _ _ _) (hj ▸ Nat.lt_succ_self _) v (closed_and_defined_over_univ hZeroLocus).1
    (fun q u => ⟨(h.2.1 q).2 fun i => Siegel4.FiniteIndexZilberPink.subset_of_closed3 v.1 (u i), fun c => by
      simpa only [signMatrix, block_of_flatten_blocks, Function.comp_def] using
        p2 c _ _ _ _ V ((S.C D).base 3 three_pos dvd_rfl).1.model v rfl dg q u⟩)
    (fun W l w => PureShimuraBounds2.F.dim_le_of_homogeneous_relations ⟨fx.fieldTag, fx.hFieldTower, fx.hAdjointPairs, fx.hAnticommutators, fx.hBinaryInput, fx.hFieldInput, fx.hNSucc, fx.binaryTag, fx.hDyadicTheta, fx.hRateBound2, fx.hField2⟩ m w
      fun c => ⟨P c, k c, p0 c, k2 c, fun y u => (l u).2 c⟩)
    ⟨hWidthBound, Nat.cast_le.2 (hTernaryWeights.trans (hDistBound.trans (scaleOfGrowthBound g b).up)), fun W w c => by
      obtain ⟨⟨Z, hZMem, y2⟩, -⟩ := hScaleLe W w
      obtain ⟨Q, q⟩ := (ZilberPink3.A.maximal_components_count_le fx m (δ := (scaleOfGrowthBound g b).affineLineGrading 45) (frameEquations ((scaleOfGrowthBound g b).exists_model_with_given_periods 15) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) defectIdeal adjugateTracePairing (G 15 (by omega)) m)
        (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (ZilberPink3.A.degree_bound_mono (transfer_bound ((scaleOfGrowthBound g b).exists_model_with_given_periods 40) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) defectIdeal adjugateTracePairing (G 40 (by omega))
          (ZilberPink3.A.degree_bound_mono (closed_and_defined_over_univ hZMem).2 hDistBound) ((c1 Z).1 (closed_and_defined_over_univ hZMem).1)) (le_affineLineGrading_of_le _ _ _))).2 W y2 c
      exact ⟨_, Q, Nat.cast_le.2 (by rw [ZilberPink3.A.levelStepCount]; exact le_affineLineGrading_of_le _ _ _), q⟩⟩
  exact ⟨Θ, coordDual_mono2 t1 (ack_iterate_le g b 55 44 le_rfl), t2⟩
theorem assemble_level_three_consequence (fx : GrowthBounds.IsTrivialOn) (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (lv : F.CanonicalHeights2) (algRoot : CharacterizationStatement) (hOrderAux : AutomorphicClosedSetCriterion) (fr : AnalyticFrameCoordinates) (defectIdeal : LatticeIndexBound) (adjugateTracePairing : complexEquivalenceExtension) (fl : boundedPrimitiveElementStatement) :
    BoundedAuxiliaryReduction := fun scale2 hSingle3 par key hFirstInput6 left_supplement_of_base _ ok => level_three_bound_of_box_bound fx dq lv algRoot hOrderAux fr defectIdeal adjugateTracePairing fl scale2 hSingle3 (homogeneous_of_productEquationBound par) key ok.inducedMap.1 (boxFinset hFirstInput6 left_supplement_of_base ok)

end PureShimuraBounds2.U.isDefinedAtLevel
