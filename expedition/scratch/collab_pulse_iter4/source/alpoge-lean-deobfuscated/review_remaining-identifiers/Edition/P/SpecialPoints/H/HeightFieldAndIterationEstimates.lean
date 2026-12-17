/- Reading edition
Proves monotonicity for bounded data and generated fields, estimates powers and nested
growth functions, and combines field and height hypotheses into a transfer result.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.PureShimura.V.ValuationConjugationAndDescentAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.CoordPolynomial
open Matrix Complex MvPolynomial PureShimura2 PureShimura2.Datum2 PureShimura2.H PureShimura2.H.ConjugateThetaCoordinates PureShimura2.H.SpecializationSeparation PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P Setup6
open PureShimura2.heightSubmodule hiding flagWeightsSatisfy
open PureShimura2.heightSubmodule.ValuationConjugation (finiteness_of_uniform_weight_bounds valuation_lt_one_iff_dvd2 proj_arithmeticAction_eq_conj valuation_conj_lt_one)
open PureShimuraBounds2.H (Le)
open Siegel2.FrobeniusProjectiveFiltration (intPolyEval)
open scoped IntermediateField

theorem coefficient_bound_mono2 {K : Type} [CommRing K] {R R' : ℕ} {z : K} (h : PureShimuraBounds2.flagWeightsSatisfy R z) (e : R ≤ R') : PureShimuraBounds2.flagWeightsSatisfy R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans e, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 e), a.2.2.2⟩
theorem complex_invariant_mono2 {α : Type} [FiniteCoords ℂ α] {R R' : ℕ} {S : α → Prop} (e : R ≤ R') (h : coeffBound2 R S) : coeffBound2 R' S := fun w a w' a' q =>
  h w a w' a' fun P Q p p' => q P Q ⟨p.1.trans e, fun m => coefficient_bound_mono2 (p.2 m) e⟩ ⟨p'.1.trans e, fun m => coefficient_bound_mono2 (p'.2 m) e⟩
theorem datum_bound_mono2 {D : Datum2} {R R' : ℕ} (h : isBoundedDatum D R) (e : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => coefficient_bound_mono2 (h.2.2 i) e⟩
theorem bounded_special_point_mono {D : Datum2} {R R' : ℕ} {y : Vec2 D.n ℝ} (h : ThetaCoordinateBounds.fiberTranslationCentralizer D R y) (e : R ≤ R') : ThetaCoordinateBounds.fiberTranslationCentralizer D R' y := ⟨h.1, fun i => coefficient_bound_mono2 (h.2 i) e⟩
theorem bounded_generated_field_mono {R R' : ℕ} (e : R ≤ R') : ValuedField R ≤ ValuedField R' := IntermediateField.adjoin.mono _ _ _ fun _ h => coefficient_bound_mono2 h e
theorem extended_degree_mono {n : ℕ} {K K' : ComplexSubfield} {q : ℕ} {α g : SquareMatrix n ℚ} (h : extendedDegree K q α g) (e : K ≤ K') : extendedDegree K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem ack_le_ground_iterate {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (i : ℕ) : ∀ x, PureShimuraBounds2.A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_comp_eq_add]; exact (g.le _).trans (g.mono (h x))
theorem ack_iterate_monotone (j : ℕ) : Monotone (PureShimuraBounds2.A j) := (ack_mono_right 6).iterate j
theorem nested_ack_le_ninety_nine_iterate {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (R a : ℕ) (h : a ≤ PureShimuraBounds2.A 325 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R)))) : a ≤ hxPolar F R := by
  have hIdLeF : id ≤ F := fun x => (standardProductBasis le_rfl).trans (g.le x)
  have h1 : PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R) ≤ F^[16] R :=
    (A_comp_eq_add (j := 80) (k := 60) (R := R)).trans_le ((ack_iterate_mono_index (by decide : 80 + 60 ≤ 9 * 16)).trans (ack_le_ground_iterate g 16 R))
  have h2 : F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R)) ≤ F^[17] R := (g.mono h1).trans_eq (Function.iterate_succ_apply' F 16 R).symm
  calc a ≤ PureShimuraBounds2.A 325 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) := h
    _ ≤ PureShimuraBounds2.A (9 * 37) (F^[17] R) := (ack_iterate_mono_index (by decide)).trans (ack_iterate_monotone _ h2)
    _ ≤ F^[37] (F^[17] R) := ack_le_ground_iterate g 37 _
    _ = F^[54] R := (Function.iterate_add_apply F 37 17 R).symm
    _ ≤ F^[99] R := Function.monotone_iterate_of_id_le hIdLeF (by decide : 54 ≤ 99) R
theorem triple_cube_power_bound {Z c1 q n : ℕ} (MatrixSubspaceSizeProperties : 2 ≤ Z) (h : q ≤ Z ^ c1) : (3 * q ^ 3) ^ n ≤ Z ^ ((3 * c1 + 2) * n) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ n
  have : 4 ≤ Z ^ 2 := by nlinarith
  calc 3 * q ^ 3 ≤ Z ^ 2 * (Z ^ c1) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h 3)
    _ = Z ^ (3 * c1 + 2) := by ring
theorem shifted_power_bound_of_power_bound {Z c1 q c0 : ℕ} (MatrixSubspaceSizeProperties : 2 ≤ Z) (h : q ≤ Z ^ c1) : (q + 2) ^ c0 ≤ Z ^ ((c1 + 2) * c0) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c0
  have h1 : 1 ≤ Z ^ c1 := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ Z ^ 2 := by nlinarith
  have := Nat.mul_le_mul_left (Z ^ c1) h4
  calc q + 2 ≤ Z ^ c1 * Z ^ 2 := by linarith
    _ = Z ^ (c1 + 2) := (pow_add ..).symm

theorem assemble_height_transfer (kf : PureShimuraBounds2.heightSubmodule.boundedFieldGaloisStatement) (core : PureShimuraBounds2.heightSubmodule.uniformLevelBound) (algebraic_of_fiber_relation : PureShimuraBounds2.heightSubmodule.scaledIntegralityTransitivity) (levelProduct : PureShimuraBounds2.heightSubmodule.ExistsWronskianGaloisScalar) (joint_consequence_of_inputs : PureShimuraBounds2.heightSubmodule.DoubleCoverWithSmallBoundary)
    (lv : PureShimura2.F.CanonicalHeights2) (cn : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (m0 : PureShimura2.LinearGroup.FrobeniusNorm) (pc : PureShimura2.LinearGroup.hasSizeBound) (hk : PureShimura2.LinearGroup.ProjectiveHeightLaws) (cos : PureShimura2.heightSubmodule.FiniteCosetRepresentatives) (main_theorem8 : PureShimura2.heightSubmodule.BoundedLocalDataPrimes)
    (hHeightSpec7 : PureShimura2.heightSubmodule.WitnessOfCongruenceData) (bounded_growth : PureShimura2.heightSubmodule.TwistedWronskianAutomorphy) (sep : PureShimura2.heightSubmodule.TorsionReductionRigidity) : PureShimuraBounds2.heightSubmodule.BlockStatementFamily := by
  intro F placeLabel D C R ⟨sd, gen, hMemGenerators, coeffDerivation, c, k, z, y, w, sz, hSizeAux, cm, projectiveDenominator⟩
  have B : ScaleAtLeast65536 R := sd.1
  obtain ⟨-, -, -, ζ, hZeta11, hPolarY, hZCoordEq⟩ := kf R B
  have hZetaFamily : zFamily C ζ := ⟨hPolarY, by rw [hZCoordEq]; exact IntermediateField.subset_adjoin ℚ _ hMemGenerators⟩
  have G := levelProduct D C c k w R z ζ hSizeAux hZetaFamily hZCoordEq.ge
  obtain ⟨N₀, hN, Δ, hDelta, core⟩ := core D R y cm.1.1 sd gen cm.2
  have e1 : R ≤ PureShimuraBounds2.A 60 R := standardProductBasis le_rfl
  obtain ⟨α, ⟨q₀, hq₀, hAlphaRelation, dα⟩, hAlphaSpec3, hAlphaBound5, c1, hc1, algebraic_of_fiber_relation⟩ := algebraic_of_fiber_relation D (PureShimuraBounds2.A 60 R) y N₀ (datum_bound_mono2 sd e1) (bounded_special_point_mono cm e1) hDelta hN
  have e2 : PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R) ≤ F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R)) := (standardProductBasis le_rfl).trans (placeLabel.le _)
  have hRLeF : R ≤ F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R)) := (standardProductBasis (standardProductBasis le_rfl)).trans e2
  have ke : ValuedField (PureShimuraBounds2.A 60 R) ≤ ValuedField (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) := bounded_generated_field_mono ((standardProductBasis le_rfl).trans e2)
  have hZetaAlphaRelation : BoundedThetaWronskianData C c k (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) ζ z y α :=
    ⟨⟨datum_bound_mono2 sd hRLeF, bounded_special_point_mono cm hRLeF, fun i j => coefficient_bound_mono2 (hAlphaSpec3 i j) e2, sz.trans hRLeF⟩,
      ⟨G, hSizeAux.1, fun I => (hSizeAux.2 I).imp fun _ h => ⟨h.1, fun ν => coefficient_bound_mono2 (h.2.1 ν) hRLeF, h.2.2⟩⟩, hAlphaBound5,
      projectiveDenominator _ (standardProductBasis (standardProductBasis le_rfl)) q₀ hq₀ α hAlphaRelation dα hAlphaSpec3⟩
  obtain ⟨c0, hc0, joint_consequence_of_inputs⟩ := joint_consequence_of_inputs D C c k w _ ζ z y α hZetaAlphaRelation (complex_invariant_mono2 hRLeF coeffDerivation)
  have hScaleCondition : ScaleAtLeast65536 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) := (datum_bound_mono2 sd hRLeF).1
  have hConeLeScale : c1 ≤ PureShimuraBounds2.A 320 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) := standardProductBasis (hc1.trans e2)
  have hDimLeScale : D.n ≤ PureShimuraBounds2.A 320 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) := standardProductBasis (sd.2.1.1.trans hRLeF)
  have t1 : 3 * c1 + 2 ≤ PureShimuraBounds2.A 322 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) := ad hScaleCondition (segmentProfile hScaleCondition (constantLift hScaleCondition (by decide)) hConeLeScale) (constantLift hScaleCondition (by decide))
  have t2 : D.n ^ 2 ≤ PureShimuraBounds2.A 321 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) := scale2 hScaleCondition hDimLeScale (constantLift hScaleCondition (by decide))
  have hDimSqTermLe : (3 * c1 + 2) * D.n ^ 2 ≤ PureShimuraBounds2.A 323 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) := segmentProfile hScaleCondition t1 (up t2)
  have hCZeroTermLe : (c1 + 2) * c0 ≤ PureShimuraBounds2.A 322 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) := segmentProfile hScaleCondition (ad hScaleCondition hConeLeScale (constantLift hScaleCondition (by decide))) (up hc0)
  have hExponentLe : (3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1 ≤ PureShimuraBounds2.A 325 (F (PureShimuraBounds2.A 80 (PureShimuraBounds2.A 60 R))) :=
    ad hScaleCondition (ad hScaleCondition hDimSqTermLe (up hCZeroTermLe)) (up hConeLeScale)
  have hIndexCard : Fintype.card (LayeredIndex C c) = C.r 3 ^ (c.N + 1) * ((c.N + 1) * C.r 3) := by simp [LayeredIndex]
  have m1 : Fintype.card (LayeredIndex C c) ≤ PureShimuraBounds2.A 3 R := by
    have r1 : C.r 3 ≤ PureShimuraBounds2.A 1 R := standardProductBasis (by omega)
    have n1 : c.N + 1 ≤ PureShimuraBounds2.A 1 R := ad B (standardProductBasis (by omega)) (constantLift B (by decide))
    rw [hIndexCard]; exact segmentProfile B (scale2 B r1 n1) (up (segmentProfile B n1 r1))
  refine ⟨ζ, coefficient_bound_mono2 hZeta11 (nested_ack_le_ninety_nine_iterate placeLabel R _ ((ack_iterate_monotone 1 hRLeF).trans (ack_iterate_mono_index (by decide)))), hZetaFamily, Fintype.card (LayeredIndex C c),
    nested_ack_le_ninety_nine_iterate placeLabel R _ (m1.trans ((ack_iterate_monotone 3 hRLeF).trans (ack_iterate_mono_index (by decide)))), _, nested_ack_le_ninety_nine_iterate placeLabel R _ hExponentLe, fun Z N MatrixSubspaceSizeProperties n0 hTrans => ?_⟩
  obtain ⟨l, q, O, lp, hLowPair, hLambda, lq, q0, hZBound, hEvalCoeffs, hValuationCondition, fl⟩ := algebraic_of_fiber_relation Z N MatrixSubspaceSizeProperties n0 hTrans
  obtain ⟨r, p, hRCondition, p1, p2, hGroupCondition⟩ := joint_consequence_of_inputs q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  have hOneLeZ : 1 ≤ Z := by omega
  have hCubePowLeZPow : (3 * q ^ 3) ^ D.n ^ 2 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (triple_cube_power_bound MatrixSubspaceSizeProperties hZBound).trans (Nat.pow_le_pow_right hOneLeZ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hQAddTwoPowLeZPow : (q + 2) ^ c0 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (shifted_power_bound_of_power_bound MatrixSubspaceSizeProperties hZBound).trans (Nat.pow_le_pow_right hOneLeZ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  have hLLeZPow : l ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (Nat.le_of_dvd q0 lq).trans (hZBound.trans (Nat.pow_le_pow_right hOneLeZ (Nat.le_add_left c1 _)))
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have hThetaTransform : ∀ γ ∈ D.level2 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (act2 γ x) i = D.idx5 (domainActionMatrix D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have hScaledTransform : ∀ α, D.EquivariantBasisChanges D α → ∀ γ ∈ D.level2 3, ∀ a, ∀ x ∈ D.X, r * (z * wronskianProductTerm C c k α a (act2 γ x)) =
      (D.idx5 (domainActionMatrix D γ) x ^ k) ^ j * (r * (z * wronskianProductTerm C c k (α * castMap2 γ) a x)) := fun α i γ g a x b => by
    have := (finite_coord_valuations_below_one cn (aut γ g) b).1
    rw [((bounded_growth D C c k w α i a).2 γ g x b).2, EntrywiseAnalyticAt.certificateBoxes, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (SquareMatrix D.n ℚ), ∀ α, α ∈ 𝒜 ↔ DomainSizeBound D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (intPolyEval (C.θ 3 x)) (r * (z * wronskianProductTerm C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have hSetMulClosed : ∀ α ∈ 𝒜, ∀ γ ∈ D.level2 3, α * castMap2 γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (arithmeticAction_mem_of_terms (aut γ g) b)
    rw [hScaledTransform α ((h𝒜 α).1 h).1.1.1 γ g a x b, finiteness_of_uniform_weight_bounds p2 (hThetaTransform γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (aut γ g) b).1))⟩
  refine ⟨l, lp, hLowPair, hLLeZPow, hLambda, hHeightSpec7 D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * wronskianProductTerm C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, hCubePowLeZPow⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (relMatrix D).smul_mem ((relMatrix D).smul_mem
      (bounded_growth D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨hSetMulClosed α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, HeightBoundedAlgebraics.small_mono31 p1 hQAddTwoPowLeZPow, fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((bounded_growth D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [hScaledTransform α ((h𝒜 α).1 h).1.1.1 γ g _ x b, hThetaTransform γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (fixes_level_zeta_of_fixes_zeta G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, hBetaCondition, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, hUPrimeAdmissible, hUPrimeAux⟩, -, -, hLiftRelation⟩ := m0 D (LinearGroup.correspondenceOfDatum C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨main_theorem8 D C σ _ _ u _ _ v α β q mk mk' hBetaCondition i d, fun a t b => ?_⟩, ⟨_, _, v, mk', hBetaCondition⟩, fun i a => ?_⟩
    · have hThreeMPos := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (LinearGroup.correspondenceOfDatum C).tot (3 * M) _ _ _ u' hThreeMPos (dvd_mul_right _ _) hUPrimeAdmissible t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((hLiftRelation _ _ _ hThreeMPos (dvd_mul_right _ _) ((hUPrimeAux _ hThreeMPos _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (intPolyEval (C.θ 3 t')) = intPolyEval fun i => σ (C.θ 3 t' i) from
        RingHom.ext (map_aeval8 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, finiteness_of_uniform_weight_bounds p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, finiteness_of_uniform_weight_bounds p2 (t := C.θ 3 x) (t' := Siegel2.F.embed2 (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [hRCondition.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := valuation_lt_one_iff_dvd2 lp hEvalCoeffs
  have hIntCastDvd := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v hValuationCondition (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) hIntCastDvd)) (fun a i j => (lt _).2 (hIntCastDvd.trans (b a i j)))
    (fun a h i => (lt _).2 (hIntCastDvd.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, ⟨g2, hGroupAux⟩, hGaloisRelation⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (hSetMulClosed g ((h𝒜 g).2 ⟨g1, hGroupCondition g g1 ⟨g2, extended_degree_mono hGroupAux ke⟩⟩) _ (inv_mem δ.2))
  have hActionMatrixFixed : ∀ γ, (domainActionMatrix D γ).map σ = domainActionMatrix D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [proj_arithmeticAction_eq_conj cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, hActionMatrixFixed, hActionMatrixFixed]
  exact valuation_conj_lt_one ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs hGaloisRelation i j

end PureShimuraBounds2.heightSubmodule.CoordPolynomial
