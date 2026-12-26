/- Reading edition
Establishes monotonicity of several size bounds and combines arithmetic witnesses, bounded
Lie models, and matrix estimates to obtain an iterated environment bound.
-/

import P.SpecialPoints.Q.QuantitativeReductionStatementShapes
import P.SpecialPoints.E.EffectiveModelAndReductionSpecs
import P.SpecialPoints.E.EffectiveLieDataAndRepresentationBounds
import P.SpecialPoints.P.PolynomialMapBoundsAndPredicateTransfer
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.A.AlgebraicGeneratorAndUniformReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction
open Matrix PureShimura2 PureShimura2.LatticeModel IntermediateField AlgebraicHeight

def BoundedLieModelExists (F : ℕ → ℕ) : Prop := ∀ (D : Datum2) 𝔱 R, Top.IsVariableOrZero D → LatticeExpressionJoinBound.boundedPointAndTorus R D D.y₀ 𝔱 → ∃ (l : ℕ) (H : Transfer4.WeightedLieData D.n l) (P : SquareMatrix D.n ℂ),
  Small2 H.L (F R) ∧ LatticeExpressionJoinBound.Condition (F R) P ∧ FiniteGrowthAlgebra.Std H ∧ IsUnit P ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, FiniteGrowthAlgebra.IsZeroWeightSupported H x → P *ᵥ x ∈ Submodule.span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 D.n ℝ)))
namespace BoundedMatrixModels
variable {R R' n : ℕ} {F : ℕ → ℕ} {D : Datum2}
theorem small_lie_lattice_mono {L : LieLattice2 n} (h : Small2 L R) (l : R ≤ R') : Small2 L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem bounded_datum_mono (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' := ⟨h.1.trans l, small_lie_lattice_mono h.2.1 l, fun j => alg_bound_mono (h.2.2 j) l⟩
theorem bounded_representation_mono2 {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} (h : PureShimuraBounds2.C.SubmoduleReindexing R ρ a) (l : R ≤ R') : PureShimuraBounds2.C.SubmoduleReindexing R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem rank_presentation_mono {C : D.ThetaFamilyData} {s K N} {a : normProduct.GlobalChartModel C s K N} (h : PureShimuraBounds2.C.RankPresentation R a) (l : R ≤ R') : PureShimuraBounds2.C.RankPresentation R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, PureShimuraBounds2.K.P.predicate_bound_mono p.2.2 l⟩, ⟨alg_bound_mono q.1 l, q.2⟩, bounded_representation_mono2 u l, fun i => bounded_representation_mono2 (v i) l,
    fun b => ⟨(w b).1, fun i => bounded_representation_mono2 ((w b).2.1 i) l, fun i => bounded_representation_mono2 ((w b).2.2 i) l⟩⟩
theorem monomial_dominance_mono {C : D.ThetaFamilyData} {g : DominatesLogIterates D C} (h : generators6 R g) (l : R ≤ R') : generators6 R' g :=
  let ⟨a, b, c, d, e, f, k⟩ := h
  ⟨bounded_datum_mono a l, b.trans l, small_lie_lattice_mono c l, small_lie_lattice_mono d l, fun i j => alg_bound_mono (e i j) l, f.trans l, fun x y => rank_presentation_mono (k x y) l⟩
theorem height_bound_rat_cast {q : ℚ} (h : flagWeightsSatisfy R q) : flagWeightsSatisfy R (q : ℂ) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem is_algebraic_rat_of_height_bound {z : ℂ} (h : flagWeightsSatisfy R z) : IsAlgebraic ℚ z :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem height_bound_of_growth_and_placement (algebraic_height_properties : K.algebraicHeightProperties) {U : RationalSubspace n} (h : LatticeExpressionJoinBound.hasBoundedSpanningSet R U) (l : R.factorial * R ≤ R') : LinearGroup.SpannedByBounded U R' :=
  h.trans (Submodule.span_le.2 fun x ⟨u, s⟩ => by
    have q := fun i => (algebraic_height_properties R _ (height_bound_rat_cast (s i))).2.2.2.2.2.2 _ rfl
    choose c hc using fun i => Nat.dvd_factorial (x i).den_pos (q i).1
    have f : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
    rw [← inv_smul_smul₀ f x]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨U.smul_mem _ u, fun i => c i * (x i).num, funext fun i => ?_, fun i => ?_⟩)
    · rw [Pi.smul_apply, smul_eq_mul, hc i, matrixCentralizer, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
      push_cast; rfl
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hc i).symm))) (q i).2 (abs_nonneg _)
        (Int.natCast_nonneg _)).trans (by exact_mod_cast l))
theorem le_apply_of_ground_relation2 (g : MonotoneWithAckermannLowerBound F) (R : ℕ) : R ≤ F R := (Setup6.standardProductBasis le_rfl).trans (g.le R)
theorem iterate_le_iter_ninety_nine (g : MonotoneWithAckermannLowerBound F) {k : ℕ} (h : k ≤ 99) : F^[k] R ≤ hxPolar F R := Function.monotone_iterate_of_id_le (le_apply_of_ground_relation2 g) h R
theorem matrix_model_bound_of_integrality (g : MonotoneWithAckermannLowerBound F) (algebraic_height_properties : K.algebraicHeightProperties) {c 𝔱} (h : LatticeExpressionJoinBound.boundedPointAndTorus R D c 𝔱) : M.AdmissibleData3 D c 𝔱 (F R) :=
  ⟨bounded_datum_mono h.1 (le_apply_of_ground_relation2 g R), h.2.1, fun j => alg_bound_mono (h.2.2.2 j.1) (le_apply_of_ground_relation2 g R), height_bound_of_growth_and_placement algebraic_height_properties h.2.2.1
    ((Setup6.up (Setup6.segmentProfile h.1.1 (Setup6.toPoint2 (j := 0) h.1.1 le_rfl) (Setup6.standardProductBasis le_rfl))).trans (g.le R))⟩
theorem perm_apply_eq_of_fixes_torsion {ζ : ℂ} {σ : ℂ ≃+* ℂ} (h : σ ζ = ζ) : ∀ a ∈ adjoin ℚ {ζ}, σ a = a := fun _ ha =>
  (adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2
    (Set.singleton_subset_iff.2 h) ha

theorem environment_bound_of_lie_models {S : Scheme2} (g : MonotoneWithAckermannLowerBound F) (algebraic_height_properties : K.algebraicHeightProperties) (kerFixedField : K.boundedPrimitiveElementStatement) (output : boundedFiberWitnesses) (nm : ∀ D R, isBoundedDatum D R → (S.C D).r 3 ≤ F R)
    (sl : LatticeExpressionJoinBound.BoundedToriAndFrameReductions F) {G : ℕ → ℕ} (model_bound_of_growth_and_coordinates : BoundedLieModelExists G) (shiftedCoordEval : ∀ R, G R ≤ F^[4] R)
    (mod : M.DefiningMatrixHeightBound F S fun R 𝒢 => ∀ a ∈ 𝒢, PureShimuraBounds2.C.RankPresentation R a) (all : M.GoodReductionAndHeckeBounds F S) :
    hasUniformReductionData (hxPolar F) S := fun D R sd hDR => by
  obtain ⟨𝔱, b⟩ := (sl D R sd hDR).1
  have hHeightProps := matrix_model_bound_of_integrality g algebraic_height_properties b
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, ⟨h1, h2, h3⟩, s1, h4, hImageEq, h5, hDepthExpLower, s2, hThreeIter, hFrame, h7, hAuxBound⟩ :=
    mod D _ 𝔱 1 _ hHeightProps one_pos (le_trans (by norm_num) hHeightProps.1.1)
  obtain ⟨l₀, H₀, P₀, m1, hEntry, base_ad_cube_mul_vec, hPullData, hRest⟩ := model_bound_of_growth_and_coordinates D 𝔱 _ hDR b
  have hPack := And.intro base_ad_cube_mul_vec (And.intro hPullData (And.intro (fun i j => is_algebraic_rat_of_height_bound (hEntry i j)) hRest))
  have u := shiftedCoordEval (F R)
  have u0 : F R ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (le_apply_of_ground_relation2 g) (by omega : 0 ≤ 4) _
  have hIterLe : F (F (F R)) ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (le_apply_of_ground_relation2 g) (by omega : 2 ≤ 4) _
  obtain ⟨-, -, ζ, hTraceBounds, -, hAdjoinEq, -⟩ := kerFixedField _ {z | flagWeightsSatisfy (F^[4] (F R)) z} (b.1.1.trans u0) fun _ => id
  have hFixAdjoin := fun (σ : ℂ ≃+* ℂ) (h : σ ζ = ζ) a (ha : a ∈ M.boundedAlgField (F^[4] (F R))) => perm_apply_eq_of_fixes_torsion h a (hAdjoinEq.ge ha)
  have hFixK := fun σ h a (ha : a ∈ K) => hFixAdjoin σ h a (adjoin.mono ℚ _ _ (fun _ y => alg_bound_mono y hIterLe) (hThreeIter ha))
  have t1 : F R ≤ hxPolar F R := iterate_le_iter_ninety_nine (k := 1) g (by omega)
  have hIterLeComp : F (F (F R)) ≤ hxPolar F R := iterate_le_iter_ninety_nine (k := 3) g (by omega)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, hDepthExpLower, h7⟩, l₀, H₀, P₀, hPack⟩, ζ, monomial_dominance_mono ⟨bounded_datum_mono b.1 u0,
    (nm D R sd).trans u0, small_lie_lattice_mono s1 hIterLe, small_lie_lattice_mono m1 u, fun i j => alg_bound_mono (hEntry i j) u, s2.trans hIterLe,
    fun a y => rank_presentation_mono (hFrame a y) hIterLe⟩ (iterate_le_iter_ninety_nine (k := 5) g (by omega)),
    alg_bound_mono hTraceBounds ((Setup6.ack_iterate_mono_index (by omega)).trans ((g.le _).trans (iterate_le_iter_ninety_nine (k := 6) g (by omega)))), fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', hvSpec, w, hwSpec, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := output.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', hvSpec, w, hwSpec, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (hAuxBound p (by omega) w).2 fun a ha hFix => e.lowerTail.2 (by
    have := (v'.fr a).2 ((hwSpec a).1 hFix)
    rwa [hFixK _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(output.2 p e).2.2.1.2, v', hvSpec, hwSpec⟩
  have a := (all D D R sd sd p hp.out (by omega) w.V w.lt w.lt).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, hDepthExpLower, h7⟩, l₀, H₀, P₀, hPack, δ, 𝒜, Φ, ⟨n0, hFixK _ hz, fun i j =>
    hFixAdjoin _ hz _ (subset_adjoin _ _ (alg_bound_mono (hEntry i j) u))⟩, sp, cr, a.1, a.2, hImageEq⟩, rfl, rfl⟩

end BoundedMatrixModels
end PureShimuraBounds2.QuantitativeReduction
