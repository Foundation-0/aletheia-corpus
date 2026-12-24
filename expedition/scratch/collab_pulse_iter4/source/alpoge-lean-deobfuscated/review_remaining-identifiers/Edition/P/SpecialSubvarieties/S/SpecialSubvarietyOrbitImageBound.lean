/- Reading edition
Bounds the complexity of theta images of Hecke orbits of special subvarieties. It uses
affine realizations by subdata, invariance under change of basis, and bounded admissible
translations.
-/

import P.SpecialSubvarieties.H.HBranchStatementInterfaces
import P.Shimura.M.MixedShimuraInputPackages
import P.PureShimura.C.CellProjectionsAndSlTwoFrames
import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.S.SubspaceHeightBounds
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ShimuraComponentBounds.H.IntegralSpansAndAdjointDegrees
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup.EffectiveHeightBounds4 PureShimuraBounds2 PureShimuraBounds2.K
open Siegel2 (NonzeroScalarProportional)
variable {D H : Datum2} {U : RationalSubspace D.n} {R R' : ℕ}

theorem isBoundedDatum_mono9 (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, fun i => AlgebraicHeight.alg_bound_mono (h.2.2 i) l⟩
theorem affine_image_change_basis {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : Vec2 D.n ℝ} {W : Set (Vec2 D.n ℝ)} (unitaryLieAlgebra : D.Sub U) (w : W ⊆ D.X)
    (lie : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (hFlatRep : LinearMap.range φ.mulVecLin = D.shiftDerivation U) (hz : z ∈ project2 (U ⊓ D.lieCenter U))
    (im : (fun x => realMatrix φ *ᵥ x + z) '' H.X = W) : ad D.L ℝ z * realMatrix φ = 0 ∧ ∀ (H' : Datum2) β β', H'.Hom H β → H.Hom H' β' → β * β' = 1 →
      PureShimuraBounds2.SymplecticGrowth H' D (φ * β) z ∧ (fun x => realMatrix (φ * β) *ᵥ x + z) '' H'.X = W := by
  have c : ad D.L ℝ z * realMatrix φ = 0 := Matrix.ext_of_mulVec_single fun i => by
    have m : realMatrix φ *ᵥ Pi.single i 1 ∈ project2 ((⊤ : RationalSubspace H.n).map φ.mulVecLin) := (map_real_span_mem φ).ge ⟨_, mem_realSpan_top, rfl⟩
    rw [Submodule.map_top, hFlatRep] at m
    rw [← mulVec_mulVec, ad_mul_vec_antisymm, zero_mulVec, mem_realSpan_centralizer_iff.1 (realSpan_inf.le hz).2 _ (PrimeFiltrationFamily.lie_image_span_mono (Submodule.span_le.2 (by
      rintro _ ⟨x, a, x', b, rfl⟩; exact unitaryLieAlgebra x a x' b)) m), neg_zero]
  have le : D.partner z ≤ U ⊓ D.lieCenter U := sInf_le ⟨fun x a x' b => by rw [mem_centralizer_iff2.1 b.2 x a.1]; exact zero_mem _, hz⟩
  refine ⟨c, fun H' β β' h h' e => ?_⟩
  have i : (fun x => realMatrix (φ * β) *ᵥ x + z) '' H'.X = W := by
    rw [← im]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨realMatrix β *ᵥ x, h.2 x m, by simp only [ratMatrixToReal_mul, mulVec_mulVec]⟩
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨realMatrix β' *ᵥ x, h'.2 x m, by simp only [mulVec_mulVec, ← ratMatrixToReal_mul, Matrix.mul_assoc, e, Matrix.mul_one]⟩
  refine ⟨⟨fun x => ?_, ⟨by rw [ratMatrixToReal_mul, ← Matrix.mul_assoc, c, Matrix.zero_mul], Submodule.span_eq_bot.2 ?_⟩,
    fun x m => w (i.le ⟨x, m, rfl⟩)⟩, i⟩
  · rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, lie, mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨x, a, x', b, rfl⟩
    exact mem_centralizer_iff2.1 (le b).2 x (le a).1

variable {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F)
include g
theorem commutant_bound_of_pow_sub (nm : ExplicitInequalities2 F S) {α z} (sh : isBoundedDatum H R) (sd : isBoundedDatum D R) (a : ReducedFourVertexData R α) (b : hasBoundedCoords ℝ R z) (m : PureShimuraBounds2.SymplecticGrowth H D α z) :
    coeffBound2 (F^[9] R) fun p => ∃ x ∈ (fun x => realMatrix α *ᵥ x + z) '' H.X, NonzeroScalarProportional ((S.C D).θ 3 x) p := by
  have l : logT 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) ((S.C H).r 3) 1 := ⟨(nm.nm H 3 R sh l).r⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) ((S.C D).r 3) 1 := ⟨(nm.nm D 3 R sd l).r⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) (F R) 1 := ⟨le_rfl⟩
  have := equivalenceExtension.scaleOfGrowthBound everyAtom.complex_equivalence_extension g sd.1
  have d := nm.inducedMap H D α z 3 3 R sh sd l l a b m
  have e (p) : (∃ x ∈ (fun x => realMatrix α *ᵥ x + z) '' H.X, NonzeroScalarProportional ((S.C D).θ 3 x) p) ↔
      ∃ q, scaledThetaPairs H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (realMatrix α *ᵥ y + z)) (q, p) :=
    ⟨by rintro ⟨_, ⟨x, m, rfl⟩, t, n, rfl⟩; exact ⟨_, x, m, 1, t, one_ne_zero, n, rfl⟩,
      fun ⟨_, x, m, _, t, _, n, e⟩ => ⟨_, ⟨x, m, rfl⟩, t, n, congrArg Prod.snd e⟩⟩
  simp only [e]
  generalize scaledThetaPairs H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (realMatrix α *ᵥ y + z)) = G at d
  exact ((IsBoundedDefinable.ex (S := fun _ p q => G (q, p)) (h := (IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g sd.1) d).comp _ (fun p : _ × _ => (p.2, p.1)) _)).up
    (j := 9) (by decide)).h
theorem point2 (logDetDefect : ValuationMatrixBounds.DefinableBasicSetsAtPeriodPoints F) (sd : isBoundedDatum D R) {y n v} (a : D.IsAdmissibleExtension U y) (p : D.IsCellProjection U n v) (hn : n ≤ R) (hWitness : ∀ i j, |v i j| ≤ R) :
    ∃ y', D.IsAdmissibleExtension U y' ∧ hasBoundedCoords ℝ (F^[10] R) y' := by
  have : DomainSizeBound (scaleOfGrowthBound g sd.1) D 0 := ⟨sd⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) n 0 := ⟨hn⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) (F R) 1 := ⟨le_rfl⟩
  have hh (i j) : levelPowerOperator (scaleOfGrowthBound g sd.1) (v i j).natAbs 0 := .abs2 (hWitness i j)
  have : IsBoundedDefinable realOrder (scaleOfGrowthBound g sd.1) (fun _ (p : Vec2 D.n ℝ × Unit) => p.1 ∈ D.X) 3 :=
    ((IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g sd.1) (logDetDefect D R (F R) sd le_rfl).2.1).comp _ (fun p : _ × Unit => p.1) _).up (by decide)
  obtain ⟨y', ⟨m, e⟩, b⟩ := (ValuationMatrixBounds.real_bounded_witness ((scaleOfGrowthBound g sd.1).exists_model_with_given_periods 9) (le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) _ 9)
    (S := fun x => x ∈ D.X ∧ v.map (Int.cast : ℤ → ℝ) *ᵥ x = (n : ℝ) • x) (predicate_bound_of_prod_unit (scaleOfGrowthBound g sd.1) 9) ⟨a.1, hStep16 p (compatible_of_admissible a) a.2.2⟩).1
  exact ⟨y', ⟨m, a.2.1, ((project2 U).smul_mem_iff (projection_zero_of_neg_eigenvector p).ne').1 (e ▸ weight_polynomial_matrix_bound p y')⟩, fun i => AlgebraicHeight.alg_bound_mono (b i)
    ((aLeM g (n := 1) (by decide) _).trans ((scaleOfGrowthBound g sd.1).succ_of_scale_by_q 9).ge)⟩
theorem coeffBound_orthogonal_theta_of_admissible (hbStep : SubdatumRealization) (nm : ExplicitInequalities2 F S) (sub : LatticeExpressionJoinBound.BoundedSubdatumBasis F) (logDetDefect : ValuationMatrixBounds.DefinableBasicSetsAtPeriodPoints F) (sd : isBoundedDatum D R) {y n v} (a : D.IsAdmissibleExtension U y) (p : D.IsCellProjection U n v)
    (hn : n ≤ R) (hWitness : ∀ i j, |v i j| ≤ R) : coeffBound2 (F^[29] R) fun z => ∃ x ∈ D.subspaceSlice U y, NonzeroScalarProportional ((S.C D).θ 3 x) z := by
  obtain ⟨y', a', b⟩ := point2 g logDetDefect sd a p hn hWitness
  rw [show D.subspaceSlice U y = D.subspaceSlice U y' from Set.ext fun x => and_congr_right fun _ =>
    ((project2 U).sub_mem_iff_left a.2.2).trans ((project2 U).sub_mem_iff_left a'.2.2).symm]
  obtain ⟨H, φ, rk, lie, hFlatRep, z, im⟩ := hbStep D U y' a'
  obtain ⟨c, k⟩ := affine_image_change_basis (W := D.subspaceSlice U y') a.2.1 (fun _ => And.left) lie hFlatRep z im
  have hSpanCondition : LatticeExpressionJoinBound.hasBoundedSpanningSet R U := le_of_basis_mem p (compatible_of_admissible a) fun i => Submodule.subset_span ⟨(p.2 _).1, fun j => by
    rw [matrixCentralizer, show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact AlgebraicHeight.of_int_cast_abs_le (hWitness j i) (le_trans (by decide) sd.1)⟩
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (scaleOfGrowthBound g sd.1).up l
  have s1 := isBoundedDatum_mono9 sd (u (Nat.zero_le 10))
  obtain ⟨H', β, β', φ', hBeta, hBetaOther, e1, -, hSubSpec, sh, hSubBound, e, -⟩ := sub D H (F^[10] R) φ y' ⟨s1.1, s1.2.1⟩ rk lie
    (hFlatRep ▸ LatticeExpressionJoinBound.hasBoundedSpanningSet.mono (u (i := 2) (by decide)) (LatticeExpressionJoinBound.PeriodDomainPowers.derived_bounded g ⟨sd.1, sd.2.1⟩ hSpanCondition)) (fun i => b (i, ())) c
  rw [← Function.iterate_succ_apply' F] at sh hSubBound
  obtain ⟨m, w⟩ := k H' β β' hBeta.2.2 hBetaOther.2.2 e1
  have q : ReducedFourVertexData (F^[11] R) (φ * β) := e ▸ fun i j => P.height_bound_map (Int.castRingHom ℚ) (hSubBound i j)
  rw [show realMatrix φ *ᵥ H.y₀ = realMatrix (φ * β) *ᵥ H'.y₀ by rw [ratMatrixToReal_mul, ← mulVec_mulVec, ← hSubSpec]; rfl] at m w
  generalize φ * β = α at m w q
  have : DomainSizeBound (scaleOfGrowthBound g sd.1) H' 11 := ⟨sh⟩
  have : smallCols ℝ (scaleOfGrowthBound g sd.1) y' 10 := ⟨b⟩
  have := smallCols.exists_lattice_matrix_factorization (s := scaleOfGrowthBound g sd.1) (j := 11) q
  rw [← w, show 29 = 9 + 20 from rfl, Function.iterate_add_apply]
  exact commutant_bound_of_pow_sub g nm (isBoundedDatum_mono9 sh (u (by decide))) (isBoundedDatum_mono9 sd (u (Nat.zero_le _))) (fun i j => AlgebraicHeight.alg_bound_mono (q i j) (u (by decide)))
    (K.degreeBlock (scaleOfGrowthBound g sd.1) 20) m
theorem special_orbit_image_bound (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (hbStep : SubdatumRealization) (nm : ExplicitInequalities2 F S) (re : PureShimuraBounds2.AdaptedPolynomialBasis F) (sub : LatticeExpressionJoinBound.BoundedSubdatumBasis F) (logDetDefect : ValuationMatrixBounds.DefinableBasicSetsAtPeriodPoints F) :
    OrbitCountingBound2 F^[33] S := fun D R sd U y a ⟨n, hn, d⟩ => by
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (scaleOfGrowthBound g sd.1).up l
  obtain ⟨γ, hγ, q⟩ := (re D R sd).1 y a.1
  have t {γ} (m : γ ∈ D.level2 3) := (((lv D 3).1 γ).1 m).1
  obtain ⟨o, w, -⟩ := PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 (t hγ) (compatible_of_admissible a)
  obtain ⟨v, p⟩ := ((overflow_le_bucket_capacity D _ _ o).2.1 n).1 (PrimeFiltrationFamily.projection_level_map_aut (t hγ) d)
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) n 0 := ⟨hn⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) (F (F R)) 2 := ⟨le_rfl⟩
  have k := coeffBound_orthogonal_theta_of_admissible g hbStep nm sub logDetDefect (isBoundedDatum_mono9 sd (u (Nat.zero_le 4))) (y := act2 γ y) ⟨o.1, o.2.1, (map_real_span_mem _).ge ⟨y, a.2.2,
    congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) y⟩⟩ p (hn.trans (u (Nat.zero_le 4))) fun i j =>
      ((re D _ (isBoundedDatum_mono9 sd (u (Nat.zero_le 1)))).2.1 _ _ n v q o p i j).trans (by exact_mod_cast le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) (F (F R) * n ^ 2) 4)
  rw [← Function.iterate_add_apply, ← w] at k
  suffices i : ∀ z, (∃ x ∈ act2 γ '' D.subspaceSlice U y, NonzeroScalarProportional ((S.C D).θ 3 x) z) ↔ ∃ x ∈ PureShimura2.orbitSet (D.level2 3) (D.subspaceSlice U y), NonzeroScalarProportional ((S.C D).θ 3 x) z from
    fun _ _ _ _ e h => (i _).1 (k _ _ _ _ e ((i _).2 h))
  refine fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, m, rfl⟩, r⟩
    exact ⟨_, ⟨γ, hγ, x, m, rfl⟩, r⟩
  · rintro ⟨_, ⟨δ, hδ, x, m, rfl⟩, s, s0, rfl⟩
    obtain ⟨r, hRatio, e⟩ := (((S.C D).base 3 (by decide) dvd_rfl).1.sep _ ((t hγ).2.le ⟨x, m.1, rfl⟩) _ ((t hδ).2.le ⟨x, m.1, rfl⟩)).2
      ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), by rw [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right]⟩
    exact ⟨_, ⟨x, m, rfl⟩, s * r, mul_ne_zero s0 hRatio, by rw [e, smul_smul]⟩
omit g
theorem assembly_of_lie_inputs (x : MixedShimura3.LieAndAnalyticInputs) : OrbitCountingStatement := fun hbStep _ _ g nm re sub logDetDefect D R sd U y a d =>
  P.predicate_bound_mono (special_orbit_image_bound g x.lv x.overflow_le_bucket_capacity x.map_arithmeticAction2 hbStep nm re sub logDetDefect D R sd U y a d) ((scaleOfGrowthBound g sd.1).up (i := 33) (j := 99))
end ShimuraComponentBounds.H.IntegralSpansAndAdjointDegrees
