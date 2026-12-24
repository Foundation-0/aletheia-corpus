/- Reading edition
Proves compatibility of Hecke transfers with charts by refining the core uniqueness
structure and combining finiteness, étale extension, and Noetherian chart inputs.
-/

import P.PureShimura.C.CoverCompositionAndEtaleness
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniversalChartLiftAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.N
open Matrix LatticeModel LatticeModel.TriBits LatticeModel.K
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over)
open MvPolynomial (eval₂Hom)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L L' L'' d : ℕ} {a : LevelStructure2 e L} {b : LevelStructure2 e L'} {c : LevelStructure2 e L''}
  {α β : SquareMatrix D.n ℚ} {T : LocalChart4 e} (κ : X.KeyAssumptions e)
include κ
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
omit κ ha hb o
theorem hecke_transfer_compatibility (output : boundedFiberWitnesses) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (e3 : ChartDerivationBasis) : HeckeTransferCompatibility := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( (core_structure_of_uniqueness output).mono fun {D _ p _} e κ M hCoprime19 a ha M' cM' b hb => by
  have w := exists_rat_point_near output e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨etale_of_over κ ha hb o, (map_ringHom2 (X.over_automorphism o) x).1, isWeightTriangular_map (X.over_lowerTriangular o) x,
    (Witness.exists_frobeniusLift e ha).elim fun _ l => gaugeRelation_of_over (Witness.selectedChart_withinBounds e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.lifted_frames_pullback_intertwined ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb hPairAux u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.on_over_transport κ.monic_relation_bound (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (hCoprime19.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := cast_val_of_dvd κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, hPoint, q⟩ := standardProductBasis (W := e.W) quarterMin w.1 ⟨b.eq_one_of_pow_eq_one_of_reduction, b.torsion_bound_of_projection_inputs⟩ b.intervalProjection2
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := quarterMin p _ _ U.S η w.1 ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ (etale_of_over κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := quarterMin p _ _ B₁ π₀ w.1 V.pad ((e3 p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (hPoint i)).symm.trans (hPairAux.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, hMapAux, rfl⟩ := composeLeft (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.comp_j_eq w₃).symm.trans s, o, o', hm, hMapAux, ?_, ?_, etale_coord_comp κ m m X.over_refl e3 t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert etale_coord_comp κ m hb o' e3 t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (hPairAux.1 i))).symm)
end PureShimura2.FrobeniusChartsAndTransfer.N
