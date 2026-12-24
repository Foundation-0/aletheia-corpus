/- Reading edition
Combines lift independence, étaleness of Hecke transfer maps, and quasiperiodic lift data
to derive unit minors, centralizer properties, and adjusted degree relations between two
lifts of a chart.
-/

import P.PureShimura.Q.QuasiperiodicLiftTransportLemmas
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
import P.PureShimura.C.ChartLiftingAndCosetStatements
import P.PureShimura.C.CrystallinePairRelationAxioms
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.L.LargePrimeQuantifierCombinators
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open Lie (isAutomorphismMatrix)
open Transfer4 (WeightedLieData)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel)
open Ideal (mem_span_singleton)
open PureShimura2.IsPrimrecBoundedIndex (connection_trans)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {α β : SquareMatrix D.n ℚ} {L L' N : ℕ}
  {a a' c : LevelStructure2 e L} {b : LevelStructure2 e L'} {κ κ' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {y y' : Vec2 D.n ℝ} {U V : LocalChart4 e} {γ : IntGL D.n}
def UnitMinorIndependentOfLift : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, TorsionApproximation p A → Lift p φ →
  normProduct.Lift a ψ → IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) → IsUnit (weightOneMinor e.H e.μ ((e.Φ a ψ).map x))
theorem unit_minor_independent_of_lift (ty : ParallelTransportUnique) (complexMatrixEmbedding : LiftAdmissibleAndUnique) : UnitMinorIndependentOfLift := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight ty)) <| forAllLargePrimesEnv_mp complexMatrixEmbedding <| forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ complexMatrixEmbedding _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((complexMatrixEmbedding L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((complexMatrixEmbedding L a m).2 ψ l').1 A _ _ _ _ (PureShimura2.IsPrimrecBoundedIndex.isChartPlace_span_p fact_prime (by omega) pa) (PureShimura2.IsPrimrecBoundedIndex.frobenius_congr_mod_p l l')).2 Y t).2.1
  refine isUnit_of_p_dvd_sub_unit pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← weightMinor_map, ← weightMinor_map, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (pIdeal p A)) = (1 : SquareMatrix _ A).map (Ideal.Quotient.mk (pIdeal p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl)
def QuasiperiodicCentralizerUnit : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ForAllCoprimeLevels e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, QuasiperiodicLift a N a' κ U x x' Γ → fiberTranslationCentralizer a a' x x' Γ ∧
  ∀ φ, normProduct.Lift a' φ → IsUnit (weightOneMinor e.H e.μ ((e.Φ a' φ).map x'))
theorem quasiperiodic_centralizer_unit (w : boundedFiberWitnesses) (hPt : ChartSectionDensityFacts) (h : UnitMinorIndependentOfLift) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (fb : FrobeniusStructureUnique) (cn : InitialStructureAndFrobeniusCriterion) (cm : CommutationTransferAlongCharts) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) : QuasiperiodicCentralizerUnit := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp h <| forAllLargePrimesEnv_mp complexMatrixEmbedding <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight fb)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight cn)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight cm)) <| forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ cm _ cn _ fb _ complexMatrixEmbedding _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := complexMatrixEmbedding _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := complexMatrixEmbedding _ a' m'
  obtain ⟨-, hLocSpec, -, hLocAux, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have hOk := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.frobeniusOnValuationRing U (exists_rat_point_near w _) hLocAux
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, hUSpec, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', hGPrimeSpec, -⟩, hFbAux⟩ := fb _ _ _ hOk U.S I.c.φ x' U.pad I.ok.1.pad.2
  have down2 : U.Lower2 {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ isWeightTriangular e.H e.μ (G'.map z)} := F.down2.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, hRadiusAux, ⟨a1, a2, a3⟩, hEqSpec, hEqAux, hFirstIndexBound⟩ := properties_of_split_gadget mem_roots_map_of_eval_eq_zero c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => iota_injective2 _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.frobeniusOnValuationRing (z.comp I.x) hLocSpec hLocAux
    have v := ((c2 0 I).2 _ _ z Z hLocSpec hLocAux q).1 (lowerTriangular_of_commutesWithCalc a1.1 a2 (diagonal_isWeightLowerTriangular _) (a3 _ ⟨_, l₀, q⟩))
    have v' := hFirstIndexBound _ ⟨_, l₁, uniformization_map hGPrimeSpec v⟩
    have := trans9 (trans9 (a3 _ ⟨_, l₀, uniformization_map g1 v⟩) (torus_weightDiagonal_commutes (N := N) (ν := ν) hr)) (symm13 hEqSpec.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (iota_injective2 e.toLoc) hRadiusAux] at this
    refine ⟨?_, lowerTriangular_of_commutesWithCalc hEqSpec.1 hEqAux (diagonal_isWeightLowerTriangular _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, hSecond, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, hGPrimeSpec⟩
    (isUnit_weightMinor_of_regular (abs_weight_dot_le_one2 e.toTaggedSlotIndex) U.pad.1 (hFbAux _ hGPrimeSpec).1 fun i j r => eq_of_points (exists_rat_point_near w _) hPt down2 fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, hG0Spec, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := trans9 (symm13 u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => gaugeRelation_symm_of_isUnit u (hUSpec _)) g1 (symm13 u g2) φ z _ _ pb l hG0Spec
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ hOk (fun i => connection_trans (gaugeRelation_symm_of_isUnit u (hUSpec _)) (F.fl _ _ _)) hGPrimeSpec
      (trans9 (symm13 u g2) (matrix_eq_of_eval_eq (exists_rat_point_near w _) hPt down2 fun _ _ o => o.1)) φ z _ _ pb l hG0Spec ((k₁ _ hSecond).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (isUnit_det2 u')] at this)
def OverMapsEtale : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ForAllCoprimeLevels e fun a => ForAllCoprimeLevels e fun b => ∀ η g β, SubmoduleModel D p β → Over a b η g β → isEtaleModP p η
theorem over_maps_etale (nb : UniversalChartLiftData) (sp : HeckeTransferCompatibility) : OverMapsEtale := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp nb <| forAllLargePrimesEnv_mp sp <| forAllLargePrimesEnv_of_forall fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let (.intro (b := _) _ ⟨⟨U, x, n, _⟩, _⟩) := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1)
theorem quasiperiodic_lift_properties (w : boundedFiberWitnesses) (hPt : ChartSectionDensityFacts) (auxInput5 : ChartDerivationBasis) (quarterMin : AdmissibleExtension) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (hOrderAux : BaseChangeInvariance) (f1 : QuasiperiodicCentralizerUnit) (mem_roots_map_of_eval_eq_zero : BaseFrameExists) (hc : WitnessAndValuationCriteria) (intervalProjection2 : OverMapsEtale) (up : AdmissibleFamilyCondition) : QuasiperiodicLiftProperties2 := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp complexMatrixEmbedding <| forAllLargePrimesEnv_mp hOrderAux <| forAllLargePrimesEnv_mp f1 <| forAllLargePrimesEnv_mp mem_roots_map_of_eval_eq_zero <| forAllLargePrimesEnv_mp hc <| forAllLargePrimesEnv_mp intervalProjection2 <| forAllLargePrimesEnv_mp up <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ up _ intervalProjection2 _ hc _ ⟨E₀, mem_roots_map_of_eval_eq_zero⟩ _ f1 _ hOrderAux _ complexMatrixEmbedding M hMPos11 a m a' m' N κ U x x' Γ F => by
  have P := adjusted_of_dense_eval w hPt F.down2
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((hOrderAux _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M hMPos11 a m a' m' N κ U x x' Γ F).1, (f1 M hMPos11 a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M hMPos11 a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w hPt auxInput5,
    fun b hb2 c hcAux γ k η g η' g' o o' A _ z ζ hZeta hZetaAux => ?_⟩
  · rw [← u, ← map_val9, eq_of_points (exists_rat_point_near w _) hPt F.down2 (g := 0) fun v s ⟨α, y, o, t⟩ => iota_injective2 _ ((map_val9 (e.ι.comp v) _ _ _ _ f).trans (by
      rw [section_comp_base_eq_iota s, h α y _ _ _ (properties_of_split_gadget mem_roots_map_of_eval_eq_zero hMPos11 m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, hThird, h4⟩ := quarterMin p _ _ U.S η fact_prime ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ (intervalProjection2 M hMPos11 c hcAux M hMPos11 a' m' η g 1 primeToP_translate_one o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ hZeta hZetaAux
  have hm : harm U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w hPt auxInput5 hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := complexMatrixEmbedding _ c hcAux
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, hThird, ?_⟩
  rw [← hThird] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, inv_map (isUnit_det2 g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.down2.mono fun s _ ⟨α, r, q, t⟩ => ⟨castMap2 γ * α, r, invariantFamily_congruence_mul k q, ?_⟩, fun φ φ' d => connection_trans (connection_trans (F'.fl φ (.id _) d)
    (gaugeRelation_symm_of_isUnit u (gaugeRelation_of_over (k₀ _ l₀).1 o h1 y φ₀ _ d))) (gaugeRelation_of_over (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c hcAux η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine splitGadget_translate h3 l k o' (splitGadget_of_over h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (isUnit_det2 u), Matrix.map_mul] at t)
theorem lift_difference_adjusted (w : boundedFiberWitnesses) (hPt : ChartSectionDensityFacts) (coordForm : QuasiperiodicLiftProperties2) (on : TaggedIndexCharacterization) : LiftDifferenceAdjusted := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp coordForm <| forAllLargePrimesEnv_mp on <|
    forAllLargePrimesEnv_of_forall fun D C p _ e _ h3 _ on _ coordForm M hMPos11 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine adjusted_of_dense_eval w hPt (F₁.down2.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (coordForm M hMPos11 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (section_comp_base_eq_iota s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, hTauSpec, -, -, -, hTauAux⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := exists_congruence_adjust_gadget (fun _ => entry_bound_one_of_mem_levelSet k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [onChart_matrix_unique h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨gadget_eqv_one_mod_three l k₁ t, M, hMPos11, a, m, a₁, m₁, U, x, x₁, _, F₁.mono_level (sameValueAt_symm t2), z, s, splitGadget_congr (sameValueAt_symm t2) t⟩
    ⟨gadget_eqv_one_mod_three l k₂ t₂, M, hMPos11, a, m, a₂, m₂, U, x, x₂, _, F₂.mono_level (sameValueAt_symm s2), z, s, splitGadget_congr (sameValueAt_symm s2) t₂⟩
    M hMPos11 a₁ m₁ M hMPos11 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [rational_action_mul, translate_translate_basepoint_eq hTauSpec hTauAux] at v₂
  refine ⟨castMap2 γ, _, basepoint_compatible_of_congruence cd hb' k, height_of_mem_congruence k, ?_, E₁, E₂, translate_translate_basepoint_eq hTauSpec hTauAux ▸ v₁, v₂, ?_⟩
  · have := congr_mul_right (congruent_one_zero_iff.1 k₁.2.2) (sameValueAt_trans (congruentMod_mul_left (fun _ => entry_bound_one_castInt γ) (sameValueAt_symm t2)) (adelic_map_mul (p := p) (castMap2 γ) α ▸ s2))
    rwa [mul_assoc, gen_mul_inv h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : EnvironmentMatrix e => z * ratMatrixToComplex α⁻¹) w₂
    simp only [rat_cast_int_matrix_mulVec, Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this)
end PureShimura2.FrobeniusChartsAndTransfer
