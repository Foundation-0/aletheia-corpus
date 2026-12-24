/- Reading edition
Defines power of two constraints, agreement criteria, and base descent properties for
lifted charts, proves each from supporting hypotheses, and combines them to establish the
Hensel lifting statement.
-/

import P.PureShimura.T.TaggedSlotTransferAndGramBounds
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.Q.QuasiperiodicLiftConsequences
import P.PureShimura.P.PowerOfTwoConstraintsUniform
import P.PureShimura.U.UnitSubobjectRegularity
import P.PureShimura.C.ConnectionUniquenessProofs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.ChartAmalgamation
open Matrix LatticeModel LatticeModel.K LatticeModel.TriBits centralizerSet
open Lie (isAutomorphismMatrix)
open MvPowerSeries (C constantCoeff)
open Ideal.Quotient (mk)
section
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L N k : ℕ} {a b : LevelStructure2 e L} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {U V T : LocalChart4 e}
  {φ : a.R →+* a.R} {I : inductionData a U φ k} {n : MatrixGroup e}
end
def LiftPowerTwoConstraints : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 10)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ (r : IsRegularCoweight e.toLoc) N, forAllLiftStructures e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∀ b κ V π y g, TaggedSlotIndex N b κ I n V π y g → ∀ (f : U.S →+* LatticeModel.FormalCoordinateData 1 e.W) (F : V.S →+* r.O), f.comp U.j = C → F.comp π = r.ι.comp f →
    FixesLowVectors r.ρ (F.comp y) → PowerOfTwoConstraints π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
theorem lift_power_two_constraints_of_axioms (w : boundedFiberWitnesses) (levelSubgroupEtaleReduction_holds : LevelSubgroupEtaleReduction) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (hOrderAux : BaseChangeInvariance) (cn : InitialStructureAndFrobeniusCriterion) (coordForm : QuasiperiodicLiftProperties2) (hc : WitnessAndValuationCriteria) (ld : PowerOfTwoConstraintsHold) : LiftPowerTwoConstraints := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp complexMatrixEmbedding <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight PureShimura2.IsPrimrecBoundedIndex.frobeniusStructureUnique_holds)) <| forAllLargePrimesEnv_mp hOrderAux <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight cn)) <| forAllLargePrimesEnv_mp coordForm <| forAllLargePrimesEnv_mp hc <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc ld) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight unit_subobject_regular)) <|
    forAllLargePrimesEnv_of_forall fun D _ p _ e _ _ _ unit_subobject_regular _ ld _ hc _ coordForm _ cn _ hOrderAux _ fb _ complexMatrixEmbedding r N M hMPos11 a m U φ I l _ n hn b κ V π y g ⟨m', _, hm, hInLattice3, F⟩ f Z hf hFProp pairing2 => by
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := complexMatrixEmbedding _ b m'
  have ok := ((complexMatrixEmbedding _ a m).2 _ l).1
  have hLevelLeft := (k₁ _ l₁).1
  obtain ⟨I', pl⟩ := ((cn _ _ _ ok e.W rfl e.frobeniusOnValuationRing U (exists_rat_point_near w _) (w.2 p _).2.2.2.1).2 _ I).1 V π hm
  obtain ⟨P, hP2, cm, -⟩ := coordForm M hMPos11 a m b m' N κ V _ _ _ F
  obtain ⟨n1, neg_one_zpow_mul_self3⟩ := (unit_subobject_regular _ (exists_rat_point_near w _).2.1).2 _ _ n hn
  have := PowerSeriesFrobeniusLifts.hermitianDomain2 r
  have := PowerSeriesFrobeniusLifts.charZero_of_field r
  have i := IsFractionRing.injective r.O (FractionRing r.O)
  have := charZero_of_injective_algebraMap i
  have hOrderAux := hOrderAux _ N a m b m' κ _ V.j
  obtain ⟨A1, A2, -⟩ := (hc M hMPos11 a m b m' N κ).2 (FractionRing r.O) _ _ _ _
    (((hOrderAux _ _ _).1 _ ((algebraMap _ _).comp Z)).1 (((hOrderAux _ _ _).2 P).2.1 V.pad).1)
  have z : ∀ c, (Z.comp (π.comp I.x)) c ∈ r.ι.range := fun c => ⟨_, (DFunLike.congr_fun hFProp _).symm⟩
  have fl := F.fl
  have hRangeMap := algebraic_of_mul_algebraic (Z := r.ι.range) (β := r.ι.comp f) (g := g.map Z) (k := n.map U.j * I.e) (fun c => ⟨_, rfl⟩) (by
    rw [det_mul, map_mul, RingHom.map_det]
    exact ((neg_one_zpow_mul_self3 _ ((r.ι.comp f).comp U.j) r.of_boundedStrip.1.1).mul ((isUnit_det2 I.fr.1.1.1).map _).isRegular).ne_zero) fun s t => by
      rw [← hFProp, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul, Matrix.map_mul (f := π), hLow5 hm, ← mul_assoc]
      exact isAlgebraic_of_injective_algebraMap i z (A2 s t)
  rw [← pl.2.2.1] at hP2 cm fl
  rw [← pl.2.1] at cm fl
  obtain ⟨⟨⟨u, -⟩, -⟩, alpha_add_three_le_two_pow_I_two, hFrameAux, G, g1, g2⟩ := I'.fr
  have ignoreExtra := I'.ok.1.pad.2
  obtain ⟨⟨G', hGPrime, -⟩, -⟩ := fb _ _ _ hLevelLeft V.S I'.c.φ y V.pad ignoreExtra
  have q := mul_nonsing_inv_cancel_right _ (g * n.map V.j) (isUnit_det2 u)
  exact ld r _ _ _ _ _ U V N I I' π n hn y g G' f Z ok hLevelLeft (levelSubgroupEtaleReduction_holds p _ b.R b.t ⟨b.eq_one_of_pow_eq_one_of_reduction, b.torsion_bound_of_projection_inputs⟩ b.intervalProjection2) pl hInLattice3
    (weightLowerTriangular_of_mul_right (isWeightTriangular_map n1 _) (neg_one_zpow_mul_self3 _ _ V.pad.1) (weightLowerTriangular_of_mul_right alpha_add_three_le_two_pow_I_two (isUnit_det2 u).isRegular hP2)) (fun d => q ▸ PureShimura2.IsPrimrecBoundedIndex.connection_trans (gaugeRelation_symm_of_isUnit u (hFrameAux d)) (fl φ φ₁ d)) hGPrime
    (q ▸ trans9 (symm13 u g2) (g' := g * n.map V.j * I'.e) (cm V.S _ (.id _) G G' V.pad ignoreExtra ⟨φ, l, g1⟩ ⟨φ₁, l₁, hGPrime⟩)) hf hFProp pairing2
    (fun s => isAlgebraic_of_injective_algebraMap i z (A1 s)) hRangeMap)
def LiftAgreementCriterion : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 28)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ N k, forAllLiftStructures e k fun I => ∀ n b κ V π y g, TaggedSlotIndex N b κ I n V π y g → ∀ z ∈ V.coefficientSpace,
  ∀ z' : V.S →+* e.W, z.comp π = z'.comp π → (∀ i f, normProduct.ThetaRatioCoordinates b i f → ∀ l, z (y (f l)) = z' (y (f l))) ∧
    ((∀ r, (p : e.W) ∣ z (y r) - z' (y r)) → z.comp y = z'.comp y ∧ g.map z = g.map z')
theorem lift_agreement_of_axioms (w : boundedFiberWitnesses) (quarterMin : AdmissibleExtension) (auxInput5 : ChartDerivationBasis) (hPt : ChartSectionDensityFacts) (hOrderAux : BaseChangeInvariance) (coordForm : QuasiperiodicLiftProperties2) (slotDegree : LiftDifferenceAdjusted) (sp : AdjustedDegreeRigidity) : LiftAgreementCriterion := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp hOrderAux <| forAllLargePrimesEnv_mp coordForm <| forAllLargePrimesEnv_mp slotDegree <| forAllLargePrimesEnv_mp sp <|
    forAllLargePrimesEnv_of_forall fun D _ p _ e _ h3 _ sp _ slotDegree _ coordForm _ hOrderAux N k M hMPos11 a m U φ I _ _ n b κ V π y g s z hz z' e1 => by
  obtain ⟨T, ρ, ρ', h1, h2, h4, x⟩ := pairing5 (exists_rat_point_near w _) quarterMin auxInput5 s.2.2.1 s.2.2.1
  have scale2 := (exists_rat_point_near w e.toLoc).2.1
  obtain ⟨v, rfl, rfl⟩ := x _ z z' scale2.2 e1.symm
  obtain ⟨-, -, -, ⟨u, -⟩, s1⟩ := tagged_slot_comp w hPt auxInput5 s h1
  obtain ⟨m', k', -, ⟨u', -⟩, s2⟩ := tagged_slot_comp w hPt auxInput5 s h2
  have q := nonsing_inv_mul_cancel_right _ (g.map ρ') (isUnit_det2 u)
  rw [h4, ← q, mul_assoc, mul_assoc, ← mul_assoc (g.map ρ)] at s2
  have P := ((hOrderAux _ 0 b m' b m' _ _ _ _ _ _).2 (slotDegree M hMPos11 a m b m' b m' N κ k' κ k' T _ _ _ _ _
    (u'.mul (isUnit_nonsing_inv_iff.2 u)) s1 s2)).1 _ v
  obtain ⟨cartanForm_map_one, _, c, c', complement_mul_add, hCoeffPair⟩ := sp M hMPos11 b m' e.W (v.comp T.j) scale2 _ (levelSet_mul_mem k' (levelSet_inv_mem h3 k'))
  refine ⟨fun i f cf l => ?_, fun d => ?_⟩
  · have o : ∀ z ∈ V.coefficientSpace, z (y (f i)) = 1 := fun z hz => by
      obtain ⟨α, _, -, -, -, _, _, -, o, -⟩ := (coordForm M hMPos11 a m b m' N κ V _ _ _ s.2.2.2.2).2.2.2.2.1 _ (section_comp_base_eq_iota hz)
      exact iota_injective2 e.toLoc ((Subtype.ext (((cf _ _ _ o).2 i).trans (div_self (cf _ _ _ o).1.2.1))).trans (map_one _).symm)
    exact ((congrArg (_ * ·) (o _ ((h2.comp_j_eq v).trans ((h1.comp_j_eq v).symm.trans hz)))).trans (mul_one _)).symm.trans
      ((cartanForm_map_one b m' _ _ _ i f i f P cf cf l i).trans ((congrArg (· * _) (o _ hz)).trans (one_mul _)))
  · obtain ⟨r1, r2, -⟩ := hCoeffPair _ _ _ P (isUnit_of_p_dvd_sub_unit scale2.2 isUnit_one (firstErrorBound complement_mul_add d)) inferInstance
    refine ⟨r1, Eq.trans ?_ (congrArg (Matrix.map · v) q)⟩
    beta_reduce
    rw [Matrix.map_mul, r2, one_mul]
    rfl)
def LiftDescendsToBase : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 29)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ N, forAllLiftStructures e (4 * N + 1) fun {_ _ U _} I => U.Db → ∀ n ∈ PeriodData p e.H e.μ e.frobeniusOnValuationRing N,
  ∀ b κ V π y g, TaggedSlotIndex N b κ I n V π y g → Nontrivial V.S → (∀ r, ∃ v, (p : V.S) ∣ y r - π v) → ∃ y g, TaggedSlotIndex N b κ I n U (.id _) y g
theorem lift_descends_of_axioms (w : boundedFiberWitnesses) (auxInput5 : ChartDerivationBasis) (hPt : ChartSectionDensityFacts) (hFiber6 : FieldEnlargementBound) (hFlatRep : LiftDataExists) (ar : SectionExtensionToPowerSeries) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (hf : UnitMinorIndependentOfLift) (scale2 : LiftPowerTwoConstraints) (coordinate_agreement_of_inputs : LiftAgreementCriterion) : LiftDescendsToBase := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc hFlatRep) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc ar) <| forAllLargePrimesEnv_mp complexMatrixEmbedding <| forAllLargePrimesEnv_mp hf <| forAllLargePrimesEnv_mp scale2 <| forAllLargePrimesEnv_mp coordinate_agreement_of_inputs <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight PureShimura2.IsPrimrecBoundedIndex.frobeniusStructureUnique_holds)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight unit_subobject_regular)) <|
    forAllLargePrimesEnv_of_forall fun D _ p _ e _ _ _ unit_subobject_regular _ fb _ coordinate_agreement_of_inputs _ scale2 _ hf _ complexMatrixEmbedding _ ar _ ⟨r⟩ N M hMPos11 a m U φ I l nb d n hn b κ V π y g s hSProp h => by
  have W := exists_rat_point_near w e.toLoc
  have hm := s.2.2.1
  have st := (((hPt p _ _ U W).2 V π hm).2.2.1 d hSProp).1
  have inj := injective_of_saturated_of_regular st U.pad V.pad.1
  have key : ∀ u ∈ Set.range y ∪ {u | ∃ i j, u = g i j}, u ∈ π.range := fun u hu => (hFiber6 p _ _ U W V π u hm d hSProp).2 (fun z hz z' e1 => by
    obtain ⟨cartanForm_map_one, complement_mul_add⟩ := (coordinate_agreement_of_inputs N _ M hMPos11 a m U φ I l nb n b κ V π y g s z hz z' e1).2 fun r => (h r).elim fun v c => by
      have := dvd_sub (p_dvd_map_of_p_dvd z c) (p_dvd_map_of_p_dvd z' c)
      rwa [map_sub, map_sub, show z (π v) = z' (π v) from DFunLike.congr_fun e1 v, sub_sub_sub_cancel_right] at this
    rcases hu with ⟨r, rfl⟩ | ⟨i, j, rfl⟩
    exacts [DFunLike.congr_fun cartanForm_map_one r, congrFun₂ complement_mul_add i j]) fun z hz => by
      obtain ⟨f, F, f1, rfl, hCombined3⟩ := ar r _ U V π hm d hSProp z hz
      refine powerConstraints_singleton hu (scale2 r N M hMPos11 a m U φ I l nb n hn b κ V π y g s f F f1 hCombined3 (fixesLowVectors_iff_dvd.2 fun c => (h c).elim fun v t => ⟨f v, ?_⟩))
      have := p_dvd_map_of_p_dvd F t
      rwa [map_sub, show F (π v) = r.ι (f v) from DFunLike.congr_fun hCombined3 v] at this
  obtain ⟨y, rfl⟩ := exists_factor_of_range π inj y fun r => key _ (.inl ⟨r, rfl⟩)
  choose g₀ hg using fun i j => key _ (.inr ⟨i, j, rfl⟩)
  obtain rfl : (of g₀).map π = g := Matrix.ext hg
  obtain ⟨m', k', -, hInLattice3, F⟩ := s
  rw [← hLow5 hm, ← Matrix.map_mul, ← Matrix.map_mul] at F
  obtain ⟨-, δ, hδ, -⟩ := auxInput5 p _ _ V W
  obtain ⟨⟨⟨u, -⟩, -⟩, alpha_add_three_le_two_pow_I_two, -, G, g1, g2⟩ := I.fr
  obtain ⟨⟨⟨-, ignoreExtra⟩, -⟩, -, t, t1, -, t2⟩ := I.ok
  refine ⟨y, of g₀, m', k', harm.refl4, lift_exists (unit_subobject_regular _ U.pad).1 inj hInLattice3, ⟨nb, fun ψ l' => hf _ a m U.S _ I.x G ψ U.pad ignoreExtra l' ⟨φ, l, g1⟩
    (isUnit_weightMinor_of_regular (abs_weight_dot_le_one2 _) U.pad.1 ((fb _ _ _ ((complexMatrixEmbedding _ a m).2 _ l).1 U.S _ I.x U.pad ignoreExtra).2 G g1).1
      (lowerTriangular_of_commutesWithCalc u alpha_add_three_le_two_pow_I_two (t2 ▸ isWeightTriangular_mul (diagonal_isWeightLowerTriangular _) (finite_coord_valuations_below_one t1.2)) g2))⟩, dense_of_pullback_dense hm st F.down2, fun φ φ' d => ?_⟩
  obtain ⟨d', hd⟩ := exists_derivation_pushforward W auxInput5 π V.pad.2.toIsHausdorff δ (fun i l => (hm.2 l).symm ▸ (hδ i).2 l) d
  exact derivation_relation_of_injective inj hd (F.fl φ φ' d'))
theorem hensel_lifting_of_descent (w : boundedFiberWitnesses) (power_series_lift_properties : PowerSeriesLiftProperties) (el : liftingProperty) (ex : liftExists4) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (auxInput5 : ChartDerivationBasis) (hPt : ChartSectionDensityFacts) (hFiber6 : FieldEnlargementBound) (hFlatRep : LiftDataExists) (ar : SectionExtensionToPowerSeries)
    (complexMatrixEmbedding : LiftAdmissibleAndUnique) (cn : InitialStructureAndFrobeniusCriterion) (hNormSmul : TaggedSlotExistence) (ch : LaurentIntegralityExtends) (scale2 : LiftPowerTwoConstraints) (coordinate_agreement_of_inputs : LiftAgreementCriterion) (down2 : LiftDescendsToBase) : henselLiftingStatement := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc hFlatRep) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc ar) <| forAllLargePrimesEnv_mp complexMatrixEmbedding <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight cn)) <| forAllLargePrimesEnv_mp hNormSmul <| forAllLargePrimesEnv_mp ch <| forAllLargePrimesEnv_mp scale2 <| forAllLargePrimesEnv_mp coordinate_agreement_of_inputs <| forAllLargePrimesEnv_mp down2 <|
    forAllLargePrimesEnv_of_forall fun D _ p _ e _ _ _ down2 _ coordinate_agreement_of_inputs _ scale2 _ ch _ hNormSmul _ cn _ complexMatrixEmbedding _ ar _ ⟨r⟩ N M hMPos11 a m U φ I l nb n hn P hP hPProp => by
  have W := exists_rat_point_near w e.toLoc
  obtain ⟨-, pa, -, hLocalCondition, -, ac, -⟩ := w.2 p e.toLoc
  have cn := fun U I => ((cn _ _ _ ((complexMatrixEmbedding _ a m).2 _ l).1 e.W rfl e.frobeniusOnValuationRing U W hLocalCondition).2 (4 * N + 1) I).1
  have := PowerSeriesFrobeniusLifts.hermitianDomain2 r
  have := W.2.2.1.isPrime
  obtain ⟨𝔪, hMaximal, le⟩ := P.exists_le_maximal hP.ne_top
  obtain ⟨z, hz, rfl⟩ := (e1 p _ _ U W).2.2.1 𝔪 hMaximal
  obtain ⟨U₁, τ₁, z, a1, d1, rfl⟩ := composeLeft W e1 pa.2 this z
  replace hz : z ∈ U₁.coefficientSpace := (a1.comp_j_eq z).symm.trans hz
  obtain ⟨I₁, P₁⟩ := cn U I U₁ τ₁ a1
  have hPullAtPoint : levelPowerOperator a U₁ I₁.x := P₁.2.1 ▸ nb.pull a1
  obtain ⟨a', κ, V₀, π₀, x', g', s₀, d₀⟩ := hNormSmul N M hMPos11 a m U₁ φ I₁ l hPullAtPoint d1 n hn
  obtain ⟨f, F₀, f1, rfl, hCombined3⟩ := ar r _ U₁ V₀ π₀ s₀.2.2.1 d1 ⟨1, 0, fun t => d₀.one_notMem (t ▸ zero_mem _)⟩ z hz
  obtain ⟨V, F, b, π', y, g, h', s, rfl, pairing2⟩ := ch N _ M hMPos11 a m U₁ φ I₁ l hPullAtPoint n a' κ V₀ π₀ x' g' s₀ r.O _ r.ρ F₀ r.of_boundedStrip.1 r.res.1
    (r.of_boundedStrip.2.2.1.eq_of_le (RingHom.ker_ne_top _) ((Ideal.span_singleton_le_iff_mem _).2 r.res.2.1)).symm
    (fixesLowVectors_iff_dvd.2 fun c => ⟨_, 0, (sub_eq_zero.2 (DFunLike.congr_fun hCombined3 _)).trans (mul_zero _).symm⟩)
  obtain ⟨i, c, cf, -⟩ := e.approxData.fn _ b s.1
  obtain ⟨h, h1, h2⟩ := e.approxData.eta _ b s.1 i c cf
  obtain ⟨h', h4⟩ := Ideal.Quotient.mk_surjective h⁻¹.1
  obtain ⟨U₂, V₂, τ, ρ, ω, f', hTauSpec, hRhoSpec, hOmegaSpec, d2, neg_one_zpow_mul_self3, hMapAux, rfl, hLiftAux⟩ := cast_val_of_dvd W el ex quarterMin e1 auxInput5 hPt s.2.2.1 d1 y (fun o : Option _ => o.elim h' c) h2
    (Subring.closure_mono (Set.insert_subset ⟨none, h4⟩ fun _ ⟨j, t⟩ => ⟨some j, t⟩)) r.of_boundedStrip.2.2.2 (power_series_lift_properties p 1 _ _ W.1 pa hLocalCondition).2.2.1.2 r.of_boundedStrip.1.2
    (exists_bounded_algebraic_lift r.of_boundedStrip.2.2.2 r.of_boundedStrip.2.2.1.isPrime) (F := F) hCombined3 (fixesLowVectors_iff_dvd.1 pairing2) fun o => ((hFiber6 p _ _ U₁ W V _ _ s.2.2.1 d1 F.domain_nontrivial).1
      (fun z hz z' e1 => by
        have E := (coordinate_agreement_of_inputs N _ M hMPos11 a m U₁ φ I₁ l hPullAtPoint n b κ V _ y g s z hz z' e1).1 i c cf
        refine mk_eq_mk_iff_dvd.1 (o.rec ?_ fun j => congrArg _ (E j))
        show mapModP (z.comp y) (mk _ h') = mapModP (z'.comp y) (mk _ h')
        rw [h4]
        exact congrArg (·⁻¹.1) (Units.ext (RingHom.eqOn_set_closure (f := mapModP (z.comp y)) (g := mapModP (z'.comp y))
          (by rintro _ ⟨j, rfl⟩; exact congrArg (mk _) (E j)) h1) : Units.map (mapModP _).toMonoidHom h = Units.map (mapModP _).toMonoidHom h))
      _ hz (powerConstraints_singleton (.inl ⟨_, rfl⟩) (scale2 r N M hMPos11 a m U₁ φ I₁ l hPullAtPoint n hn b κ V _ y g s f F f1 hCombined3 pairing2))).imp fun _ =>
        .imp fun _ => .imp_left MvPowerSeries.isUnit_iff_constantCoeff.2
  obtain ⟨I₂, P₂⟩ := cn U₁ I₁ U₂ τ hTauSpec
  obtain ⟨y₀, g₀, s₂⟩ := down2 N M hMPos11 a m U₂ φ I₂ l (P₂.2.1 ▸ hPullAtPoint.pull hTauSpec) d2 n hn b κ V₂ ω _ _
    ((tagged_slot_iff_of_plane_model P₂ hOmegaSpec).1 (hMapAux ▸ tagged_slot_comp w hPt auxInput5 s hRhoSpec)) neg_one_zpow_mul_self3 hLiftAux
  obtain ⟨Q, -, q⟩ := ((hPt p _ _ U W).2 U₂ _ (a1.comp hTauSpec)).2.2.2 P ((pIdeal p e.W).comap (constantCoeff.comp f')) hP inferInstance hPProp le
  exact ⟨b, κ, U₂, _, _, _, (tagged_slot_iff_of_plane_model P₁ hTauSpec).2 ((tagged_slot_iff_of_plane_model P₂ harm.refl4).2 s₂), Q, q⟩)
theorem hensel_lifting_of_axioms (w : boundedFiberWitnesses) (power_series_lift_properties : PowerSeriesLiftProperties) (levelSubgroupEtaleReduction_holds : LevelSubgroupEtaleReduction) (el : liftingProperty) (ex : liftExists4) (quarterMin : AdmissibleExtension) (e1 : ThetaTruncationEstimates) (auxInput5 : ChartDerivationBasis) (hPt : ChartSectionDensityFacts) (hFiber6 : FieldEnlargementBound) (hFlatRep : LiftDataExists)
    (ar : SectionExtensionToPowerSeries) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (hOrderAux : BaseChangeInvariance) (hf : UnitMinorIndependentOfLift) (cn : InitialStructureAndFrobeniusCriterion) (ld : PowerOfTwoConstraintsHold) (hc : WitnessAndValuationCriteria) (coordForm : QuasiperiodicLiftProperties2) (hNormSmul : TaggedSlotExistence) (slotDegree : LiftDifferenceAdjusted) (sp : AdjustedDegreeRigidity)
    (ch : LaurentIntegralityExtends) : henselLiftingStatement :=
  have a := lift_power_two_constraints_of_axioms w levelSubgroupEtaleReduction_holds complexMatrixEmbedding hOrderAux cn coordForm hc ld
  have b := lift_agreement_of_axioms w quarterMin auxInput5 hPt hOrderAux coordForm slotDegree sp
  hensel_lifting_of_descent w power_series_lift_properties el ex quarterMin e1 auxInput5 hPt hFiber6 hFlatRep ar complexMatrixEmbedding cn hNormSmul ch a b (lift_descends_of_axioms w auxInput5 hPt hFiber6 hFlatRep ar complexMatrixEmbedding hf a b)
end PureShimura2.FrobeniusChartsAndTransfer.ChartAmalgamation
