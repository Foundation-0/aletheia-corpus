/- Reading edition
Shows that being cut out in weight δ persists when the weight increases, and combines many
closedness, separation and height inputs into one structural statement.
-/

import P.SpecialSubvarieties.D.DiscriminantAndHeightComparisons
import P.SpecialSubvarieties.R.RealInequalityAndThetaKernel
import P.SpecialSubvarieties.S.SpecialSubvarietyDegreeBounds
import P.SpecialSubvarieties.B.BottomLieSubalgebraSpecialCase
import P.SpecialSubvarieties.S.SizeMonotonicityAndRefinement
import P.SpecialSubvarieties.Z.ZilberPinkLevelProperties
import P.SpecialPoints.I.IteratedScalesAndCoordinateBounds
import P.MixedShimura.C.CoordinateDependenceAndPolynomialCounts

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.SpecialSubvarietyBounds
open Matrix PureShimura2 MixedShimura3 Set MvPolynomial
open MixedShimura3.MixedDatum (IsAdmissibleExtension TorsionMatrixCompatibility pairedLocus SpecialSet2 stateAt KernelTestBounds)
open MixedShimura2.ProjectiveTransfer (closed_subset_ambient eq_zero_iff_of_proportional closed_of_separating_functions exists_separator_of_closed)
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual E le_E)
open ZilberPink3.A (hShiftPartition degree_bound_mono levelStepCount)
open Siegel2.F (coordForm)
open PureShimuraBounds2.K (scaleOfGrowthBound le_affineLineGrading_of_le levelPowerOperator)

theorem cutOutInWeight_mono2 {n δ δ' : ℕ} {D : ActionCompatibilityData n} {μ₀ Γ V} (h : CutOutInWeight2 D μ₀ Γ δ V) (l : δ ≤ δ') : CutOutInWeight2 D μ₀ Γ δ' V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, a, s, f, b, c⟩ := u.1 v
    ⟨k, a.trans l, s, f, fun χ w => ⟨fun i => ⟨((b χ w).1 i).1.trans l, ((b χ w).1 i).2.trans l⟩, (b χ w).2⟩, c⟩, u.2⟩

theorem main_estimate_of_inputs (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (fx : GrowthBounds.IsTrivialOn) (intCast_mulVec_eq : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (l1 : SpecialSubvarietyAxioms) (domainCorr2 : embeddingDomainCorrespondence) (theta_base_compat : RationalPeriodMapAtLevel) (closedness_statement : GrowthDataFromUniform)
    (fa : ∀ S, PureShimura2.uniformKernelLevelBound S → MixedCoordinateModels.hasModularRealizations 9 S) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (li : PureShimuraBounds2.B.BoundedGeneralizedInverse) (scaleChain : PureShimuraBounds2.Ackermann2.UniformProjectionAndSpanExponentBound)
    (fst : IsProductDecomp.SiegelTestsExist) (sr : IsProductDecomp.ScaledBoundStatement) (main_of_inputs9 : IsProductDecomp.CutOutVanishingLoci) (eq_of_points : IsProductDecomp.HomogeneousSeparation) (sep : IsProductDecomp.TorsionReductionRigidity) : EmbeddingBoundsStep := by
  rintro F S projNumerator ⟨-, dg⟩ n D μ₀ p g r B 𝔲 e R M Γ hParams lv hGrowth gp δ
  have G := projNumerator.inducedMap.toMonotoneWithAckermannLowerBound
  have hRLarge : 65536 ≤ R := hParams.2.2.1.1.1
  have hLevelBound := MixedCoordinateModels.residue_zero_iff_exists_nsmul lv
  have hZPLevel : ZilberPink3.logT 7 g M := lv.mono (by norm_num) le_rfl
  have hBaseCase := ((S.C B.D).base M lv.1 hLevelBound).1
  have lm := theta_base_compat g M hZPLevel r B _ _ _ hBaseCase
  obtain ⟨s0, mp, -⟩ := closedness_statement n D μ₀ p g r B 𝔲 e M _ _ Γ lm gp
  obtain ⟨⟨-, -, ⟨c₁, hcOneProp, go⟩, -⟩, ⟨𝒯, hPeriodModel⟩, par, -⟩ := lm
  obtain ⟨hNumBound, ⟨k, kl, bs⟩, -⟩ := projNumerator.nm.nm B.D M R hParams.2.2.1.1 ⟨lv.1, hLevelBound, hGrowth⟩
  have r1 := (lt_growth_self G R).le
  have r2 := le_E 1 (F R)
  have hZPBound : ZilberPink3.layeredSizeAtMost g r M (F R) := ⟨(GrowthBounds.E_mono 95 hGrowth).trans (iterate_bound_step G (m := 0) hRLarge le_rfl), hParams.2.1.trans r1⟩
  obtain ⟨a₁, al, fs⟩ := fst g M r _ lv hZPBound
  have hELe : E 3 R ≤ E 1 (F R) := (iterate_bound_step G (m := 0) hRLarge le_rfl).trans r2
  have hCardLe : Fintype.card (MixedShimura2.PreservesUpper g r M) ≤ E 1 (F R) := (ZilberPink3.ProjectiveTransfer.card_bounds_le_tower (δ := 0) (hRLarge.trans r1) (Nat.le_of_add_right_le hZPBound.2)
    (Nat.le_of_add_left_le hZPBound.2) (hGrowth.trans r1) (Nat.zero_le _) (ZilberPink3.ProjectiveTransfer.card_coords_le g r M)).1
  have hCoreStmt : PureShimuraBounds2.ScaleAtLeast65536 (δ + R) := le_add_left hRLarge
  have n1 : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) (F R) 1 := ⟨G.mono le_add_self⟩
  have hScaleProp : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) (E 1 (F R)) 2 := ⟨iterate_bound_step G (m := 1) (hRLarge.trans r1) n1.le⟩
  generalize E 1 (F R) = b at r2 al fs hELe hCardLe hScaleProp
  have hbLarge : 65536 ≤ b := hRLarge.trans (r1.trans r2)
  obtain ⟨t1, t2, hAdSumZero, hZPOrth⟩ := sr n D μ₀ p g r B 𝔲 e R hParams
  have hBStruct : IsProductDecomp.boundedWeightRepresentation e b := ⟨t1.trans hELe, t2.trans hELe, fun i u v => PureShimuraBounds2.B.heightAtMost_mono (hAdSumZero i u v) hELe, fun t u A hAProp h i =>
    (hZPOrth t u A hAProp h i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hELe) hAProp)⟩
  have sc := filteredWindow (b := b) x intCast_mulVec_eq lv.1 hLevelBound (by omega) bs
  have lw : IsProductDecomp.Lw e M (B.D.level2 M) Γ := fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩
  replace main_of_inputs9 := main_of_inputs9 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ hbLarge al (by omega) (kl.trans r2) hBStruct fs sc lw δ
  replace eq_of_points := eq_of_points n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ hbLarge al (by omega) (kl.trans r2) hBStruct fs sc lw
    (fun μ u μ' v => (mp.sep μ u μ' v).1) δ
  have : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) δ 0 := ⟨le_self_add⟩
  have hEBound : ∀ j ≤ 999, E j (δ + b) ≤ (scaleOfGrowthBound G hCoreStmt).affineLineGrading 4 := fun j l => iterate_bound_step G (m := 3) (le_add_left hbLarge) (le_affineLineGrading_of_le (scaleOfGrowthBound G hCoreStmt) _ 3) l
  refine ⟨fun V v => ?_, ?_⟩
  swap
  · rintro _ ⟨𝒢, h, rfl⟩
    refine cutOutInWeight_mono2 (δ := E 2 (δ + b)) (closed_of_separating_functions (X := MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (𝓕 := formsLe2 D.trivialValue2 μ₀ Γ _) (fun _ u => u.1) fun μ u m => ?_)
      ((hEBound 2 (by norm_num)).trans ((scaleOfGrowthBound G hCoreStmt).up (j := 99)))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => m ⟨u, mp.mem u, v⟩
    exact (exists_separator_of_closed (X := MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (𝓕 := formsLe2 D.trivialValue2 μ₀ Γ _) (main_of_inputs9 P (h P i)) u fun v => j v.2).imp fun f v =>
      ⟨v.1, fun q w => v.2.1 q ⟨w.1, w.2.2 P i⟩, v.2.2⟩
  obtain ⟨⟨hGoFirst, hM⟩, -⟩ := a.b.hDefMatrix g r M _ _ go
  obtain ⟨𝒟, q, d1, d2⟩ := ZilberPink3.ProjectiveTransfer.exists_linear_coordinate_family a.l.hMatrixInput (a.b.hMLeB2 g r M _ _ go) hM
  obtain ⟨f⟩ := fa S projNumerator.exists_scheme_bound_of_orthogonality g M lv ⟨r, ⊥, 𝒟, B⟩
  obtain ⟨g1, g2⟩ := dg g M hZPLevel _ f b ⟨⟨⟨hZPBound.1.trans r2, hZPBound.2.trans r2⟩, ((Fintype.card_fin _).symm.trans (Fintype.card_congr q)).trans_le hCardLe,
    fun i => (d1 i).trans_le (by omega), bot_le⟩, ShimuraComponentBounds.bounded_mono239 hParams.2.2.1 (r1.trans r2)⟩
  have hq : ∀ z i, f.toFamily2.θ z i = stateAt (MixedShimura2.co M) ((S.C B.D).θ M) z (q.prodCongr (Equiv.refl _) i) := fun z i => congrArg (· * _) (d2 z.1 i.1)
  have deg : ∀ Z N, SpecialSet2 M ⊥ Z → KernelTestBounds M Z N → ZilberPink3.CoordinateRelationDegreeBound (stateAt (MixedShimura2.co M) ((S.C B.D).θ M)) (Siegel2.F.dim (B.X r)
      (coordForm (stateAt (MixedShimura2.co M) ((S.C B.D).θ M))) Z) ((N + 2) ^ F b) Z := fun Z N u v => by
    have := MixedShimura2.periodMatrix3.coordinate_dependence_of_reindex _ hq ((g2 N).2 Z u v)
    rwa [show f.toFamily2.complexDimension2 Z = _ from congrArg (Siegel2.F.dim (B.X r) · Z) (MixedShimura2.periodMatrix3.homogeneous_forms_eq_of_reindex _ hq univ)] at this
  obtain ⟨ad, -, w⟩ := (domainCorr2 n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (FinitenessStatement.htPos2.ge (mem_connectedComponentIn p))
  rw [FinitenessStatement.htPos2] at w
  have no := (((l1 g r B).2 _ _).1 ad).1
  have hFormulaPart := hParams.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := scaleChain B.E R hRLarge ⟨hFormulaPart.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hFormulaPart.2.1.2 i j k))⟩
  obtain ⟨N, hNFirst, N2⟩ := (hc _ _ (bounded_span_induced a algebraic_height_properties li hParams)).1 _ no.2
  have : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) R 0 := ⟨le_add_self⟩
  have : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) (E 4 R) 1 := ⟨iterate_bound_step G (m := 0) hRLarge le_add_self⟩
  have : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) c 4 := ⟨cl.trans ((PureShimuraBounds2.K.aLeM G (n := 4) (by norm_num) R).trans (G.mono.iterate 4 le_add_self))⟩
  have : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) (F b) 3 := ⟨apply_le_iterate_succ5 G (m := 2) hScaleProp.le⟩
  have : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) (Fintype.card (MixedShimura2.PreservesUpper g r M)) 2 := ⟨hCardLe.trans hScaleProp.le⟩
  have : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) ((S.C B.D).r M) 1 := ⟨hNumBound.trans n1.le⟩
  have : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) (levelStepCount (Fintype.card (MixedShimura2.PreservesUpper g r M × Fin ((S.C B.D).r M)))) 8 := ⟨by rw [levelStepCount]; exact le_affineLineGrading_of_le _ _ _⟩
  have hSubgroupProp : SpecialSet2 M ⊥ (MixedDatum.levelOrbit M (pairedLocus (e.hLabelCoord ⊤) (e.σ μ₀))) := ⟨_, _, ad, FinitenessStatement.bottom_generated_lie_le _, rfl⟩
  have hSZeroApply := s0.1 _ hSubgroupProp
  have hMainBound := degree_bound_mono (hShiftPartition fx hPeriodModel hSZeroApply (le_affineLineGrading_of_le (scaleOfGrowthBound G hCoreStmt) _ 9) (ZilberPink3.A.CoordinateRelationDegreeBound.mono (deg _ ((scaleOfGrowthBound G hCoreStmt).affineLineGrading 6) hSubgroupProp
    ⟨_, _, ad, ⟨induced_lie_size_le algebraic_height_properties hParams (le_affineLineGrading_of_le _ _ _), N, hNFirst.trans (le_affineLineGrading_of_le _ _ _), N2⟩, rfl⟩) (le_affineLineGrading_of_le _ _ _))) (le_affineLineGrading_of_le (scaleOfGrowthBound G hCoreStmt) _ 11)
  have pr : ∀ Y ⊆ pairedLocus (e.hLabelCoord ⊤) (e.σ μ₀), ∀ z ∈ MixedDatum.levelOrbit M Y, ∃ y ∈ Y, Siegel2.NonzeroScalarProportional (stateAt (MixedShimura2.co M) ((S.C B.D).θ M) y)
      (stateAt (MixedShimura2.co M) ((S.C B.D).θ M) z) ∧ z ∈ MixedDatum.levelOrbit M {y} := fun Y s z u => by
    obtain ⟨y, i, -, j⟩ := MixedShimura3.exists_mutual_orbit_mem a (fun _ m => closed_subset_ambient hSZeroApply.1 (MixedShimura3.mem_orbit_hull (s m))) u
    exact ⟨y, i, (par _ (closed_subset_ambient hSZeroApply.1 (MixedShimura3.mem_orbit_hull (s i))) _ (closed_subset_ambient hSZeroApply.1 (MixedShimura3.orbit_hull_mono s u))).2 j, j⟩
  have fb := eval2 fx hPeriodModel (s0.1 _ f.spec.top) (le_affineLineGrading_of_le (scaleOfGrowthBound G hCoreStmt) _ 9) (ZilberPink3.A.CoordinateRelationDegreeBound.mono (deg _ _ f.spec.top g1) (le_affineLineGrading_of_le _ _ _)) hMainBound (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _)
    (fun _ => MixedShimura3.mem_orbit_hull) fun z u => (pr _ subset_rfl z u).imp fun _ v => ⟨v.1, v.2.1⟩
  have hVSubset : V ⊆ MixedShimura3.hermitianDomain2 D μ₀ := closed_subset_ambient (FinitenessStatement.closed_of_index (D := D.trivialValue2) v)
  have sV : e.σ '' V ⊆ pairedLocus (e.hLabelCoord ⊤) (e.σ μ₀) := (image_mono hVSubset).trans w.ge
  refine cutOut_of_separating2 ((MixedShimura3.orbit_hull_mono sV).trans (closed_subset_ambient hSZeroApply.1)) fun z u m => ?_
  by_cases o : z ∈ MixedDatum.levelOrbit M (pairedLocus (e.hLabelCoord ⊤) (e.σ μ₀))
  · obtain ⟨y, hOneLeY, y2, hyProp⟩ := pr _ subset_rfl z o
    obtain ⟨μ, i, rfl⟩ := w.le hOneLeY
    obtain ⟨φ, f1, f2, hPhiProp⟩ := exists_separator_of_closed (X := MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (𝓕 := formsLe2 D.trivialValue2 μ₀ Γ δ) v i fun j =>
      m (MixedShimura3.orbit_hull_mono (singleton_subset_iff.2 (mem_image_of_mem _ j)) hyProp)
    obtain ⟨j, t, hInvJNonneg, hJacobianEq, hAnalytic, hb, t0, hTendstoZero⟩ := eq_of_points φ f1 μ i hPhiProp
    rw [← w] at hAnalytic hb
    obtain ⟨P, ⟨⟨d, dl, hd⟩, p1⟩, p2, hPFinal⟩ := sep g r M B _ _ _ _ _ _ _ _ _ j t lv.1 hLevelBound go hBaseCase hPeriodModel no hSZeroApply fb hInvJNonneg hAnalytic hb _ hOneLeY t0
    have : levelPowerOperator (scaleOfGrowthBound G hCoreStmt) j 4 := ⟨hJacobianEq.trans (hEBound 1 (by norm_num))⟩
    refine ⟨P, ⟨⟨d, dl.trans (le_affineLineGrading_of_le (scaleOfGrowthBound G hCoreStmt) _ 99), hd⟩, p1⟩, mt (eq_zero_iff_of_proportional ⟨d, P, hd, p1, rfl⟩ y2).1 p2, fun z' u' => ?_⟩
    obtain ⟨_, ⟨μ', i', rfl⟩, hzMem, -⟩ := pr _ sV z' u'
    exact (eq_zero_iff_of_proportional ⟨d, P, hd, p1, rfl⟩ hzMem).2 (hPFinal _ (sV (mem_image_of_mem _ i')) (hTendstoZero μ' (hVSubset i') (f2 μ' i')))
  · obtain ⟨𝒢, h, h'⟩ := degree_bound_mono hMainBound ((scaleOfGrowthBound G hCoreStmt).up (j := 99))
    obtain ⟨P, i, j⟩ := not_forall₂.1 fun v => o (h'.ge ⟨u, v⟩)
    exact ⟨P, h P i, j, fun z' u' => (h'.le (MixedShimura3.orbit_hull_mono sV u')).2 P i⟩
end ShimuraComponentBounds.SpecialSubvarietyBounds
