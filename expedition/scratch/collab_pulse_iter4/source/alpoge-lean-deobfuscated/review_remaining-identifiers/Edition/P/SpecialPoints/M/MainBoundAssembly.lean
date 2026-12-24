/- Reading edition
Converts explicit bounded data into size block membership and combines many model, chart,
embedding and vanishing hypotheses into the main growth bound for a structure, assuming
those named predicates.
-/

import P.PureShimura.S.StagedConstantBookkeeping
import P.SpecialPoints.U.UniformThetaTransportRequirements
import P.SpecialPoints.H.HeightBlocksVersusExplicitBounds
import P.PureShimura.E.ExplicitModularApproximationStatements
import P.PureShimura.T.ThetaHeightAndGradedFamilyStatements
import P.PureShimura.M.MainStatementConstantBound
import P.PureShimura.L.LambdaPowerScheduleConstants
import P.PureShimura.D.DimensionWitnessScheduleBound

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.WeightedTensor
open PureShimura2
variable {R : ℕ} {D : Datum2} {y : Vec2 D.n ℝ} {t : Fin 2 → SquareMatrix D.n ℚ}
theorem chart_block_of_bounded_pair (h : LatticeExpressionJoinBound.boundedPointAndMatrixPair R D y t) : (transport2 D y t).p R :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h.2.1
  ⟨⟨datum_bound_iff.2 s, R, le_rfl, J, j, E, r, A, P, a, b, c, d, e.1, e.2⟩, h.2.2.1, fun i => matrix_bound_iff_entries_height.2 (h.2.2.2 i)⟩
theorem subdatum_bound_of_embedding {s H φ c} (h : LatticeExpressionJoinBound.boundedSubdatumEmbedding R D s H φ c) : (scaledOrbitSet H φ c).p R := ⟨datum_bound_iff.2 h.2.1, matrix_bound_iff_entries_height.2 h.2.2.1, h.2.2.2⟩
theorem step_data_of_bounded (h : LatticeExpressionJoinBound.CoordStepRel R D y t) : SubdataAndModularForms.CoordStepRel D y t ∧ (extendedPointMatrixBound D y t).p R :=
  let ⟨m, ρ, ψ, a, z, e, d⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.chartData2.1⟩, chart_block_of_bounded_pair d.chartData2.2, R, le_rfl, m, ρ, ψ, a, z, e, d.chartData2.1, ⟨chart_block_of_bounded_pair d.chartData2.2, d.sz.1, fun i => matrix_bound_iff_entries_height.2 (d.sz.2.1 i),
    matrix_bound_iff_entries_height.2 d.sz.2.2.1, matrix_bound_iff_entries_height.2 d.sz.2.2.2.1, fun p => d.sz.2.2.2.2.1 p.1 p.2, fun i => matrix_bound_iff_entries_height.2 (d.sz.2.2.2.2.2 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1.1, h2.1, ⟨chart_block_of_bounded_pair h2, subdatum_bound_of_embedding h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, hComp10, hComp11⟩ := v j
      ⟨H', φ', c', e', g1.1, g2, hComp10, hComp11.1, subdatum_bound_of_embedding g1, matrix_bound_iff_entries_height.2 hComp11.2.1, R, le_rfl, hComp11.2.2⟩⟩⟩
theorem model_bridge_growth_bound (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : X.uniformDimensionWitnessBound (hxPolar F) := fun n R b l => (ModelValuationsAndHeights.upperThreshold.exists_dimension_witness_const b monoElt l).imp fun _ h =>
  ⟨h.1.trans (((ack_mono_right 6).iterate 18 (J.le_ground_apply g R)).trans (Setup6.nat_le_iterate_of_bound g (by decide))), h.2⟩
theorem main_bound_of_inputs [Sc] {S : Scheme2} (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (xs2 : SubdataAndModularForms.thetaFrameFromSpanningSections S) (hZero5 : W.RationalImageAndCanonicalHeightBound S) (hDistLe6 : PureShimura2.ThetaBaseExistence) (pr : SubdataAndModularForms.QuotientGrowthBound) (down2 : ModelValuationsAndHeights.PrimeZeroLocusOpenDense)
    (hxBound3 : ModelValuationsAndHeights.derivationExtends) (sc : ModelValuationsAndHeights.ChartBallJacobianDetBound) (map_log_jacobian_det : ModelValuationsAndHeights.existsUnitJacobianMinor) (tb : W.zeroTubeVolumeBound) (intCast_mulVec_eq : ModelValuationsAndHeights.PeriodRepresentationOfChartBounds) (haStep : ModelValuationsAndHeights.DenseTransverseLinearMaps) (em : SubdataAndModularForms.BoundedCoordinateEmbedding) (isFormula_set_eq : SubdataAndModularForms.GaloisPointVanishingCriterion) (zp : FurtherProperties.boundedHeightBasisExplicit)
    (aeval_mul_of_eigen : ModularFunctionBounds.nonvanishingAtTranslateExplicit) (fa : SubdataAndModularForms.UniformDescentOfSections) (saturation5 : ModularFunctionBounds.cutOutWeightBoundExplicit) : X.uniformAuxiliaryCoordinateData (PortIndex (affineLineGrading 105)) S := by
  rintro D n R ⟨y, t, c⟩ d l
  obtain ⟨cr, z⟩ := step_data_of_bounded c
  have b : ScaleAtLeast65536 R := (datum_bound_iff.1 z.1.1.1).1
  have cut : SubdataAndModularForms.CutOutInWeight2 D y t := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  have m : ∀ k x, Nat.ble k (affineLineGrading 104) = true → PortIndex k x ≤ PortIndex (affineLineGrading 104) x := fun k x h => monotone_A (Nat.le_of_ble_eq_true h) le_rfl
  have m' : ∀ k, Nat.ble k (affineLineGrading 104) = true → PortIndex k R ≤ PortIndex (affineLineGrading 104) (PortIndex (affineLineGrading 104) R) := fun k h => (m k R h).trans (le_ack_iterate2 _ _)
  have u : ∀ {P : ℕ → Prop} k, Nat.ble k (affineLineGrading 104) = true → (∃ c ≤ PortIndex k R, P c) → ∃ c ≤ PortIndex (affineLineGrading 104) (PortIndex (affineLineGrading 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans (m' k h), a.2⟩
  have v : ∀ {P : ℕ → Prop} k, Nat.ble k (affineLineGrading 104) = true → (∃ c ≤ A k R, P c) → ∃ c ≤ PortIndex (affineLineGrading 104) (PortIndex (affineLineGrading 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans ((aLeM k R).trans (m' k h)), a.2⟩
  obtain ⟨c₁, l₁, h⟩ := (zp D y t cr n).outputMatrix (R := R) ⟨z, l, trivial⟩
  obtain ⟨w₀, l₂, hW0Spec, h⟩ := h.outputMatrix (R := R) ⟨z, l, trivial⟩
  obtain ⟨c₂, l₃, e⟩ := (em w₀ hW0Spec D y t cut n).outputMatrix (R := PortIndex (affineLineGrading 104) R) ⟨(transport2 D y t).mono z.1 (le_ack_iterate2 _ _), l.trans (le_ack_iterate2 _ _), l₂⟩
  obtain ⟨c, lc, h⟩ := ModelValuationsAndHeights.T.uniform_data_of_inductive_hypotheses (w₀ := w₀) (b.trans (m' 0 rfl)) height_bound_of_offdiag monoElt xs2 hZero5 cut (l.trans (m' 0 rfl)) d
    ⟨c₁, le_trans l₁ (le_ack_iterate2 _ _), hW0Spec, fun D ι X t a b c d M w B e f g => let ⟨r, z, w', v, h1, h2, h3, h4, h5⟩ := h D ι X t a b c d M w B e f g
      ⟨r, z, w', v, h1, h2, h3, h4, fun l y a b c d e => (h5 l y a b c d e).imp_right (.imp fun _ x => ⟨x.1, fun i => ⟨(x.2 i).1, (x.2 i).2⟩⟩)⟩⟩
    ⟨c₂, le_trans l₃ (m _ _ rfl), e.to_combined_input.elim fun _ x => x⟩
    (u _ rfl (((isFormula_set_eq D y t cut n).outputMatrix (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.to_combined_input.elim fun _ x => x⟩))
    (u _ rfl (((aeval_mul_of_eigen D y t cut n).outputMatrix (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.to_combined_input.elim fun _ x => x⟩))
    (v _ rfl (ModelValuationsAndHeights.lam_power_const_level_bound b monoElt pr l)) (v _ rfl (ModelValuationsAndHeights.K.chart_schedule_bound_exists b hDistLe6 monoElt pr down2 intCast_mulVec_eq haStep l)) (v _ rfl (ModelValuationsAndHeights.H.X.exists_main_constant_bound b hDistLe6 monoElt pr down2 hxBound3 sc map_log_jacobian_det tb intCast_mulVec_eq haStep l))
    (v _ rfl (ModelValuationsAndHeights.upperThreshold.exists_dimension_witness_const b monoElt l)) (u _ rfl ((fa n).outputMatrix (R := R) l)) (u _ rfl ((saturation5 n).outputMatrix (R := R) l))
  refine ⟨c, lc.trans ((aLeM 99 _).trans ?_), h⟩
  rw [← iterate_add_apply2, ← iterate_add_apply2]
  exact monotone_A (Nat.le_of_ble_eq_true rfl) le_rfl
end PureShimuraBounds2.WeightedTensor
