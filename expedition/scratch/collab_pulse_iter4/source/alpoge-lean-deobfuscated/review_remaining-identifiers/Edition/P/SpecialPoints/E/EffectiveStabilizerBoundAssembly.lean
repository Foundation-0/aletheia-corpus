/- Reading edition
Defines combined bounded witness statements for stabilizer data and assembles numerous
auxiliary inputs, through an iterated growth function, into effective bounds on
stabilizer, torsion and point witnesses.
-/

import P.SpecialPoints.U.UniformThetaTransportRequirements
import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.SpecialPoints.S.StabilizerWitnessCondition
import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.E.ExplicitConstantBookkeeping
import P.SpecialPoints.S.StabilizerHeightTransfers
import P.PureShimura.I.IrreducibleDatumProjectionWitness
import P.PureShimura.R.RapidTowersAndExplicitRelations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveStabilizerBounds
open PureShimura2 Setup6 EffectiveBounds3 Matrix
open J (le_ground_apply)
section
variable (F : ℕ → ℕ) (S : Scheme2)
def mainStatement := ValuationMatrixBounds.forAllPeriodPoints F fun D _ b => hzPrimeBound D b ∧ boundedIntegralVector D b ∧ existsBounded b (stabilizerConst (1 + D.n + D.n))
def stabilizerWitnessBounds : Prop := ∀ D n R, LatticeExpressionJoinBound.hasBoundedRepresentationData R D → n ≤ R → existsBounded (F R) (periodicCoordinateWitness S D n) ∧ existsBounded (F R) (thetaTransportBound S D) ∧ existsBounded (F R) (thetaStabilizerWitness S D)
def UniformCombinedStabilizerWitnessBound := X.UniformlyBounded3 F (combinedStabilizerWitness S)
def UniformFirstJointWitnessBound := X.UniformlyBounded3 F (firstJointWitness S)
def IndexedSchemeStabilizerWitnessBound : Prop := ∀ D n R, LatticeExpressionJoinBound.hasBoundedRepresentationData R D → n ≤ R → existsBounded (F R) (indexedSchemeStabilizerWitness S D n)
end
variable {F : ℕ → ℕ} {S : Scheme2} {D : Datum2} {R a b j n : ℕ} {P : ℕ → Prop}
theorem existsBounded.up (h : existsBounded a P) (l : a ≤ b) : existsBounded b P := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem existsBounded.intStep (g : MonotoneWithAckermannLowerBound F) (i k : ℕ) (h : existsBounded (A j (F^[i] R)) P) (l : j + 9 * i ≤ 9 * k := by decide) : existsBounded (F^[k] R) P :=
  h.up (st' g i k le_rfl l)
theorem iterate_le_iterate_of_le32 (g : MonotoneWithAckermannLowerBound F) (R i k : ℕ) (l : i ≤ k := by decide) : F^[i] R ≤ F^[k] R := J.ground_iterate_mono_count g l R
theorem hcLe2 (h : LatticeExpressionJoinBound.hasBoundedRepresentationData R D) : isBoundedDatum D R := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.chartData2.2.2.1.1
theorem of_bounded_representation_data (h : LatticeExpressionJoinBound.hasBoundedRepresentationData R D) : W.isIrreducibleDatum D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.chartData2.1.cut.chartData2.1
theorem correctedSubmonoid (nm : ExplicitInequalities2 F S) (s : isBoundedDatum D R) (l : F R ≤ b) : levelThreeThetaData S D b := by
  obtain ⟨r, ⟨k, hkSpec, -, hRel, f, -, u⟩, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  exact ⟨r.trans l, k, hkSpec.trans l, hRel, fun j h => ⟨u j h, fun ⟨P, p, e⟩ => ModelValuationsAndHeights.K.homogeneous_congr (SubdataAndModularForms.J.homogeneous_coefficients_eval f p) e⟩⟩
theorem uniformAuxiliaryCoordinateData.exceptionRateNNReal (h : uniformAuxiliaryCoordinateData S D n R) : boundedCoordinateWitness S D n R := let ⟨c, l, r, z, h, _⟩ := h
  ⟨c, l, r, z, fun D ι X M a b c d e f => let ⟨⟨w, h1, h2, h3⟩, h4⟩ := h D ι X M a b c d e f
    ⟨⟨w, h1, h2⟩, fun Ξ q => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ q; ⟨s, 𝔇, h5⟩, h4⟩⟩
theorem exists_bounded_dimension_witness (el : BoundedStabilizerConstant) (s : isBoundedDatum D R) : existsBounded (A 11 R) (stabilizerConst (1 + D.n + D.n)) := by
  have exists_model_with_given_periods := s.1
  have := s.2.1.1
  exact flipFirstBlock (el _ (A 2 R) (hundred_le_lam exists_model_with_given_periods) (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply mu exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods))
theorem exists_bounded_stabilizer_witness (el : BoundedStabilizerConstant) (eq : uniformPointStabilizerBound) (s : isBoundedDatum D R) : existsBounded (A 41 R) (pointStabilizerWitness D) :=
  flipFirstBlock (eq D _ (hundred_le_lam s.1) (size_at_most_of_bounded_datum (is_bounded_datum_mono3 s (standardProductBasis le_rfl))) (exists_bounded_dimension_witness el s))

theorem stabilizer_bound_iterated (el : BoundedStabilizerConstant) (eq : uniformPointStabilizerBound) (g : MonotoneWithAckermannLowerBound F) : ValuationMatrixBounds.uniformPointStabilizerBound (hxPolar F) := fun D R b s l x m a h u => by
  obtain ⟨c, _, e⟩ := exists_bounded_stabilizer_witness el eq s
  obtain ⟨G, q, μ, v⟩ := (e x m a R h).1 u
  have exists_model_with_given_periods := s.1
  have : R ≤ R := le_rfl
  have y : (R + 2) ^ c ≤ b := (st' (j := 42) g 0 99 (show _ ≤ A 42 R from by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods)).trans l
  exact ⟨G, q, μ, ⟨v.sz.1, v.sz.2.1, fun p w => ⟨(v.sz.2.2 p w).1.trans y, fun i => ((v.sz.2.2 p w).2 i).trans (Int.ofNat_le.2 y)⟩⟩,
    v.jets, v.aut⟩
theorem hDist7 (scaleChain : Ackermann2.UniformProjectionAndSpanExponentBound) (el : BoundedStabilizerConstant) (ke : AuxiliaryDimensionWitnessBound) (pi : reductionStabilizerBound) (eq : uniformPointStabilizerBound) (g : MonotoneWithAckermannLowerBound F) (gatherAt : uniformReductionFamilyBound F) (pt : uniformIntegralVectorBound F) : mainStatement (hxPolar F) :=
  fun D R b s l => by
  have l1 := (iterate_le_iterate_of_le32 g R 1 99).trans l
  have s1 := is_bounded_datum_mono3 s (le_ground_apply g R)
  exact ⟨⟨s1.1.trans l1, size_at_most_of_bounded_datum (is_bounded_datum_mono3 s1 l1), gatherAt D R b s l1, (existsBounded.intStep g 0 99 (scaleChain D R s.1 (size_at_most_of_bounded_datum s))).up l,
    (existsBounded.intStep g 1 99 (pi ke D _ s1.1 (size_at_most_of_bounded_datum s1) (pt D R _ s le_rfl))).up l, (existsBounded.intStep g 0 99 (exists_bounded_stabilizer_witness el eq s)).up l⟩, pt D R b s l1,
    (existsBounded.intStep g 0 99 (exists_bounded_dimension_witness el s)).up l⟩
theorem auxiliary_data_shift (g : MonotoneWithAckermannLowerBound F) (ws : X.uniformAuxiliaryCoordinateData F S) (c : LatticeExpressionJoinBound.hasBoundedRepresentationData R D) (l : n ≤ R) : uniformAuxiliaryCoordinateData S D (n + D.n) (F^[2] R) :=
  ws D _ _ (c.mono (le_ground_apply g R)) le_add_self (st' (j := 1) g 0 1 (Setup6.ad (j := 0) (hcLe2 c).1 l (hcLe2 c).2.1.1))
theorem witness_bounds_of_inputs (seq2 : thetaComparisonOfDegreeBounds S) (hMain26 : consequencesOfThetaComparison S) (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (project2 : X.uniformDimensionWitnessBound F) (ws : X.uniformAuxiliaryCoordinateData F S) (sp : ThetaCoordinateBounds.SubFamilyStable F) : stabilizerWitnessBounds (hxPolar F) S :=
  fun D n R c l => by
  have s := hcLe2 c
  have s2 := is_bounded_datum_mono3 s (iterate_le_iterate_of_le32 g R 0 2)
  have hASeqLe : A 20 (F^[2] R) ≤ F^[5] R := st' g 2 5 le_rfl
  have hSizeMono := is_bounded_datum_mono3 s (standardProductBasis (j := 16) (iterate_le_iterate_of_le32 g R 0 7))
  have z := seq2 D _ _ (A 7 (F^[7] R)) s2.1 (size_at_most_of_bounded_datum s2) (correctedSubmonoid nm s (iterate_le_iterate_of_le32 g R 1 2)) (existsBounded.up (project2 _ R s.1 s.2.1.1) (iterate_le_iterate_of_le32 g R 1 2)) (auxiliary_data_shift g ws c l)
    (standardProductBasis (hASeqLe.trans (iterate_le_iterate_of_le32 g R 5 7))) fun y h => theta_value_bound_iterated g nm sp (is_bounded_datum_mono3 s (iterate_le_iterate_of_le32 g R 0 5)) (ModularFunctionBounds.GaloisTransferData.mono27 h hASeqLe)
  rw [A_comp_eq_add] at z
  obtain ⟨a1, a2, a3⟩ := hMain26 D n _ c.to_combined_input hSizeMono.1 (size_at_most_of_bounded_datum hSizeMono) z
  exact ⟨existsBounded.intStep g 7 99 (flipFirstBlock (i := 46) a1), existsBounded.intStep g 7 99 (flipFirstBlock (i := 46) a2), existsBounded.intStep g 7 99 (flipFirstBlock (i := 56) a3)⟩
theorem hkBound7 (hMain26 : stabilizerWitnessBounds F S) : X.uniformThetaTransportBound F S := fun D R c => (hMain26 D 0 R c R.zero_le).2.1
theorem joint_consequence_of_inputs (fr : explicitStabilizerConstants) (h : DoubleCoverWithSmallBoundary S) (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (unipotentCriterion_holds : UniformSeparatingFormsBound S F) (hMain26 : stabilizerWitnessBounds F S) : X.DoubleCoverWithSmallBoundary (hxPolar F) S := fun D R c =>
  have s := is_bounded_datum_mono3 (hcLe2 c) (le_ground_apply g R)
  existsBounded.intStep g 1 99 (h fr D _ s.1 s.2.1.1 (correctedSubmonoid nm (hcLe2 c) le_rfl) (unipotentCriterion_holds D R _ (hcLe2 c) le_rfl) (hMain26 D 0 R c R.zero_le).2.2)
theorem uniform_bound_of_inputs (idealUnit : Siegel2.F.domainAutomorphismProperties) (ch : factorialSpanModulusBound) (binaryEncode : adjointPolynomialDegreeBound) (tr : projectionStabilizerBound) (ta : simpleDomainStabilizerBound) (h : uniformRestrictedStabilizerBound S) (g : MonotoneWithAckermannLowerBound F) (hDist7 : mainStatement F) (ws : X.uniformAuxiliaryCoordinateData F S) :
    X.uniformRestrictedStabilizerBound (hxPolar F) := fun D R c => by
  have s := hcLe2 c
  have exists_model_with_given_periods := s.1
  have := s.2.1.1
  have := killing_det_le_ack exists_model_with_given_periods (size_at_most_of_bounded_datum s)
  obtain ⟨d1, -, d2⟩ := hDist7 D R _ s le_rfl
  obtain ⟨n, l, t⟩ := ta ch D R (F^[6] R) (of_bounded_representation_data c) exists_model_with_given_periods ‹_› (iterate_le_iterate_of_le32 g R 0 6) (existsBounded.intStep g 1 6 (tr binaryEncode D _ d1 d2))
    ⟨_, st' (j := 9) g 0 6 (show _ ≤ A 9 R from by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods), PadicLevelBounds.projection_witness_of_irreducible D (of_bounded_representation_data c)⟩ fun f _ =>
      ⟨existsBounded.up (PadicLevelBounds.HasBoundedProjectiveCoords.exists_bounded_constant f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods)),
        existsBounded.up (PadicLevelBounds.CellAssignment.exists_indexed_projection_witness idealUnit PadicLevelBounds.CellAssignment.localShift_holds D (of_bounded_representation_data c) f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods | apply toPoint2 exists_model_with_given_periods))⟩
  have hSize := is_bounded_datum_mono3 s (iterate_le_iterate_of_le32 g R 0 9)
  exact existsBounded.intStep g 9 99 (h D n _ c.to_combined_input hSize.1 (size_at_most_of_bounded_datum hSize) (l.trans (iterate_le_iterate_of_le32 g R 6 9)) (existsBounded.intStep g 6 9 t)
    (auxiliary_data_shift g ws (c.mono (iterate_le_iterate_of_le32 g R 0 7)) (l.trans (iterate_le_iterate_of_le32 g R 6 7))).exceptionRateNNReal)
theorem combined_witness_bounds (fr : explicitStabilizerConstants) (dg : coordinateStabilizerBound S) (total_degree_aeval_le_sq : schemeStabilizerBound S) (h : combinedStabilizerBound S) (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (hDist7 : mainStatement F) (ws : X.uniformAuxiliaryCoordinateData F S)
    (scaleChain : X.DoubleCoverWithSmallBoundary F S) : UniformCombinedStabilizerWitnessBound (hxPolar F) S := fun D R c =>
  have s := hcLe2 c
  have d := (hDist7 D R _ s le_rfl).1
  existsBounded.intStep g 6 99 (h fr D _ (hDist7 D R _ s (iterate_le_iterate_of_le32 g R 1 6)).1 (correctedSubmonoid nm s (iterate_le_iterate_of_le32 g R 1 6))
    (existsBounded.intStep g 1 6 (dg fr D _ c.to_combined_input d (ws D _ R c le_rfl s.2.1.1).exceptionRateNNReal)) (existsBounded.up (scaleChain D R c) (iterate_le_iterate_of_le32 g R 1 6)) (existsBounded.intStep g 1 6 (total_degree_aeval_le_sq D _ d)))
theorem first_joint_of_inputs (ke : AuxiliaryDimensionWitnessBound) (h : FirstJointWitnessFromStabilizerAndSupport S) (g : MonotoneWithAckermannLowerBound F) (hDist7 : mainStatement F) (exceptionRateNNReal : UniformCombinedStabilizerWitnessBound F S) (pt : boundedFieldPointExistence S F) : UniformFirstJointWitnessBound (hxPolar F) S := fun D R c =>
  existsBounded.intStep g 1 99 (h ke D _ (hDist7 D R _ (hcLe2 c) le_rfl).1 (exceptionRateNNReal D R c) (pt D R _ (hcLe2 c) le_rfl))
theorem derive_indexed_scheme_bound (horizontalPoints : analyticDimensionBound S) (h : indexedSchemeStabilizerBound S) (g : MonotoneWithAckermannLowerBound F) (nu : X.NumericalBounds F) (ch : X.RankStatement F) (ta : X.uniformAuxiliaryChartBounds F) (hMain26 : stabilizerWitnessBounds F S) : IndexedSchemeStabilizerWitnessBound (hxPolar F) S :=
  fun D n R c l =>
  have b := (hcLe2 c).1
  have s := is_bounded_datum_mono3 (hcLe2 c) (iterate_le_iterate_of_le32 g R 0 8)
  existsBounded.intStep g 8 99 (h D n _ c.to_combined_input s.1 s.2.1.1 ((hMain26 D n R c l).1.up (iterate_le_iterate_of_le32 g R 1 8)) (existsBounded.intStep g 1 8 (horizontalPoints n _ (b.trans (le_ground_apply g R))
    (l.trans (le_ground_apply g R)) (nu n R b l) (ch n R b l) (ta n R b l))) ((hMain26 D n R c l).2.2.up (iterate_le_iterate_of_le32 g R 1 8)))
end PureShimuraBounds2.EffectiveStabilizerBounds
