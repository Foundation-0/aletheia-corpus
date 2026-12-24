/- Reading edition
Combines a global construction statement with bounded inverse polynomials to obtain an
explicit bound statement for every base datum and dimension.
-/

import P.PureShimura.U.UniformBasisDegreeTransfer
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.T.ThetaHeightAndGradedFamilyStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GradedRelations.H
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions domainComplexDimension Int IsNondegenerate2 HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance)
variable {D : Datum2} {κ κ' : Type} {β β' : ℝ}
theorem explicit_bound_of_global_construction : PureShimura2.FurtherProperties.gradedFamilyExistence → PureShimura2.FurtherProperties.gradedFamilySpanningCoords → PureShimura2.FurtherProperties.boundedHeightBasisExplicit := fun hFirstProp hSecondProp D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨hW0Pos, hSecondW⟩, h1⟩ := hFirstProp D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := hSecondProp η hSecondW D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => W + (W + W ^ n ^ 2) ^ c₂ := .of_dist_le2 <| show encodedChartWitness _ from by pb
  obtain ⟨a₂, p2⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := .of_dist_le2 <| show encodedChartWitness _ from by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, hW0Pos, fun D ι X t s hn b E M w B m0 hMBound ⟨k, hk⟩ => ?_⟩
  have hKLeW : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k hW0Pos
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have hQW := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 hMBound
  obtain ⟨r, z, w', v, hTraceBounds, topGram, hRatioBound, derivFourthValue, hZAux⟩ := h2 D ι X t s hn b E _ _ _ w _ F (grading_rep m0 hMBound) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, hTraceBounds, ⟨fun i => mem_coefficientSpace_iff2.1 (topGram.1 i), fun f h => topGram.2 f (mem_coefficientSpace_iff2.2 h)⟩, hRatioBound.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), derivFourthValue, fun l y u e x v0 z0 =>
      projectiveAlgBound_mono_coords (hZAux l y (mono28 u (by omega)) e (mono27 x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this
end PureShimura2.ModularFunctionBounds.GradedRelations.H
