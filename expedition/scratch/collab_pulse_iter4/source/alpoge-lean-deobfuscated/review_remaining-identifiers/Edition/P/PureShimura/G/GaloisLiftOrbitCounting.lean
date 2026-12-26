/- Reading edition
Defines a statement bounding by a polynomial the number of conjugacy representatives of
Galois-compatible lifts under a graded subgroup, shows it implies adapted valuation
estimates, and proves it.
-/

import P.PureShimura.G.GradedAutomorphicFunctionAlgebra
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.U.UniformisationStatementVariants
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GradedRelations
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions domainComplexDimension Int IsNondegenerate2 HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {γ : IntGL D.n} {l t : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {B k Y : ℕ} {f g : Vec2 D.n ℝ → ℂ}
def GaloisLiftOrbitCount : Prop := uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 40)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X _ t => ∀ Γ Y B, GradingRep D Γ Y → ∃ s : Finset (SquareMatrix D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, HasCompatibleGaloisLift D B (t i) l → (IsTrivialOn D (realSquareMatrix l)).Nonempty ∧ (∃ γ ∈ Γ, queryKey γ * l * queryKey γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, HasCompatibleGaloisLift D B (t i) (queryKey γ * l * queryKey γ⁻¹)
theorem GaloisLiftOrbitCount.to_combined_input : GaloisLiftOrbitCount  → AdaptedValuationEstimates  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance GaloisLiftOrbitCount.coe : Coe (GaloisLiftOrbitCount ) (AdaptedValuationEstimates ) := ⟨GaloisLiftOrbitCount.to_combined_input⟩
theorem galois_lift_orbit_count_holds (gp : QuadraticFieldExtensionBound) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (left_independent_input_proof : BoundedFixedPointRepresentatives) (thirdInput2 : SmallPointNearFixedLocus) (reduction_framework_holds : CenterConfigurationExplicitStatement) : GaloisLiftOrbitCount := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := reduction_framework_holds D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := thirdInput2 n, left_independent_input_proof n
  obtain ⟨c, hc⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := .of_dist_le2 <| show encodedChartWitness _ from by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, hPartTwo, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, hAdjointPairs, -, k⟩ := k i
  obtain ⟨hOneLeITwo, -, hAlphaAddThreeLe⟩ := k B l m
  have x : ∃ x, x ∈ IsTrivialOn D (realSquareMatrix l) := m.elim fun α a => ⟨reindexRat α (reindexRat ι y₀), a.1.1.2.2.2 _ hPartTwo.1, by
    change reindexRat _ _ = _
    rw [← reindexRat_mul l, a.2, reindexRat_mul, hAdjointPairs]⟩
  obtain ⟨y₁, hy1Mem, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ hOneLeITwo hAlphaAddThreeLe x.choose_spec
  obtain ⟨γ, g, q, hBoundedPreds, hGammaSecond, -⟩ := s2 l y₁ hOneLeITwo (denomBound_mono hAlphaAddThreeLe (by omega)) hy1Mem.2 (spreadGain_mono y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, hBoundedPreds, by rw [← hGammaSecond, mul_assoc, (mul_inv_cast2 γ).1, mul_one]⟩⟩,
    fun γ g => conj_congruence gp inner_frame_apply_eq_matrix_sum s (L.1 g) m⟩
variable (D Γ)
variable {D Γ}
end PureShimura2.ModularFunctionBounds.GradedRelations
