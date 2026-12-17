/- Reading edition
Combines the weighted versions of the core hypotheses to derive the weight basis statement
for the adic lift reduction.
-/

import P.PureShimura.A.AutomorphyFactorsAndProjectorDeterminants
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitModularApproximationStatements
import P.PureShimura.W.WeightedApproximableFamilyBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open HasLocalProductExpansion (parameterFiber)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y : Vec2 D.n ℝ} {B₀ : Frame2 D.L D.y₀}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
end
section
variable (h : ApproximableFamily D l r τ B q) (hB : IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀) {𝒥 : Vec2 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : ArithmeticCompatibleForms l τ B₀ p b 𝒥 C)
  (hy : y ∈ IsTrivialOn D (realSquareMatrix l))
include hB
include P hy
end
theorem weighted_weight_basis_assembly (k : ModelDimensionFormula) (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (nu : NumericalDomainBounds) (hRate3 : ReductionTheoryBounds) (periodInput2 : IntegralKernelBasisBounds) (sp : complexStructureEntryHeightBound) (exceptionRateNNReal : SmallPointNearFixedLocus) (hkLe3 : SmallFixedPointApprox) : ModularFunctionBounds.jacobianPowerRepresentationExplicit := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, holomorphic h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 hCond x hx => ?_⟩
    replace h := approximable_family_mono_bound h (Nat.le_add_right B (killingMatrix2 D.L ℤ).det.natAbs)
    have hAbsKillingDetLe : |(killingMatrix2 D.L ℤ).det| ≤ (B + (killingMatrix2 D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := EntrywiseAnalyticAt.P.eventual_base_mem (D := D)
    obtain ⟨C', P⟩ := exists_compatible_forms_of_norm_identity h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (approximable_families_spread_bound exceptionRateNNReal hkLe3 n g q).choose_spec2 D l r τ _ n1 s1 hAbsKillingDetLe h x hx
    obtain ⟨_, _, _, -, t⟩ := (main_theorem10 gatherAt nu hRate3 periodInput2 sp n g q).choose_spec2 D l r τ _ n1 s1 hAbsKillingDetLe h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact automorphy_factor_transform h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, hCond⟩ hx⟩
end PureShimura2.SubdataAndModularForms.R
