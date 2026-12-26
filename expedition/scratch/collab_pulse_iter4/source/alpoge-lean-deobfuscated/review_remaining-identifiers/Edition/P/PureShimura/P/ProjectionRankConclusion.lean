/- Reading edition
Derives the final projection rank statement from the global positivity hypothesis by
applying the polynomial rate result for the rank gap scale.
-/

import P.PureShimura.G.GroundAlgebraRationalFibers
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.R.RankGapPolynomialRate
import P.PureShimura.E.ExplicitWeightBasisStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ProjectionRank
open Matrix NormedSpace SubmoduleModel PureShimura2.L PureShimura2.scaleFactor5.SpanProjection Module
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair AdmissibleExtension ExponentVector)
open SubdataAndModularForms (hPolar GaussianFiltrationData)
open SubdataAndModularForms.A
open ScalarDescent (tensor2 mem_kernelImage_iff rank_eq_rank_mul_add_finrank_meet linearCombo slotDegree exp_pair_mem aeval_pair_mem3)
section
variable {m m₀ : ℕ} {𝔅 : Subalgebra ℚ (SquareMatrix m₀ ℚ)} (κ : 𝔅 →ₐ[ℚ] SquareMatrix m ℚ) (a P : SquareMatrix m ℝ) {x : SquareMatrix m₀ ℝ} {y : SquareMatrix m ℝ}
variable {κ a P}
end
variable {D : Datum2} {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ} {y : Vec2 D.n ℝ}
theorem rank_statement_of_positivity (pos : GlobalPositivityFromOnePoint) : rankDropBoundExplicit := rank_gap_scale_rate pos
end PureShimura2.ModularFunctionBounds.ProjectionRank
