/- Reading edition
States uniform bounds for algebraic numbers of controlled height, covering local
integrality, primitive elements of two numbers, factorial Galois powers fixing fields, and
inverse matrices.
-/

import P.SpecialPoints.Q.QuantitativeReductionStatements
import P.PureShimura.P.PAdicTorusApproximationByIsogenies
import P.PureShimura.F.FrobeniusLiftAndBoundLemmas
import P.PureShimura.P.PadicEmbeddingIntoValuationRing
import P.PureShimura.G.GaloisRestrictionAndFrobeniusRoots

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction
open Matrix PureShimura2 PureShimura2.LatticeModel PureShimuraBounds2.Setup6
open PureShimura2.LatticeModel.B (U)
def localIntegralityBound : Prop := ∀ R (a : ℂ), ScaleAtLeast65536 R → flagWeightsSatisfy R a → ∃ c ≤ A 9 R, rowSchedule (FrobeniusChartsAndTransfer.GaloisTorusUnits.algebraic_mem_range_of_large_prime (a := a)) c
def UniformBoundedAlgebraicWitness : Prop := ∀ R (a : ℂ), ScaleAtLeast65536 R → flagWeightsSatisfy R a → ∃ c ≤ A 9 R, rowSchedule (B.algebraic_mem_valuationRing_of_large_prime (a := a)) c
def boundedPrimitiveElement : Prop := ∀ R (a b : ℂ), ScaleAtLeast65536 R → flagWeightsSatisfy R a → flagWeightsSatisfy R b → ∃ z : ℂ, flagWeightsSatisfy (A 9 R) z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ a = a ∧ σ b = b
def factorialPowerFixesField : Prop := ∀ R (a : ℂ), flagWeightsSatisfy R a → ∀ σ : ℂ ≃+* ℂ, hasTranslationInvariantSize.Invariant2 (.adjoin ℚ {a}) (σ ^ R.factorial)
def boundedMatrixInverse : Prop := ∀ R n (P : SquareMatrix n ℂ), ScaleAtLeast65536 R → n ≤ R → (∀ i j, flagWeightsSatisfy R (P i j)) → flagWeightsSatisfy (A 9 R) P.det⁻¹ ∧ ∀ i j, flagWeightsSatisfy (A 9 R) (P⁻¹ i j)

end PureShimuraBounds2.QuantitativeReduction
