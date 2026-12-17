/- Reading edition
Defines propositions for lifting ring maps through étale charts when a minor determinant
is a unit, together with implications leading to Frobenius lifts and to compatible root
extraction.
-/

import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.P.PolynomialRootExtractionStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Polynomial Datum2
open Transfer4 (RulePiece queryKey Eqv logT coordWeight)
open SourceHypotheses (Good Condition)
open PadicFrobeniusLift (tailComplementSum)
open Top (TriBits)
open LatticeModel (isAdmissibleTorusPoint isFixedTorusConjugate)
variable (D : Datum2)
variable {D}
section
variable {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : LatticeModel.Environment D C p)
end
def etaleUnitMinorLifting : Prop := LatticeModel.forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def ArithmeticForwardStepsExist (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 (PureShimuraBounds2.Y.Condition D)) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun (k : TriBits) => FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, isAdmissibleTorusPoint D 𝔱 x → SeparatedByPoints D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : RulePiece q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀)) → (S.C D).GaloisCompatibleData w.σ x x u → ∃ ψ, isFixedTorusConjugate D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (queryKey (u M))) ∧ ∀ (z : Vec2 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • permutationTags x) *ᵥ z = (k : ℂ) • z → normProduct.ratMatrixToComplex ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def mainStepImplication : Prop := StabilizerFixesCentralizerModLevel → TorsionReductionRigidity → FixingEndomorphismProperties → unipotentGrowth → FrobeniusWeightCompatibility → ∀ S, LatticeModel.EnvironmentExistsForPlace S → ArithmeticForwardStepsExist S
def frobeniusLiftImplication : Prop := LinearGroup.FrobeniusNorm → LinearGroup.ValuationMatrixBounds → StabilizerFixesCentralizerModLevel → TorsionReductionRigidity → FixingEndomorphismProperties → ThetaTorsionAndClosedSubgroupBounds → unipotentGrowth → FrobeniusPolynomialInterpolation → ∀ S, ArithmeticForwardStepsExist S → LatticeModel.RationalFrobeniusLiftExists S
def rootExtractionImplication : Prop := FixingEndomorphismProperties → polynomialRootOfLocalRoots → padicMatrixTorsionExponent → LatticeModel.CompatibleRootExtraction
variable (C : D.ThetaFamilyData) (l : ℕ) [Fact l.Prime]
end PureShimura2.hasTranslationInvariantSize
