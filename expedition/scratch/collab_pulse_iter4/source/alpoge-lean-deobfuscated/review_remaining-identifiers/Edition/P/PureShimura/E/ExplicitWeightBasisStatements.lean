/- Reading edition
Defines explicit-exponent versions of weight-basis statements for network transfer,
residue basis degree, rank drop and symplectic period realization, and shows each one
implies its existential counterpart.
-/

import P.PureShimura.H.HodgeRepresentationLiftData
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open Siegel2 (CoordinateFamily MatrixFamily)
section
variable {D : Datum2} {m : ℕ} (ρ : Fin D.n → SquareMatrix m ℚ) (ψ a : SquareMatrix m ℚ) (z : SquareMatrix m ℝ)
end
def networkUniformSchema (degree19 : ℕ) (Sₜ : PureShimuraBounds2.WeightedTensor.KernelTestBounds) (P : ℕ → ∀ (D : Datum2) {m : ℕ}, (Fin D.n → SquareMatrix m ℚ) → SquareMatrix m ℚ → SquareMatrix m ℚ → SquareMatrix m ℝ → Vec2 D.n ℝ → (Fin 2 → SquareMatrix D.n ℚ) →
    (Fin 2 → SquareMatrix m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition m).conj2 (Sₜ))) degree19 PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (D : Datum2) ρ ψ a z y t e X q, D.n ≤ n →
  HasLocalFactorNetwork (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q
def localNetworkTransferExplicit : Prop := ∀ D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀, GaussianFiltrationData (D := D₀) (m := m₀) ρ₀ backMap a₀ y₀ z₀ t₀ e₀ → IsPositiveDefiniteAt ρ₀ backMap z₀ y₀ → ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.residualTerm2 ρ₀ backMap a₀ y₀ z₀ t₀ e₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 24) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.residualTerm2 ρ₀ backMap a₀ y₀ z₀ t₀ e₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 24) PureShimuraBounds2.WeightedTensor.Condition fun (q : ℚ) =>
  ∀ D ι X t, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → ∃ m ρ ψ a z e, HasLocalFactorNetwork (m := m) ρ ψ a z (reindexRat ι y₀) t e ((X + 2) ^ c) q ∧
    shareChannel ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e ((X + 2) ^ c)
theorem localNetworkTransferExplicit.to_combined_input : localNetworkTransferExplicit  → linearGrowth  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance localNetworkTransferExplicit.coe : Coe (localNetworkTransferExplicit ) (linearGrowth ) := ⟨localNetworkTransferExplicit.to_combined_input⟩
def boundedResidueBasisDegreeExplicit : Prop := networkUniformSchema (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 48)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ FrameworkConditions D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, IsPositiveDefiniteAt ρ ψ z y) ∧
  (∀ B α i, neatCompatibleMonoid D B α → ∃ e', HasIntertwiningLift ρ ψ a (realSquareMatrix α) (e i) e' ∧ hasBoundedDenominator ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.level2 3,
    queryKey γ * α * t i * α⁻¹ = α * t i * α⁻¹ * queryKey γ → HasIntertwiningLift ρ ψ a (realSquareMatrix (queryKey γ * α)) (e i) e') ∧
  ∀ γ ∈ D.level2 3, ∃ A : SquareMatrix m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (Transfer4.queryKey A)ᵀ * ψ * Transfer4.queryKey A).trace ≤ (X + 2) ^ c ∧ Transfer4.queryKey A * a = a * Transfer4.queryKey A ∧
    ∀ x, realSquareMatrix (Transfer4.queryKey A) * rhoCombination ρ x = rhoCombination ρ (act2 γ x) * realSquareMatrix (Transfer4.queryKey A)
theorem boundedResidueBasisDegreeExplicit.to_combined_input : boundedResidueBasisDegreeExplicit  → BoundedResidueBasisDegree  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance boundedResidueBasisDegreeExplicit.coe : Coe (boundedResidueBasisDegreeExplicit ) (BoundedResidueBasisDegree ) := ⟨boundedResidueBasisDegreeExplicit.to_combined_input⟩
def boundedResidueBasisDegreeReduction : Prop := QuadraticFieldExtensionBound → NumericalDomainBounds → ReductionTheoryBounds → IntegralKernelBasisBounds → SmallPointNearFixedLocus → BoundedThetaSetupExists → boundedResidueBasisDegreeExplicit
def rankDropBoundExplicit : Prop := ∀ D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀, GaussianFiltrationData (D := D₀) (m := m₀) ρ₀ backMap a₀ y₀ z₀ t₀ e₀ → PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.residualTerm2 ρ₀ backMap a₀ y₀ z₀ t₀ e₀) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Lower fun η => η > 0 ∧ ∀ D ι X t m ρ ψ a z e q,
  AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → HasLocalFactorNetwork (m := m) ρ ψ a z (reindexRat ι y₀) t e X q → shareChannel ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, neatCompatibleMonoid D B (α i) ∧ l i * α i = α i * t i ∧ HasIntertwiningLift ρ ψ a (realSquareMatrix (α i)) (e i) (e' i)) →
    nearTwistedFixedPoint D (reindexRat ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem rankDropBoundExplicit.to_combined_input : rankDropBoundExplicit  → rankDropBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance rankDropBoundExplicit.coe : Coe (rankDropBoundExplicit ) (rankDropBound ) := ⟨rankDropBoundExplicit.to_combined_input⟩
def symplecticPeriodRealizationExplicit : Prop := ∀ m, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition m) (PureShimuraBounds2.WeightedTensor.affineLineGrading 16) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (ψ a : SquareMatrix m ℚ) (X : ℕ) (u : Fin 2 → SquareMatrix m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → hasBoundedDenominator X ψ → hasBoundedDenominator X ψ⁻¹ → hasBoundedDenominator 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {realSquareMatrix a} ∧ u i ^ 2 = -1) → (∃ Q : SquareMatrix m ℝ, Q.PosDef ∧ (realSquareMatrix a)ᵀ * Q = -(Q * realSquareMatrix a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → CoordinateFamily g) (Z : Fin 2 → Set (MatrixFamily g ℤ)), (∀ i, τ i ∈ Siegel2.siegelProof g ∧
    Siegel2.hcLe2 (τ i) ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' Z i) ∧ ∀ A ∈ Z i, symplecticTrace A ≤ (X + 2) ^ c ∧ Siegel2.IsInfinitesimallySymplectic A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : SquareMatrix m ℝ) (e : Fin 2 → SquareMatrix m ℚ) (B : ℕ), Q.PosDef → j * realSquareMatrix a = realSquareMatrix a * j → jᵀ * realSquareMatrix ψ + realSquareMatrix ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ hasBoundedDenominator B (e i) ∧ j * realSquareMatrix (e i) = realSquareMatrix (e i) * j ∧
        j ^ 2 * realSquareMatrix (e i) = -realSquareMatrix (e i) ∧ Q * realSquareMatrix (e i) = realSquareMatrix ψ * j * realSquareMatrix (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → IsPrimrecBoundedIndex a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ Siegel2.SymplecticIndex g) (Fin m ⊕ Siegel2.SymplecticIndex g) ℚ, Db ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (Siegel2.hcLe2 (τ 0)) =
          fromBlocks j 0 0 (Siegel2.hcLe2 (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
theorem symplecticPeriodRealizationExplicit.to_combined_input : symplecticPeriodRealizationExplicit  → symplecticPeriodRealization  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance symplecticPeriodRealizationExplicit.coe : Coe (symplecticPeriodRealizationExplicit ) (symplecticPeriodRealization ) := ⟨symplecticPeriodRealizationExplicit.to_combined_input⟩
end PureShimura2.ModularFunctionBounds
