/- Reading edition
Defines constant-tracked statements on approximable families covering congruence
membership, bounded symplectic bases, period map structure, determinant factors,
equivariance and modular growth, each coerced to its untracked counterpart.
-/

import P.PureShimura.T.ThetaPeriodMapFrameworkStatements
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 thetaConstantAtLevel periodGraphQuotient toR intToRat IsInfinitesimallySymplectic EventuallyOnPositiveMultiples)
open MvPolynomial
section
variable {g : ℕ}
variable (D : Datum2) (l : SquareMatrix D.n ℚ) (r : Fin D.n → MatrixFamily g ℚ) (τ : Vec2 D.n ℝ → CoordinateFamily g)
end
def forAllApproximableFamilies (degree19 : ℕ) (Sₜ : PureShimuraBounds2.WeightedTensor.KernelTestBounds) (P : ℕ → ℚ → ∀ (D : Datum2) {g : ℕ}, SquareMatrix D.n ℚ → (Fin D.n → MatrixFamily g ℚ) → (Vec2 D.n ℝ → CoordinateFamily g) → ℕ → Prop) : Prop :=
  ∀ n g q, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 (Sₜ)))) degree19 PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (D : Datum2) l r τ B, D.n ≤ n → isIrreducibleDatum D → |(killingMatrix2 D.L ℤ).det| ≤ (B : ℕ) → ApproximableFamily (g := g) D l r τ B q → P c q D l r τ B
def nearIntegerCongruenceMembership : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => (PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Condition M)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun b => b > 0 ∧ choices g M b) ∧ ∀ δ : Siegel2.SubFamily g, Siegel2.CongruentMod (2 * M ^ 2) δ.1 1 → δ ∈ Siegel2.diagonal_equalizer_stable g M
theorem nearIntegerCongruenceMembership.to_combined_input : nearIntegerCongruenceMembership  → FrobeniusChoiceStatement  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance nearIntegerCongruenceMembership.coe : Coe (nearIntegerCongruenceMembership ) (FrobeniusChoiceStatement ) := ⟨nearIntegerCongruenceMembership.to_combined_input⟩
def boundedSymplecticBasisChange : Prop := ∀ m, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition m) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (ψ e : SquareMatrix m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → hasBoundedDenominator B ψ → hasBoundedDenominator B ψ⁻¹ → hasBoundedDenominator B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (SymplecticIndex g) (Fin m) ℚ) (σ' : Matrix (Fin m) (SymplecticIndex g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ Db ((B + 2) ^ c) σ ∧ Db ((B + 2) ^ c) σ'
theorem boundedSymplecticBasisChange.to_combined_input : boundedSymplecticBasisChange  → AuxiliaryPolynomialExistence4  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance boundedSymplecticBasisChange.coe : Coe (boundedSymplecticBasisChange ) (AuxiliaryPolynomialExistence4 ) := ⟨boundedSymplecticBasisChange.to_combined_input⟩
def complexStructureEntryHeightBound : Prop := ∀ m, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition m) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (Q A : SquareMatrix m ℝ) (U : Set (SquareMatrix m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (Siegel2.intMatrixToReal2 u)ᵀ * Q = -(Q * Siegel2.intMatrixToReal2 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, IsBoundedAlgebraic (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
theorem complexStructureEntryHeightBound.to_combined_input : complexStructureEntryHeightBound  → ComplexStructureAlgebraicBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance complexStructureEntryHeightBound.coe : Coe (complexStructureEntryHeightBound ) (ComplexStructureAlgebraicBound ) := ⟨complexStructureEntryHeightBound.to_combined_input⟩
def periodMapLocalStructure : Prop := forAllApproximableFamilies (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 24)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c _ D g l r τ B => (∀ i j, ∃ f, D.IsHolomorphicAtIdentity f ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), τ y i j = f y) ∧
  Set.InjOn τ (IsTrivialOn D (realSquareMatrix l)) ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), (∀ x ∈ IsTrivialOn D (realSquareMatrix l), ∃ Λ : CoordinateFamily g, Λ.det ≠ 0 ∧
    periodGraphQuotient (τ x) * (1 + ∑ k, D.co y x k • hMem8 (r k)) = Λ * periodGraphQuotient (τ y)) ∧ ∀ Z, IsReduced2 D Z y → (∃ δ : Siegel2.SubFamily g, ∀ i j,
      |hcLe2 (Siegel2.act2 δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (SubFamily D Z y → ∃ U : Set (MatrixFamily g ℤ), hcLe2 (τ y) ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' U) ∧
        ∀ A ∈ U, IsInfinitesimallySymplectic A ∧ symplecticTrace A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
theorem periodMapLocalStructure.to_combined_input : periodMapLocalStructure  → PeriodMapProperties  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance periodMapLocalStructure.coe : Coe (periodMapLocalStructure ) (PeriodMapProperties ) := ⟨periodMapLocalStructure.to_combined_input⟩
def periodMapStructureOfInputs : Prop := PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis → NumericalDomainBounds → ReductionTheoryBounds → IntegralKernelBasisBounds → periodMapLocalStructure
def periodImagDetFactorIdentity : Prop := ∀ n g q, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Condition q))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (p : ℕ) => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Condition q))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (b : ℕ) => 0 < p ∧ 0 < b ∧ ∀ (D : Datum2) l r τ B, D.n ≤ n → isIrreducibleDatum D → ApproximableFamily (g := g) D l r τ B q →
  ∃ 𝒥, D.IsHolomorphicAtIdentity 𝒥 ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p = ((τ y).map im).det ^ b
theorem periodImagDetFactorIdentity.to_combined_input : periodImagDetFactorIdentity  → jacobianIdentity  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance periodImagDetFactorIdentity.coe : Coe (periodImagDetFactorIdentity ) (jacobianIdentity ) := ⟨periodImagDetFactorIdentity.to_combined_input⟩
def periodMapEquivariance : Prop := forAllApproximableFamilies (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 40)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, GradingRep D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : Siegel2.SubFamily g,
  Siegel2.CongruentMod N δ.1 1 ∧ ∀ y ∈ D.X, τ (act2 γ y) = Siegel2.act2 δ.1 (τ y)
theorem periodMapEquivariance.to_combined_input : periodMapEquivariance  → CongruenceLiftOfLevel  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance periodMapEquivariance.coe : Coe (periodMapEquivariance ) (CongruenceLiftOfLevel ) := ⟨periodMapEquivariance.to_combined_input⟩
def automorphicFormGrowthBound : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 48) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => ∀ (D : Datum2) r τ B q p b 𝒥, isIrreducibleDatum D → ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (thetaConstantAtLevel (M * N) (τ y)) P) ∈ D.polynomialGrowthFunctions) ∧
    ∀ Γ Y k f, GradingRep D Γ Y → coefficientSpace D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖totalVariationDistance D τ M b 𝒥 y‖ ^ k
theorem automorphicFormGrowthBound.to_combined_input : automorphicFormGrowthBound  → BoundedPolynomialForIntegrality  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance automorphicFormGrowthBound.coe : Coe (automorphicFormGrowthBound ) (BoundedPolynomialForIntegrality ) := ⟨automorphicFormGrowthBound.to_combined_input⟩
section
variable {g : ℕ} (D : Datum2) (τ : Vec2 D.n ℝ → CoordinateFamily g) (M p b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) (Γ : Subgroup (IntGL D.n)) (B c : ℕ)
end
end PureShimura2.SubdataAndModularForms
