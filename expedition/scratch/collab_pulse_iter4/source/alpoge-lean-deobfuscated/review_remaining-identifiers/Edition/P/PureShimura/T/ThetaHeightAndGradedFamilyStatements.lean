/- Reading edition
Defines thirteen quantitative statements about theta coordinates, isogenies, complex
structures and graded families, with polynomial height bounds. Each statement comes with a
coercion into a weaker downstream statement.
-/

import P.PureShimura.F.FurtherPropertiesHypothesisCatalogue
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.P.PeriodMapEffectiveStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FurtherProperties
open Matrix Complex MvPolynomial
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open ModularFunctionBounds (QuasiperiodicLift IsNonvanishingForm2)
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 thetaConstantAtLevel periodGraphQuotient toR intToRat IsInfinitesimallySymplectic EventuallyOnPositiveMultiples)
def thetaRatioConjugateFiniteness : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => ∀ τ ∈ siegelProof g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → Siegel2.NonzeroScalarProportional (thetaConstantAtLevel M τ) (σ ∘ thetaConstantAtLevel M τ) → ∀ i j,
    σ (thetaConstantAtLevel (M * N) τ i / thetaConstantAtLevel (M * N) τ j) ∈ T
theorem thetaRatioConjugateFiniteness.to_combined_input : thetaRatioConjugateFiniteness  → ThetaQuotientGaloisBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance thetaRatioConjugateFiniteness.coe : Coe (thetaRatioConjugateFiniteness ) (ThetaQuotientGaloisBound ) := ⟨thetaRatioConjugateFiniteness.to_combined_input⟩
section
variable {A κ : Type} (X : Set A)
end
def kernelGeneratorScalingBound : Prop := ∀ e, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition e) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → Condition X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, IsNondegenerate2 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    IsBoundedAlgebraic ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ IntegralBoundedRelation X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
theorem kernelGeneratorScalingBound.to_combined_input : kernelGeneratorScalingBound  → BoundedSeminormKernelGenerators  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance kernelGeneratorScalingBound.coe : Coe (kernelGeneratorScalingBound ) (BoundedSeminormKernelGenerators ) := ⟨kernelGeneratorScalingBound.to_combined_input⟩
def thetaHeightLevelChangeBound : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 12) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Condition M)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 12) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ τ ∈ Siegel2.siegelProof g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → HasBoundedRepresentative B (Siegel2.thetaConstantAtLevel M τ) →
  HasBoundedRepresentative ((B + N + 2) ^ c) (Siegel2.thetaConstantAtLevel (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    HasBoundedRepresentative ((B + N + 2) ^ c) (Sum.elim (fun i => Siegel2.thetaConstantAtLevel M (Siegel2.rationalSymplecticAction α τ) i ^ 2)
      fun i => ((hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂).det * Siegel2.thetaConstantAtLevel M τ i ^ 2)
theorem thetaHeightLevelChangeBound.to_combined_input : thetaHeightLevelChangeBound  → boundedCoordinateWitness  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance thetaHeightLevelChangeBound.coe : Coe (thetaHeightLevelChangeBound ) (boundedCoordinateWitness ) := ⟨thetaHeightLevelChangeBound.to_combined_input⟩
def commutingEndoThetaHeightBound : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 16) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Condition M)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 16) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ τ ∈ Siegel2.siegelProof g, ∀ (N : ℕ) (U : Set (Siegel2.MatrixFamily g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ Siegel2.hcLe2 τ * A.map Int.cast = A.map Int.cast * Siegel2.hcLe2 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  Siegel2.hcLe2 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → HasBoundedRepresentative ((N + 2) ^ c) (Siegel2.thetaConstantAtLevel M τ)
theorem commutingEndoThetaHeightBound.to_combined_input : commutingEndoThetaHeightBound  → thetaHeightFromCommutingMatrices  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance commutingEndoThetaHeightBound.coe : Coe (commutingEndoThetaHeightBound ) (thetaHeightFromCommutingMatrices ) := ⟨commutingEndoThetaHeightBound.to_combined_input⟩
def isogenyThetaSquareHeightBound : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 20) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 (PureShimuraBounds2.WeightedTensor.Condition M)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 20) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ τ ∈ siegelProof g, ∀ τ' ∈ siegelProof g, ∀ φ (N : ℕ) (B : ℝ) (Λ : CoordinateFamily g), 0 ≤ B → IsBoundedIsogeny2 N τ τ' φ →
  periodGraphQuotient τ' * hMem8 φ = Λ * periodGraphQuotient τ → HasBoundedRepresentative B (thetaConstantAtLevel M τ) →
    HasBoundedRepresentative ((B + N + 2) ^ c) (Sum.elim (fun i => thetaConstantAtLevel M τ i ^ 2) fun i => Λ.det * thetaConstantAtLevel M τ' i ^ 2)
theorem isogenyThetaSquareHeightBound.to_combined_input : isogenyThetaSquareHeightBound  → LinearDescentOfTrivialTorsionFiber  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance isogenyThetaSquareHeightBound.coe : Coe (isogenyThetaSquareHeightBound ) (LinearDescentOfTrivialTorsionFiber ) := ⟨isogenyThetaSquareHeightBound.to_combined_input⟩
def complexStructureEntryHeightBound : Prop := ∀ m, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition m) (PureShimuraBounds2.WeightedTensor.affineLineGrading 12) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (Q A : SquareMatrix m ℝ) (U : Set (SquareMatrix m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (Siegel2.intMatrixToReal2 u)ᵀ * Q = -(Q * Siegel2.intMatrixToReal2 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, IsBoundedAlgebraic (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
theorem complexStructureEntryHeightBound.to_combined_input : complexStructureEntryHeightBound  → ComplexStructureAlgebraicBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance complexStructureEntryHeightBound.coe : Coe (complexStructureEntryHeightBound ) (ComplexStructureAlgebraicBound ) := ⟨complexStructureEntryHeightBound.to_combined_input⟩
section
variable {g : ℕ} (D : Datum2) (τ : Vec2 D.n ℝ → CoordinateFamily g)
variable (M p b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) (Γ : Subgroup (IntGL D.n)) (B c : ℕ)
end
def thetaCharScaledColumnBound : Prop := ∀ p b, forAllApproximableFamilies (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 48)) (Sₜ := (PureShimuraBounds2.WeightedTensor.Condition p).conj2 (PureShimuraBounds2.WeightedTensor.Condition b)) fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀ → thetaChar D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, reindexRat l y = y → SubFamily D T y → ∀ T' ≥ (B + T + 2) ^ c, JointCoefficientBound D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
theorem thetaCharScaledColumnBound.to_combined_input : thetaCharScaledColumnBound  → BoxColumnHeightBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance thetaCharScaledColumnBound.coe : Coe (thetaCharScaledColumnBound ) (BoxColumnHeightBound ) := ⟨thetaCharScaledColumnBound.to_combined_input⟩
def homogeneousDenominatorFamily : Prop := ∀ e, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition e) (PureShimuraBounds2.WeightedTensor.affineLineGrading 16) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  Condition X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → HasSmoothConeCharts X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, IsBoundedAlgebraic ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
theorem homogeneousDenominatorFamily.to_combined_input : homogeneousDenominatorFamily  → denominatorBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance homogeneousDenominatorFamily.coe : Coe (homogeneousDenominatorFamily ) (denominatorBound ) := ⟨homogeneousDenominatorFamily.to_combined_input⟩
def integralBasisChangeInduction : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 88) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => ∀ q p b c₁, 0 < b → choices g M b → uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 88)) (Sₜ := (PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition p).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c₁)))))) fun c D B _ t => ∀ r τ 𝒥 Γ k,
  ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 → GradingRep D Γ B → TransformationBound D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, HasCompatibleGaloisLift D B' (t i) l → IntegralBasisChange D τ M p b 𝒥 Γ (B + B') c₁ l k) → IntegralBasisChange D τ M p b 𝒥 Γ B c 1 k
theorem integralBasisChangeInduction.to_combined_input : integralBasisChangeInduction  → ThetaSpanInductionStep  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance integralBasisChangeInduction.coe : Coe (integralBasisChangeInduction ) (ThetaSpanInductionStep ) := ⟨integralBasisChangeInduction.to_combined_input⟩
def integralBasisChangeOfIrreducible : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 64) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => ∀ D₀ n q p b c₁, isIrreducibleDatum D₀ → HasNonscalarAdjointCommutant D₀ → 0 < b → 0 < p → choices g M b → PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition p).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c₁)))))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 64) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) =>
  ∀ D ι r τ B 𝒥 Γ d k, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι B B → ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 → GradingRep D Γ B → d ≤ B →
    SeparatedByPoints D 1 τ (fun _ => Γ) D.X d → TransformationBound D τ M p b 𝒥 Γ B c₁ → IntegralBasisChange D τ M p b 𝒥 Γ B c 1 k
theorem integralBasisChangeOfIrreducible.to_combined_input : integralBasisChangeOfIrreducible  → uniformDegreeBoundStatement  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance integralBasisChangeOfIrreducible.coe : Coe (integralBasisChangeOfIrreducible ) (uniformDegreeBoundStatement ) := ⟨integralBasisChangeOfIrreducible.to_combined_input⟩
section
variable (D : Datum2) (y₀ : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (η : ℝ) (Γ : Subgroup (IntGL D.n)) (B T k : ℕ)
end
def gradedFamilySpanningCoords : Prop := ∀ η > 0, uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 80)) (Sₜ := PureShimuraBounds2.WeightedTensor.Lower η) fun c D X y₀ t => ∀ Γ Y B k β F, GradingRep D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  StructuralData D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (coefficientSpace D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ IsNonvanishingForm2 D Γ w v ∧ ∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → v y ≠ 0 →
      HasBoundedRepresentative ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
theorem gradedFamilySpanningCoords.to_combined_input : gradedFamilySpanningCoords  → boundedProjectiveInversePolynomials  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance gradedFamilySpanningCoords.coe : Coe (gradedFamilySpanningCoords ) (boundedProjectiveInversePolynomials ) := ⟨gradedFamilySpanningCoords.to_combined_input⟩
def thetaRatioActionHeightBound : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 32) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => ∀ n q p b c₁, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition g).conj2 ((PureShimuraBounds2.WeightedTensor.Condition M).conj2 ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition q).conj2 ((PureShimuraBounds2.WeightedTensor.Condition p).conj2 ((PureShimuraBounds2.WeightedTensor.Condition b).conj2 (PureShimuraBounds2.WeightedTensor.Condition c₁))))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 32) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (D : Datum2) l l' r r' τ τ' B B₀ 𝒥 scale22 γ φ y, D.n ≤ n → isIrreducibleDatum D →
  |(killingMatrix2 D.L ℤ).det| ≤ (B : ℕ) → IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀ → ApproximableFamily (g := g) D l r τ B q → ApproximableFamily D l' r' τ' B q → γ ∈ D.level2 3 → reindexRat l y = y →
  reindexRat l' (act2 γ y) = act2 γ y → SubFamily D B y → IsBoundedIsogeny2 B (τ y) (τ' (act2 γ y)) φ → 𝒥 y ≠ 0 → scale22 (act2 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    JointCoefficientBound D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ JointCoefficientBound D τ' B₀ p b scale22 (act2 γ y) T ((T + 2) ^ c₁)) →
  HasBoundedRepresentative ((B + 2) ^ c) (Sum.elim (totalVariationDistance D τ' M b scale22 (act2 γ y)) (D.idx5 (domainActionMatrix D γ) y ^ p • totalVariationDistance D τ M b 𝒥 y))
theorem thetaRatioActionHeightBound.to_combined_input : thetaRatioActionHeightBound  → thetaRatioHeightBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance thetaRatioActionHeightBound.coe : Coe (thetaRatioActionHeightBound ) (thetaRatioHeightBound ) := ⟨thetaRatioActionHeightBound.to_combined_input⟩
def gradedFamilyExistence : Prop := uniformTransferStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 96)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) CoordStepRel PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound (fun τ => (PureShimuraBounds2.WeightedTensor.Condition τ.1).conj2 (PureShimuraBounds2.WeightedTensor.Lower τ.2)) (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, StructuralData D y₀ t τ.2 (D.level2 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
theorem gradedFamilyExistence.to_combined_input : gradedFamilyExistence  → existsGradedFamily  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance gradedFamilyExistence.coe : Coe (gradedFamilyExistence ) (existsGradedFamily ) := ⟨gradedFamilyExistence.to_combined_input⟩
def boundedHeightBasisExplicit : Prop := uniformTransferStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 104)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) CoordStepRel PureShimuraBounds2.WeightedTensor.extendedPointMatrixBound PureShimuraBounds2.WeightedTensor.Condition (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.IsAutomorphicForm M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ IsNonvanishingForm2 D (D.level2 M) w' v ∧ ∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → v y ≠ 0 → z y ≠ 0 →
      HasBoundedRepresentative ((X + M + w + B + 2) ^ c) (z y)
theorem boundedHeightBasisExplicit.to_combined_input : boundedHeightBasisExplicit  → boundedHeightBasis  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance boundedHeightBasisExplicit.coe : Coe (boundedHeightBasisExplicit ) (boundedHeightBasis ) := ⟨boundedHeightBasisExplicit.to_combined_input⟩
end PureShimura2.FurtherProperties
