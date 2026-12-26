/- Reading edition
Defines a family of intermediate propositions with tower-exponential parameter bounds
covering place estimates, segment outputs, prime-avoiding levels, unipotent specials,
approximable reductions, field generation and Frobenius conditions.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.MixedShimura.T.ThetaGaloisLevelStructureStatements
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSmallRationalPoint IsSpanQuotient upper_companion StructuralData IsShortProduct IsValuationCompatible isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
open GrowthBounds (E ScaleAtLeast65536)

def PlaceBoundOrSmallSpecial (j b : ℕ) (g r M : ℕ) (P : CoordinateFamily (g + r) → CoordinateFamily (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, c ≤ b ∧ ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, B ≤ E j (b + ⌈A⌉₊) ∧
  ∀ (𝔲 : Sub r) (T T' : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y y', depth4 𝔲 →
    specializationData4 M T k y → specializationData4 M T' k y' →
    (LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ smallAdmissibleCorrespondence 𝔲 (A ^ c) T T') ∧
    (LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧ P T T' O ∧
      (T' ∉ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) ∨ DiagonalTorsion M 𝔲 T' O)) (ht y / A + A ^ c) ∨ hasSmallSubSpecial 𝔲 B T')
def LambdaSystemBound (g r M b : ℕ) : Prop := ∀ m n, ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → b ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 10 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  Datum2 I C t S X Z T ξ ev N → FieldInequalityAt I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, countingCurveCriterion I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = netParams (fun i => val ev (T i)) ∧ principalSymmetricBlock false p.2.1 = T₁ ∧ principalSymmetricBlock true p.2.1 = T₂ ∧ p.2.2 = S
def SegmentOutputsStatement : Prop := ∀ g r M (Y : ℕ), ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → Y ≤ R₀ → ∃ B : ℕ, B ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : SubFamily (g + r)) (N : ℕ) t, PairedMonodromyData ρ π 𝒯 → depth4 𝔲 → FixesLowVectors κ → Control Y κ.1 → b ∈ siegelBlockMatrices g r →
  (fun j => cond j (act2 κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, SizeAtMost2 (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) N →
  SpannedByBounded (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) (reindexedBlockDiagonal (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, Siegel2.HasBoundedDuplicationModel (intToRat (ρ true γ * κ * (ρ false γ)⁻¹).1) (beta2 𝔲 (s false)) (beta2 𝔲 (s true))) →
    ∀ α : Bool → SubFamily (g + r), (∀ j, FixesLowVectors (α j)) → (α true)⁻¹ * κ * α false ∈ degree_closure_realization g r M →
      SegmentOutputs (M := M) 𝔲 N B (act2 (α false)⁻¹.1 (s false)) (act2 (α true)⁻¹.1 (s true)) (.inl t)
def PrimeAvoidingLevelStatement : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → Siegel2.uniformHeightOrSubspace.IsAffineModFour y → 2 ≤ B → (∀ k γ, IsShortProduct A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, IsSpanQuotient K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
def UnipotentSpecialStatement : Prop := ∀ g r, ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 20 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily (g + r)) π 𝒯 (R : G) (N : ℕ), PairedMonodromyData ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → IsInfinitesimallySymplectic ((ρ true R).1 - 1) → castBlock (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, SizeAtMost2 (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) N → (∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) (reindexedBlockDiagonal (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, intToRat ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (beta2 (symmetricSpan r) (s true)).normalizer) → isSpecialUpTo ((N + 2) ^ c) (s true)
def ApproximableReductionStatement : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 40 R₀ ∧
  ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair (augmentedCoordinates g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  ApproximableFamily c₀ X h S Γ ρ → ∃ s y n β remaining_condition T π, ∃ (A : Set Γ) (α : Bool → SubFamily (g + r)), PeriodicBranchData (complexify2 h) S Γ ρ X s y n β remaining_condition T ∧
    PairedMonodromyData ρ π (paired_common_condition_proof S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, FixesLowVectors (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      Control (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ Control (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : SubFamily (g + r)) b, FixesLowVectors κ → isCuspLimit (fun u => principalSymmetricBlock false (β i u).1) b → isCuspLimit (fun u => principalSymmetricBlock true (β i u).1) (act2 κ.1 b) →
      Control (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ paired_common_condition_proof S, SizeAtMost2 (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) (X ^ c) ∧
      SpannedByBounded (beta2 ⊥ (reindexedBlockDiagonal (act2 (α false).1 (a false)) (act2 (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ paired_common_condition_proof S, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) (reindexedBlockDiagonal (P false) (P true))
def SpecialUpToSmallSubStatement : Prop := ∀ g r, ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ E 2 R₀ ∧
  ∀ (X : ℝ) (𝔲 : Sub r), depth4 𝔲 → ∀ T ∈ siegelBlockMatrices g r, isSpecialUpTo X T → hasSmallSubSpecial 𝔲 (⌊(X + 2) ^ c⌋₊) T
def CongruenceOrbitStatement : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ E 42 R₀ ∧
  ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, B ≤ E 21 (E 42 R₀ + X) ∧ ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair (augmentedCoordinates g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → ApproximableFamily c₀ X h S Γ ρ →
  ∃ s y n β remaining_condition T, PeriodicBranchData (complexify2 h) S Γ ρ X s y n β remaining_condition T ∧ ∀ (K : ℕ) (κ : Fin n → SubFamily (g + r)) (t : CaseIndex g r M), ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧
    (levelPowerOperator : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, depth4 𝔲 →
      Module.finrank ℚ (beta2 𝔲 (principalSymmetricBlock false p.2.1)) = Module.finrank ℚ (beta2 𝔲 (principalSymmetricBlock true p.2.1)) →
      SegmentOutputs 𝔲 (X ^ c) B (principalSymmetricBlock false p.2.1) (principalSymmetricBlock true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        hBound6 ρ (fun u => (β i u).1) (κ i) (T i) t → IsSpanQuotient K c fun γ : Γ => ∃ γ', IsCongruentUpToUnit l t.isLeft (transformedAction ρ (κ i) (T i) γ t)
          (transformedAction ρ (κ i) (T i) γ' t) ∧ CaseMatrixCondition (l ^ n₀) 𝔲 (principalSymmetricBlock false p.2.1) (principalSymmetricBlock true p.2.1) t (transformedAction ρ (κ i) (T i) γ' t)
def FieldGenerationStatement : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : PairedEvaluationData g r 𝕃) (L : ℕ), Datum2 I C t S X Z T ξ ev N → Odd L → G.withinBounds I c₀ ξ → (∀ k, G.ζ L k ∈ integralHull T) ∧
  (∀ a, BoundedWittIndex L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ integralHull T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ integralHull T) ∧ FiniteDimensional (baseKernel T) (G.K L T ξ) ∧
  Module.finrank (baseKernel T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (baseKernel T) (Set.range x) ∧ ∀ i, diagonalEqualizer T (x i) (X ^ c) (2 ^ X ^ c)
def GaloisFrobeniusStatement : Prop := ∀ g r M m n, Lw g M → ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → LambdaSystemBound g r M R₀ →
  ∃ C c : ℕ, C ≤ E 10 R₀ ∧ c ≤ E 54 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ E 22 (E 54 R₀ + X) ∧
  ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), Datum2 I C t S X Z T ξ ev N → FieldInequalityAt I c₀ T₁ T₂ S → X ^ c ≤ Z → depth4 𝔲 →
  Module.finrank ℚ (beta2 𝔲 T₁) = Module.finrank ℚ (beta2 𝔲 T₂) → SegmentOutputs 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (levelPowerOperator : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < levelPowerOperator ∧
    levelPowerOperator ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → X ^ c < l → ∃ (n₀ e : ℕ) (G : PairedEvaluationData g r 𝕃) (altEval : integralClosureSubring T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[baseKernel T] 𝕃)), 0 < n₀ ∧ Datum2 I C t S X Z T ξ altEval N ∧ G.withinBounds I c₀ ξ ∧
      G.IsSpecialization3 c₀ (T 0) e (l ^ n₀) (val altEval) T₁ T₂ ∧
      (∀ a, BoundedWittIndex (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ integralClosureSubring T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ integralClosureSubring T) ∧
      SeparatedByPoints T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (baseKernel T) (G.K l T ξ) ∧ IsSaturated2 O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[baseKernel T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → liftExists4 (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (Siegel2.uniformHeightOrSubspace.bracket2 O σ) M) ∧
        (SubmoduleModel (l ^ n₀) (CaseMatrixCondition (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (Siegel2.uniformHeightOrSubspace.bracket2 O σ) t → upper_companion (G.K l T ξ) σ ∈ 𝓑)
def NumberFieldPlaceStatement : Prop := ∀ g r M m, Lw g M → ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → m ≤ R₀ → LambdaSystemBound g r M R₀ →
  ∃ C c : ℕ, C ≤ E 11 R₀ ∧ c ≤ E 66 R₀ ∧ ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, B ≤ E 25 (E 66 R₀ + P) ∧
  ∀ (I : RefinementWitness g r M m) (c₀ : LayeredIndex g M) t
  (T T' : CoordinateFamily (g + r)) (𝔲 : Sub r) (k : ComplexSubfield) [NumberField k] (y : Fin m → k), FieldInequalityAt I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → depth4 𝔲 → Module.finrank ℚ (beta2 𝔲 T) = Module.finrank ℚ (beta2 𝔲 T') → SegmentOutputs 𝔲 (P ^ c) B T T' t ∨
    LaurentPoly k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → relMatrix (l ^ n) (CaseMatrixCondition (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (hom_isSaturated_mono (l ^ n) c₀ T)
          (hom_isSaturated_mono (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)
def MaximalThetaPlaceStatement : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → LambdaSystemBound g r M R₀ → ∃ c : ℕ, c ≤ E 70 R₀ ∧
  ∀ A : ℝ, 2 ≤ A → ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y,
  specializationData4 M T k y → LaurentPoly k (fun O => ¬ maximalThetaAtPlace M T O) (ht y / A + A ^ c) ∨ isSpecialUpTo (A ^ c) T
def ConjugatePlaceStatement : Prop := ∀ g M, Lw g M → ∀ r, ∀ R₀ : ℕ, ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → LambdaSystemBound g r M R₀ →
  PlaceBoundOrSmallSpecial 27 (E 70 R₀) g r M fun _ T' O => maximalThetaAtPlace M T' O ∧ ¬ DiagonalTorsion M ⊥ T' O
end MixedShimura2.Special2
