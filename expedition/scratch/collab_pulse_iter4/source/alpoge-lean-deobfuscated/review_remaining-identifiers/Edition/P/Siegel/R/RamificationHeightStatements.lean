/- Reading edition
States propositions about inertia-compatible relations at algebraic points and digit
relations under ramification. It also covers transfer to function fields, prime-sum height
bounds and discriminant-conductor estimates, then chains them into final reductions.
-/

import P.Siegel.G.GaloisTorsionFieldStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def thetaRigidity : Prop := ∀ g (l : ℕ), l.Prime → Odd l → ∀ τ ∈ siegelProof g, ∀ (s κ : ℂ) (O : ValuationSubring ℂ) (a b : MatrixFamily g ℤ),
  O.valuation (2 * l : ℂ) = 1 → O.valuation κ = 1 → Good O.valuation l (fun x => s * hShiftIndep2 (2 * l) τ x) →
  BoundedEntries 32 a → BoundedEntries 32 b → CongruentMod (32 * l ^ 2) (aᵀ * J (Fin g) ℤ * a) (J (Fin g) ℤ) →
  CongruentMod (32 * l ^ 2) (bᵀ * J (Fin g) ℤ * b) (J (Fin g) ℤ) →
  (∀ x, O.valuation (s * hShiftIndep2 (2 * l) τ (a *ᵥ x) - κ * (s * hShiftIndep2 (2 * l) τ (b *ᵥ x))) < 1) →
  CongruentMod (32 * l) a b ∨ CongruentMod (32 * l) a (-b)
def orbitTransitivityUpToScale : Prop := ∀ g σ (τ : CoordinateFamily g) u (𝔥 : Lie g) N₀ v, GaloisCompatibleData σ τ τ u → BoundedEntries 4 (u 4) → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N₀ v →
  ∀ N : ℕ, 0 < N → ∀ A B : MatrixFamily g ℤ, CongruentMod N (u N * A) (B * u N) → CongruentMod N (u N * map_mem2 v A) (map_mem2 v B * u N)
def InertiaRelationAtAlgebraicPoint : Prop := ∀ g M m, logT g M → ∀ (I : BoundedIndexData g M m) c₀ a τ τ' (S : Fin m → ℂ) X (𝔥 : Lie g) N₀ v (l : ℕ),
  FieldInequalityAt I c₀ τ τ' S → Is I X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N₀ v → l.Prime → Odd l →
  ∃ v', ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → IsInertiaOnAlgebraic O σ →
    (∀ c, σ (S (I.u c)) = S (I.u' c)) → relMatrix l v v' (S I.ζ) (S I.z) (modular_uniform_below_budget l c₀ τ) (modular_uniform_below_budget l c₀ τ') O (.inl a : IsPrimrecBoundedIndex g M)
def RamifiedDigitRelation : Prop := ∀ g M, logT g M → ∀ (c₀ : LayeredIndex g M) (τ : CoordinateFamily g) (k : ComplexSubfield) (𝔥 : Lie g) N₀ v (l a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N₀ v → l.Prime → M + 2 * g < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N s, ¬ (l : ℤ) ∣ s ∧ eventuallyDivisible l v N ∧ ∀ a η D j, BoxRow l z (modular_uniform_below_budget l c₀ τ) O a η D j → IsLevelCongruent l N s a D j
def RelationTransferToFunctionField : Prop := ∀ g M m n, logT g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition2 g L) v v' (w : ValuationSubring ℂ) (O : ValuationSubring L), GaussianFiltrationData I c₀ t τ τ' S X Z T ξ ev N →
  l.Prime → Odd l → G.withinBounds I c₀ l ξ → G.IsSpecialization3 c₀ l (val ev) τ τ' → S I.z ≠ 0 → w.valuation (2 * N : ℂ) = 1 → (∀ i, S i ∈ w) →
  relMatrix l v v' (S I.ζ) (S I.z) (modular_uniform_below_budget l c₀ τ) (modular_uniform_below_budget l c₀ τ') w t → FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O →
  O.valuation (ξ I.z) < 1 → IsValuationCompatible T (G.K T ξ) ev w O → (t.isLeft → liftExists4 (ξ I.ζ) G.U G.U' O) →
  SubmoduleModel l v v' (ξ I.ζ) (ξ I.z) G.U G.U' O t
def valuationTransfer : Prop := ∀ m n (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : Fin (n + 1) → L) ξ ev N (i₀ : Fin m) (Q : MvPolynomial (Fin m) ℤ)
  (E : IntermediateField (baseKernel T) L) [FiniteDimensional (baseKernel T) E] (O : ValuationSubring L) (w : ValuationSubring ℂ)
  (ψ : L) (M₀ : ℕ), ImportedModel S X Z T ξ ev N → T 0 = ξ i₀ * MvPolynomial.aeval ξ Q → ξ i₀ ∈ E → ψ ∈ E → ψ ∈ integralHull T →
  FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O → w.valuation (N : ℂ) = 1 → (∀ i, S i ∈ w) →
  (∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ (ξ i₀)) < 1 → IsValuationCompatible T E ev w (bracket2 O σ) →
    O.valuation (σ ψ) ≤ O.valuation (T 0) ^ M₀) → w.valuation (val ev ψ) ≤ w.valuation (S i₀) ^ M₀
def PrimeSumHeightBound : Prop := ∀ (k : ComplexSubfield) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ)
  (𝒬 : Finset ℕ), x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ w.valuation z < 1 ∧
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → O.valuation x ≤ O.valuation (z : ℂ) ^ M₀) →
  M₀ * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight fun o : Option κ => o.elim 1 y
def DiscreteValueAndLogHeightBounds : Prop := ∀ m (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : σ → L) ξ ev N (ψ : L) (D : ℕ) (B : ℝ),
  ImportedModel S X Z T ξ ev N → 1 ≤ B → diagonalEqualizer T ψ D B → ((∀ i, IsAlgebraic ℚ (S i)) → IsAlgebraic ℚ (val ev ψ)) ∧
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (S i) ≤ γ) →
    O.valuation (val ev ψ) ≤ γ ^ (X * D)) ∧
  ∀ (s : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖s (S i)‖ ≤ ρ) → ‖s (val ev ψ)‖ ≤ B * 2 ^ (X * D) * ρ ^ (X * D)
def BoundedExistenceStatement : Prop := ∃ c : ℕ, ∀ Y levelPowerOperator : ℕ, 2 ≤ Y → 0 < levelPowerOperator → levelPowerOperator ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ levelPowerOperator
def FieldEnlargementBound : Prop := ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p
def EffectiveConductorInertiaBound : Prop := ∀ (k : ComplexSubfield) [NumberField k] (p : ℕ), p.Prime → (p : ℤ) ∣ NumberField.discr k →
  ∃ O σ, O.valuation (p : ℂ) < 1 ∧ IsInertiaOnAlgebraic O σ ∧ ∃ a ∈ k, σ a ≠ a
def CartanConjugacy : Prop := ∀ (k : ComplexSubfield) [NumberField k] (O O' : ValuationSubring ℂ) σ,
  O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ) → IsInertiaOnAlgebraic O σ →
  ∃ σ', IsInertiaOnAlgebraic O' σ' ∧ ∀ a ∈ k, σ a ∈ k → σ' a = σ a
def boundedCommonFieldExtension : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : k) (A : ℕ) (𝒬 : Finset ℕ), x ≠ 0 →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧
    w.valuation x ≤ w.valuation π ^ A) → A * ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight₁ x
def boundedFieldExtensionStatement : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (κ : Type) [Fintype κ]
  (y : κ → k), (∀ φ : k →+* k', Height.logHeight (φ ∘ y) ≤ Module.finrank ℚ k' * Height.logHeight y) ∧
  (∀ i j, Height.logHeight₁ (y i / y j) ≤ Height.logHeight y) ∧
  (Height.logHeight fun o : Option κ => o.elim 1 y) ≤ ∑ i, Height.logHeight₁ (y i)

def MainReduction10 : Prop := FinitenessStatement2 → PeriodRepresentationOfChartBounds → sourceThreeBounds → BoundedGeneratorsOfTorsionField → HomogeneousHeightComparison → BoundedProjectorRealization → EmbeddingValuationEquidistribution → AlgebraicFunctionHasExpOrder → GenericPointWithCuspValuation → BoundedDegreeAlgebraicRelations → AuxiliaryVanishing → ModularDerivationStatement → TaggedLimitProperty → QuotientDensityBound → UnionDensityBound →
  BoundedThetaActionMatrices → CoordinateDenominatorBound → LocalStructure3 → AnalyticUniformization.hLambdaBounds → AnalyticUniformization.ActionCocycleIdentities → AnalyticUniformization.recursive_bound_spec → CanonicalHeights2
def AuxReduction : Prop := FrobeniusProjectiveFiltration.ModelWithNormalizedGenerator → FrobeniusProjectiveFiltration.AuxiliaryElementExists → FrobeniusProjectiveFiltration.vanishingCriterion → TypePreservedUnderSpecialization → CanonicalHeights2 → BoundedGeneratorsOfTorsionField → BoundedDegreeAlgebraicRelations → RelationTransferToFunctionField → valuationTransfer → DiscreteValueAndLogHeightBounds → PrimeSumHeightBound → BoundedExistenceStatement → SchemeClassFromZeroBound
def MainStepReduction2 : Prop := SchemeClassFromZeroBound → InertiaRelationAtAlgebraicPoint → RamifiedDigitRelation → CartanConjugacy → boundedCommonFieldExtension → boundedFieldExtensionStatement → ThetaGaloisTransportAndAlgebraicity → SpecialLieStructure → AdaptedProfileScheme → PrimeSumHeightBound2
def FinalTheoremReduction : Prop := FrobeniusCharacterization → NormalizedThetaGaloisExistence → ThetaAndLieBounds.uniformKernelLevelBound → ThetaRatioHeightBound → FieldEnlargementBound → EffectiveConductorInertiaBound → PrimeSumHeightBound2 → ThetaMatrixArithmetic.IntegralScalingHeightBound → MinimalLieDomainProperties → ThetaAndLieBounds.uniformHeightOrSubspace
end Siegel2.uniformHeightOrSubspace
