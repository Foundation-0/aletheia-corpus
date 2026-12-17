/- Reading edition
States the implications linking consecutive reduction steps, including existence of a
generic algebraic parameter that preserves bounded relations between related systems, and
the final assembly yielding the lifted finiteness count.
-/

import P.SpecialSubvarieties.P.ProductEmbeddingsAndPeriodMaps
import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open PureShimura2 MixedShimura3 MvPolynomial
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound StrongGrowth hxPolar integerLogHeight flagWeightsSatisfy)
open ZilberPink3 (RelationInput)
open Siegel2 (NonzeroScalarProportional)

def pairConsistencyIndicator {S S' : SpecialPointSystem} (R : S.IsTranslationBound S') (ρ : ℂ) (b : ℕ) : Prop := ∀ p p' u u' x x', R.R p p' → NonzeroScalarProportional (S.θ p) u → NonzeroScalarProportional (S'.θ p') u' →
  (∀ f : MvPolynomial (Unit ⊕ S.κ ⊕ S'.κ) ℤ, Siegel2.FrobeniusProjectiveFiltration.HasPermutationExpansion f b (2 ^ b) → aeval (Sum.elim (fun _ => ρ) (Sum.elim u u')) f = 0 →
    aeval (Sum.elim (fun _ => ρ) (Sum.elim x x')) f = 0) → (∀ i, u i ≠ 0 → x i ≠ 0) → (∀ i, u' i ≠ 0 → x' i ≠ 0) →
    ∃ T T', R.R T T' ∧ NonzeroScalarProportional (S.θ T) x ∧ NonzeroScalarProportional (S'.θ T') x'
def GenericParameterExists : Prop := ∀ b, ScaleAtLeast65536 b → ∃ ρ : ℂ, RelationInput (fun _ : Unit => ρ) (A 20 b) (A 20 b) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ x, flagWeightsSatisfy b x → σ x = x) ∧
  ∀ (S S' : SpecialPointSystem) (R : S.IsTranslationBound S'), Fintype.card S.κ ≤ b → Fintype.card S'.κ ≤ b → polyMap R b → pairConsistencyIndicator R ρ (A 20 b)
def GenericParameterFromLattice : Prop := PureShimuraBounds2.K.LatticeIndexBound → PureShimuraBounds2.K.boundedPrimitiveElementStatement → GenericParameterExists
structure TenVarPoly (F : ℕ → ℕ) (S : Scheme2) : Prop where
  inducedMap : StrongGrowth F
  hNormHeight2 : ∀ D, PureShimuraBounds2.SourceSlot (S.C D)
  nm : PureShimuraBounds2.ExplicitInequalities2 F S
  red : PureShimuraBounds2.AdaptedPolynomialBasis F
  hcLe2 : PureShimuraBounds2.sourceTorsionLevel F
  exists_scheme_bound_of_orthogonality : PureShimura2.uniformKernelLevelBound S
  main_reduction : ExpansionContextExists2 F
def ZilberPinkAssembly (X Y : (ℕ → ℕ) → Scheme2 → Prop) : Prop := ∀ F S, TenVarPoly F S → X F S → Y (hxPolar F) S
def CountingAndFamilyBoundReduction : Prop := ZilberPinkAssembly AnalyticCurveCounting LiftedCountingEstimates
def CountingToRelationsStep : Prop := ZilberPinkAssembly AnalyticCurveCounting LiftedRelationBounds
def WeaklySpecialComplexityStep : Prop := ZilberPinkAssembly (fun F S => AnalyticCurveCounting F S ∧ LiftedRelationBounds F S) WeaklySpecialComplexity
def BranchAssembly : Prop := ZilberPinkAssembly WeaklySpecialComplexity fun F S => BoundedLocalDataPrimes F S ∧ embeddingFactorizationBound F S
def FieldExtensionHeightStep : Prop := ∀ F S, TenVarPoly F S → HeightGapAlternative F S → uniformIntegralSizeFromHeight F S → FieldExtensionHeightGap (integerLogHeight (hxPolar F)) S
def SourceBoundsStep : Prop := ZilberPinkAssembly (fun F S => BoundedLocalDataPrimes F S ∧ LiftedCountingEstimates F S ∧ HeightGapAlternative F S ∧ uniformIntegralSizeFromHeight F S ∧ FieldExtensionHeightGap F S) fun F S => LiftedSourceBounds F S ∧ torsionLevelFromDescentBounds F S
def DescentTreeStep : Prop := ZilberPinkAssembly (fun F S => WeaklySpecialComplexity F S ∧ BoundedLocalDataPrimes F S ∧ embeddingFactorizationBound F S ∧ LiftedSourceBounds F S) LiftedDescentTree
def FinitenessAssemblyStep : Prop := MixedArithmeticStatement → FinitenessFromHeightBounds → ZilberPink3.BoundedFormProperty → ∀ F S, TenVarPoly F S → embeddingFactorizationBound F S → LiftedCountingEstimates F S → LiftedRelationBounds F S → torsionLevelFromDescentBounds F S → LiftedDescentTree F S → LiftedFinitenessCount (integerLogHeight (integerLogHeight (hxPolar F))) S
end ShimuraComponentBounds
