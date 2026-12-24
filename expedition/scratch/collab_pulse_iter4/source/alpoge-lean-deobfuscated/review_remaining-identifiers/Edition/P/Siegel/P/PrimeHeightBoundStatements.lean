/- Reading edition
States that either a small flat Lie subalgebra exists or the logarithms of primes with
suitable valuation conditions are bounded by a height term plus a polynomial error.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.G.GaloisReductionDefinitions
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def BoundedPointsAndRepresentations : Prop := ∀ g M m n, logT g M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → GrowthBounds.HeightAlternativeHypotheses g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 20 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : BoundedIndexData g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  GaussianFiltrationData I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  Small2 τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (levelPowerOperator : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < levelPowerOperator ∧ levelPowerOperator ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → X ^ c < l →
    ∃ (G : GeneralPosition2 g L) (altEval : integralClosureSubring T →+* ℂ) (O : ValuationSubring L), GaussianFiltrationData I c₀ t τ τ' S X Z T ξ altEval N ∧
      G.withinBounds I c₀ l ξ ∧ G.IsSpecialization3 c₀ l (val altEval) τ τ' ∧ SeparatedByPoints T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ (ξ I.z)) < 1 → liftExists4 (ξ I.ζ) G.U G.U' (bracket2 O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[baseKernel T] L), B.card * K ≤ c * Module.finrank (baseKernel T) (G.K T ξ) ∧ IsSaturated2 O B ∧
        ∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ (ξ I.z)) < 1 →
          SubmoduleModel l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (bracket2 O σ) t → upper_companion (G.K T ξ) σ ∈ B
def BoundedTorsionLevels : Prop := ∀ g M m, logT g M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → GrowthBounds.HeightAlternativeHypotheses g M R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 30 R₀ ∧
  ∀ (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (t : IsPrimrecBoundedIndex g M) (τ τ' : CoordinateFamily g)
  (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : TensorMatrix g ℤ) (v' : ℕ → TensorMatrix g ℤ) (𝒬 : Finset ℕ),
  FieldInequalityAt I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → relMatrix l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (modular_uniform_below_budget l c₀ τ) (modular_uniform_below_budget l c₀ τ') O t) →
  Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def HeightGapAlternative : Prop := ∀ g M, logT g M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → GrowthBounds.HeightAlternativeHypotheses g M R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 34 R₀ ∧
  ∀ (τ : CoordinateFamily g) (k : ComplexSubfield) [NumberField k] (c₀ : LayeredIndex g M) (y : LayeredIndex g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = valueRatio M c₀ τ c) →
  IsSubalgebraAdmissible 𝔥 τ → PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ IsInertiaOnAlgebraic O σ ∧ ∃ c, σ (y c) ≠ y c) →
  Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c

end Siegel2.uniformHeightOrSubspace
