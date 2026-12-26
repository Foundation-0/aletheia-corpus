/- Reading edition
Defines the counting framework for optimal subvarieties, including product defect
additivity, transcendence compatibility, bounded relation loci, elimination systems and
the reduction yielding Ackermann-type optimal count bounds.
-/

import P.SpecialSubvarieties.C.ComplexEquationOptimalBounds
import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework
import P.MixedShimura.H.HypothesisBundlesAndAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 Matrix MvPolynomial ZilberPink3
open GrowthBounds (ScaleAtLeast65536 E IsCutOutByHomogeneousEquations CoordDual)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def shiftedVertexProduct : (j : ℕ) → (Fin j → CoordinateFamily (g + r)) → CoordinateFamily (g * j + r * j)
  | 0, _ => 0
  | j + 1, p => reindexedBlockDiagonal (shiftedVertexProduct j (Fin.init p)) (p (Fin.last j))
def sd (T : CoordinateFamily (g + r)) : ℕ := hFinMod (partner T) T
def SpecialPointSystem (M : ℕ) (S : Set (CoordinateFamily (g + r))) : Prop := ∃ 𝔥 T, IsAdmissibleExtension 𝔥 T ∧ modular_uniform_below_budget g ⊥ ≤ 𝔥 ∧ S = orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)
abbrev IsIrreducibleClosed (M : ℕ) (W : Set (CoordinateFamily (g + r))) : Prop := F.Subvariety2 (siegelBlockMatrices g r) (F.coordForm (co M)) W
abbrev complexDimension2 (M : ℕ) (W : Set (CoordinateFamily (g + r))) : ℕ := F.dim (siegelBlockMatrices g r) (F.coordForm (co M)) W
abbrev logDetDefect (M : ℕ) (W : Set (CoordinateFamily (g + r))) : ℤ := F.sectionMassDefect (siegelBlockMatrices g r) (F.coordForm (co M)) (SpecialPointSystem M) W
abbrev OptimalWithin2 (M : ℕ) (V W : Set (CoordinateFamily (g + r))) : Prop := F.Optimal2 (siegelBlockMatrices g r) (F.coordForm (co M)) (SpecialPointSystem M) V W
abbrev projectiveLocus (M : ℕ) (K : Subfield ℂ) (p : CoordinateFamily (g + r)) : Set (CoordinateFamily (g + r)) := F.pointClosureOver (siegelBlockMatrices g r) (co M) K p
structure RationalPeriodMap (g M : ℕ) : Prop where
  good : Good g M (1 / N.reduce2 g) (admissibleFamilies g M)
  auxInput4 : ∀ r (𝔥 : Lie (g + r)) T, IsAdmissibleExtension 𝔥 T → IsIrreducibleClosed M (orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) ∧ complexDimension2 M (orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) = hFinMod 𝔥 T ∧
    F.Closed2 (siegelBlockMatrices g r) (F.formsOver (co M) F.AlgNumbers) (orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T))
  gen : ∀ r (K : Subfield ℂ), IsAlgClosed K → ∀ p ∈ siegelBlockMatrices g r, IsIrreducibleClosed M (projectiveLocus M K p) ∧ complexDimension2 M (projectiveLocus M K p) = growthRate K (co M p) ∧
    ∀ W, p ∈ W → W ⊆ projectiveLocus M K p → logDetDefect M W = sd p - complexDimension2 M W
def wronskianDet2 (g M : ℕ) : Prop := ∀ r (𝔨 : Lie (g + r)) T, TorsionMatrixCompatibility 𝔨 T → F.Closed2 (siegelBlockMatrices g r) (F.coordForm (co M)) (orbitSet (degree_closure_realization g r M) (lieLocus 𝔨 T))
def PeriodMapAndIndexCriterion : Prop := UniformThetaBoundsAndRelations → dimensionFormula 6 → pairRelationEquations 7 → ∀ g M, logT 7 g M → RationalPeriodMap g M ∧ wronskianDet2 g M
def CoordinateProductAndLevelCompatibility : Prop := ∀ g r j M, (∃ π : Fin j → PreservesUpper (g * j) (r * j) M → PreservesUpper g r M, ∀ p : Fin j → CoordinateFamily (g + r), (∀ i, p i ∈ siegelBlockMatrices g r) →
    shiftedVertexProduct j p ∈ siegelBlockMatrices (g * j) (r * j) ∧ ∀ k, co M (shiftedVertexProduct j p) k = ∏ i, co M (p i) (π i k)) ∧
  ∀ M', 0 < M' → M ∣ M' → ∃ ι : PreservesUpper g r M → PreservesUpper g r M', ∀ T k, co M T k = co M' T (ι k)
def ProductDefectAdditivity : Prop := ∀ g₁ r₁ g r, ∀ s ∈ siegelBlockMatrices g₁ r₁, ∀ T ∈ siegelBlockMatrices g r, ∃ 𝔨, TorsionMatrixCompatibility 𝔨 T ∧
  lieLocus 𝔨 T = {T' | IsAdmissibleExtension (partner (reindexedBlockDiagonal s T)) (reindexedBlockDiagonal s T')} ∧ sd (reindexedBlockDiagonal s T) = sd s + hFinMod 𝔨 T
def DimensionUltraproduct : Prop := ∀ g r j (𝔩 : Lie (g + r)) τ₀ (p : Fin j → CoordinateFamily (g + r)), TorsionMatrixCompatibility 𝔩 τ₀ → (∀ i, p i ∈ lieLocus 𝔩 τ₀) →
  sd (shiftedVertexProduct j p) ≤ (g + r) ^ 2 + ∑ i, hFinMod (𝔩 ⊓ partner (p i)) (p i)
def TranscendenceDegreeCompatibility : Prop := (∀ g r M M', RationalPeriodMap g M → RationalPeriodMap g M' → M ∣ M' → ∀ T ∈ siegelBlockMatrices g r, IsRatioAlgebraic F.AlgNumbers (co M T) (co M' T)) ∧
  ∀ g₁ r₁ g r M (K : Subfield ℂ), RationalPeriodMap g₁ M → RationalPeriodMap g M → ∀ s ∈ siegelBlockMatrices g₁ r₁, ∀ T ∈ siegelBlockMatrices g r,
    growthRate K (co M s) + growthRate (kerFixedField K (co M s)) (co M T) ≤ growthRate K (co M (reindexedBlockDiagonal s T))
def DuplicationModelHeightLowerBound : Prop := ∀ g r j M M' (V : Set (CoordinateFamily (g + r))) (K : Subfield ℂ) (c₀ : PreservesUpper g r M) (I : Fin (complexDimension2 M V) → PreservesUpper g r M) k
  (p : Fin j → CoordinateFamily (g + r)), RationalPeriodMap g M → wronskianDet2 g M → RationalPeriodMap g M' → (∀ i ≤ j, RationalPeriodMap (g * i) M') → M ∣ M' → IsIrreducibleClosed M V → Countable K →
  IsAlgClosed K → F.Closed2 (siegelBlockMatrices g r) (F.formsOver (co M) K) V →
  (∀ 𝔩 τ, TorsionMatrixCompatibility 𝔩 τ → V ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔩 τ) → k ≤ hFinMod 𝔩 τ) → (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) →
  AlgebraicIndependent K (fun x : Fin j × Fin (complexDimension2 M V) => F.embed2 (co M) c₀ (p x.1) (I x.2)) → j * k ≤ sd (shiftedVertexProduct j p)

def BoundedWittIndex {σ : Type} (Z : ℕ) (f : MvPolynomial σ ℤ) : Prop := f.totalDegree ≤ Z ∧ ∀ m, |f.coeff m| ≤ 2 ^ Z
def blockTest (g r M w Z : ℕ) : Set (CoordinateFamily (g + r)) := {T ∈ siegelBlockMatrices g r | ∀ c : Fin (w + 2) → PreservesUpper g r M,
  ∃ f : MvPolynomial (Fin (w + 2)) ℤ, f ≠ 0 ∧ BoundedWittIndex Z f ∧ (∃ k, f.IsHomogeneous k) ∧ aeval (co M T ∘ c) f = 0}
def OptimalCountBound2 (M ω : ℕ) (V : Set (CoordinateFamily (g + r))) : Prop :=
  {W | OptimalWithin2 M V W}.Finite ∧ {W | OptimalWithin2 M V W}.ncard ≤ ω ∧ ∀ W, OptimalWithin2 M V W → CoordinateRelationDegreeBound (co M) (complexDimension2 M W) ω W
def partitionValue : Prop := LiftedFinitenessCount → ∀ g M, logT 9 g M → RationalPeriodMap g M → ∀ r w R, layeredSizeAtMost g r M R → w ≤ R →
  F.Closed2 (siegelBlockMatrices g r) (F.formsOver (co M) F.AlgNumbers) (blockTest g r M w R) ∧ OptimalCountBound2 M (E (700 * ((g + r) ^ 2 + 3)) R) (blockTest g r M w R)
def hasEliminationPolynomials (g r M R : ℕ) : Prop := ∀ c₀ : PreservesUpper g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (PreservesUpper g r M)) ℤ),
  (∀ f ∈ 𝓔, FrobeniusProjectiveFiltration.HasPermutationExpansion f R (2 ^ R) ∧ ∀ T ∈ siegelBlockMatrices g r, co M T c₀ ≠ 0 →
    aeval (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) (F.embed2 (co M) c₀ T)) f = 0) ∧
  ∀ x : PreservesUpper g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) x) f = 0) → IsAdapted (admissibleFamilies g M) x →
    ∃ T ∈ siegelBlockMatrices g r, co M T c₀ ≠ 0 ∧ F.embed2 (co M) c₀ T = x
def VanishingWitness (M D : ℕ) (V : Set (CoordinateFamily (g + r))) : Prop := ∃ Θ : MvPolynomial (PreservesUpper g r M) ℂ, CoordDual Set.univ D Θ ∧
  (∃ T ∈ V, eval (co M T) Θ ≠ 0) ∧ ∀ W, IsIrreducibleClosed M W → W ⊆ V → logDetDefect M W < logDetDefect M V → ∀ T ∈ W, eval (co M T) Θ = 0
def segmentProfile (n e : ℕ) : ℕ := n * (e + 1) ^ (n + 1)
def KeyVanishingStatement : Prop := ∀ g r j M M' e R ω (V : Set (CoordinateFamily (g + r))), RationalPeriodMap g M → wronskianDet2 g M → RationalPeriodMap g M' → (∀ i ≤ j, RationalPeriodMap (g * i) M') → M ∣ M' →
  ScaleAtLeast65536 R → segmentProfile (Fintype.card (PreservesUpper g r M)) e + (g + r) ^ 2 < j → j ≤ R → e ≤ R → M' ≤ R → Fintype.card (PreservesUpper g r M) ≤ R →
  Fintype.card (PreservesUpper g r M') ≤ R → Fintype.card (PreservesUpper (g * j) (r * j) M') ≤ R → hasEliminationPolynomials g r M' R → R ≤ ω → IsIrreducibleClosed M V →
  CoordinateRelationDegreeBound (co M) (complexDimension2 M V) e V → (∀ w ≤ E 1 R, F.Closed2 (siegelBlockMatrices (g * j) (r * j)) (F.formsOver (co M') F.AlgNumbers)
    (blockTest (g * j) (r * j) M' w (E 3 R)) ∧ OptimalCountBound2 M' ω (blockTest (g * j) (r * j) M' w (E 3 R))) → VanishingWitness M (E 6 ω) V
def IterationCountBound : Prop := ∀ g r M b (f : ℕ → ℕ), RationalPeriodMap g M → ScaleAtLeast65536 b → Fintype.card (PreservesUpper g r M) ≤ b →
  CoordinateRelationDegreeBound (co M) (complexDimension2 M (siegelBlockMatrices g r)) b (siegelBlockMatrices g r) → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (CoordinateFamily (g + r))), IsIrreducibleClosed M V → CoordinateRelationDegreeBound (co M) (complexDimension2 M V) e V → VanishingWitness M (f e) V) →
  ∀ δ V, IsCutOutByHomogeneousEquations (siegelBlockMatrices g r) (co M) Set.univ δ V → OptimalCountBound2 M ((fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b)) V
def TrivialUnipotentOptimal : Prop := ∀ g M, logT 9 g M → ∀ r δ V, IsCutOutByHomogeneousEquations (siegelBlockMatrices g r) (co M) Set.univ δ V →
  ∃ ω, ω * ω ≤ ack 8 (δ + M + r) ∧ OptimalCountBound2 M ω V
def OptimalCountReduction2 : Prop := (∀ g M, logT 7 g M → RationalPeriodMap g M ∧ wronskianDet2 g M) → BoundedThetaChartEquations → SpecialCountAndDegreeBounds → LiftedFinitenessCount → partitionValue → KeyVanishingStatement → IterationCountBound → TrivialUnipotentOptimal
def JointTransferCriterion : Prop := ClosedZeroLocusOfGrowthBound → UniformThetaBoundsAndRelations → dimensionFormula 6 → datumExists 6 → TrivialUnipotentOptimal → ComplexMixedOptimalBounds ∧ ComplexJacobiOptimalBounds
end MixedShimura2.periodMatrix3
