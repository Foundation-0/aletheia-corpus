/- Reading edition
Defines propositions packaging Pfaffian parametrizations, record counting bounds, level
bounds and admissible vector bounds, together with implications showing how these
hypotheses combine into the next stage.
-/

import P.SpecialSubvarieties.D.DiagonalProductsAndPairedCounting
import P.Shimura.A.AdmissibleVectorChartConditions
import P.SpecialPoints.E.ExponentialCoordinateExtension
import P.SpecialPoints.T.ThetaChartSetupCriteria
import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs
import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.C
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial
open PureShimuraBounds2 (A ScaleAtLeast65536 isBoundedDatum ReducedFourVertexData LevelFunction MonotoneWithAckermannLowerBound StrongGrowth hxPolar)
open PureShimuraBounds2.HeightSizeComparisons (V BoundedWittIndex)
open Siegel2 (CoordinateFamily)
open GrowthBounds (ComplexDegreeBound TowerZeroBound ComplexFunction)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def PfaffianTupleParametrization : Prop := ∀ g r a M b R, GrowthBounds.Good (g + 1) M b → b ≤ R → g + r + a ≤ R → ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
  (L : List (PfaffianCounting.hasGraphSizeBound I)) (Y : (I → ℝ) → CoordinateFamily (g + r)) (z : (I → ℝ) → V a) (s : ComplexFunction I), Fintype.card I ≤ A 9 R ∧ TowerZeroBound L 20 (A 9 R) ∧
  PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates.ExpansionTermIndex L z (A 9 R) ∧ (Function.Injective fun t => (Y t, z t)) ∧ (∀ t, Y t ∈ MixedShimura2.siegelBlockMatrices g r ∧ s t ≠ 0) ∧
  (∀ p, ZilberPink3.JordanSl2Decomposition p → ∀ w ∈ BoundedWittIndex a, ∃ t, Y t = p ∧ z t = w) ∧ (∀ i j, ComplexDegreeBound L (A 9 R) fun t => Y t i j) ∧
  ∀ k, ComplexDegreeBound L (A 9 R) fun t => s t * MixedShimura2.co M (Y t) k
def ZeroSetCurveProperty {g : ℕ} (r M : ℕ) (B : MixedDatum g) {κ : Type} (θ : Vec2 B.D.n ℝ → κ → ℂ) (𝔉 : Vec2 B.D.n ℝ → Prop) (n c : ℕ) : Prop :=
  ∀ (e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ) (T : Finset (B.P r)) (v : B.P r → ι → ℤ) (f : β → MvPolynomial (MixedShimura2.PreservesUpper g r M × κ) ℂ)
    (Q : L → MvPolynomial (ι ⊕ MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n) ℂ), 0 < e → e ≤ n → Fintype.card ι ≤ n → 1 ≤ Y →
    (∀ k, GrowthBounds.CoordDual Set.univ n (f k)) → (∀ l, (Q l).totalDegree ≤ n) →
    (∀ p ∈ T, ZilberPink3.JordanSl2Decomposition p.1 ∧ 𝔉 p.2 ∧ (∀ k, eval (stateAt (MixedShimura2.co M) θ p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (lexKey p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    c * Y ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ (x : ℂ → B.P r) (d : ℂ → ι → ℂ), LocalModelGrowth x ∧ Siegel2.IsHolomorphicAtIdentity d ∧ x 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ Siegel2.HasTranscendenceDegreeAtMost 1 d ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1,
        (∀ k, eval (stateAt (MixedShimura2.co M) θ (x t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (lexKey (x t))) (Q l) = 0
def BoundedSeminormKernelGenerators : Prop := ∀ g r (B : MixedDatum g) (μ : ℕ × ℕ), ∃ (L : Type) (Q : L → MvPolynomial (MixedShimura3.N.LayeredIndex B r ⊕ MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n) ℂ),
  (∀ l, (Q l).totalDegree ≤ (μ.1 + μ.2 + 2) * 3) ∧ ∀ d, ∀ x ∈ B.X r, (∀ l, eval (Sum.elim d (lexKey x)) (Q l) = 0) ↔ MixedShimura3.N.UniformPowerComparison μ d x
variable (F : ℕ → ℕ) (S : Scheme2)
def RecordCountingBound : Prop := ∀ g M, ZilberPink3.logT 6 g M → ∀ r (B : MixedDatum g) R, ZilberPink3.layeredSizeAtMost g r M R → isBoundedDatum B.D R → ZeroSetCurveProperty r M B ((S.C B.D).θ M) (LevelFunction B.D R) R (F R)
def firstBlockLevelBound : Prop := (∀ (D D' E : Datum2) e R y y', LinearGroup.IsProductDatum (E := E) e → isBoundedDatum D R → isBoundedDatum D' R → LevelFunction D R y → LevelFunction D' R y' → LevelFunction E (F R) (LinearGroup.prob e y y')) ∧
  ∀ g (D : Datum2) ρ π R (τ : CoordinateFamily g), LinearGroup.IsSiegelModel D ρ π → g ≤ R → isBoundedDatum D R → (∀ i, ReducedFourVertexData R (ρ (Pi.single i 1))) → Siegel2.IsReduced3 (1 / R) τ →
    LevelFunction D (F R) (π τ)
def AdmissibleVectorBound : Prop := ∀ g r (B : MixedDatum g) R, g + r ≤ R → IsBoundedContext B R → ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N → MixedShimura2.IsReducedMixedPoint (1 / R) p.1 → LevelFunction B.D R p.2 →
  IsAdmissibleExtension l p → SizeAtMost2 l N → ∃ v, MixedShimura3.N.GaussianFiltrationData l (F R * N ^ F R) v
def VectorBoundImplication : Prop := MixedShimura2.BoundedLieEquationsStatement → PureShimura2.F.SpecialLieStructure → MonotoneWithAckermannLowerBound F → PureShimuraBounds2.AdaptedPolynomialBasis F → firstBlockLevelBound F → AdmissibleVectorBound (hxPolar F)
def RecordBoundImplication : Prop := PfaffianTupleParametrization → StrongGrowth F → PureShimuraBounds2.HeightSizeComparisons.EffectiveDomainAndChartBounds F → PureShimuraBounds2.ThetaChartSetup.BoundedThetaSetupExists F S → RecordCountingBound (hxPolar F) S
def pointCountingAssembly : Prop := BoundedSeminormKernelGenerators → MonotoneWithAckermannLowerBound F → RecordCountingBound F S → firstBlockLevelBound F → AdmissibleVectorBound F → AnalyticCurveCounting (hxPolar F) S ∧ PairedCurveCounting (hxPolar F) S
end ShimuraComponentBounds.C
