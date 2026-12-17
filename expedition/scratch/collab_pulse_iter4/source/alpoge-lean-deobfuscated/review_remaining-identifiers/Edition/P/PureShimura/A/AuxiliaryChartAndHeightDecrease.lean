/- Reading edition
Packages auxiliary chart data, algebraic linear combinations, triangular polynomials and
size bounds, along with a covering compatibility between two domains. It states height
decrease along such maps and notes its derivation from ingredient hypotheses.
-/

import P.PureShimura.P.PolynomialSizeAndChartStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H
open MvPolynomial W V K
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)

structure AuxiliaryChartPackage (D : Datum2) {r : ℕ} (w : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ) (G : Vec2 D.n ℝ → ℂ) (Q : ℕ) (B : ℝ) (A : Fin (domainComplexDimension D + 1) → Fin r → ℂ)
    (q : Fin (domainComplexDimension D) → MvPolynomial (Fin (domainComplexDimension D)) AlgebraicIntegers) (d : ℂ) : Prop where
  d0 : d ≠ 0 ∧ IsBoundedAlgebraic B d ∧ (Q : ℝ) ≤ B
  lin : IntegralOverCoordinates z A ∧ (∀ j i, A j i ∈ AlgNumbers) ∧ ∀ j, IntegralBoundedRelation D.X B 1 (linearCoordinates z A · j) z
  saturation5 : IntegralBoundedRelation D.X B (w * (domainComplexDimension D + 1) + 1) (fun y => d * G y) (linearCoordinates z A)
  degree_blockSum_ge : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0
  size2 : ∀ y, zeroLocus4 D.X (fun x (o : Option _) => o.elim (G x) (z x)) y → G y ≠ 0 ∧ linearCoordinates z A y 0 ≠ 0 ∧ (∀ j, evalAlgebraic (extendProfiles (linearCoordinates z A y)) (q j) ≠ 0) ∧
    ∀ i, firstRadius Q (extendProfiles (linearCoordinates z A y)) (z y i / linearCoordinates z A y 0) ∧ HeightBoundedAtRoots q (extendProfiles (linearCoordinates z A y)) B w (d * (z y i * linearCoordinates z A y 0 ^ (w * (domainComplexDimension D + 1)) / G y))
def EstimateStatement : Prop := forAllCoordinateEmbeddings fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → logBalancedWordCount D M w z β lam ((Δ + 2) ^ c) B →
  ∃ Q A q d, AuxiliaryChartPackage D w z (fun y => lam * directionalJetDet D β (linearCoordinates z A) y ^ w) Q ((Δ + B + 2) ^ c) A q d
structure shift_invariant_of_le (D D' : Datum2) (β : Fin (domainComplexDimension D) → Vec2 D.n ℂ) (β' : Fin (domainComplexDimension D') → Vec2 D'.n ℂ) (π : Vec2 D'.n ℝ → Vec2 D.n ℝ) (J : Vec2 D'.n ℝ → ℂ)
    (L : ℕ) : Prop where
  on : Set.MapsTo π D'.X D.X ∧ Set.SurjOn π D'.X D.X
  holomorphic : (∀ y ∈ D'.X, J y ≠ 0) ∧ D'.IsHolomorphicAtIdentity J ∧ ∀ f, D.IsHolomorphicAtIdentity f → D'.IsHolomorphicAtIdentity fun x => f (π x)
  wr : ∃ h : domainComplexDimension D' = domainComplexDimension D, ∀ s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ, (∀ j, D.IsHolomorphicAtIdentity (s · j)) → ∀ y ∈ D'.X,
    directionalJetDet D' β' (fun x j => s (π x) (j.cast (congrArg (· + 1) h))) y = J y * directionalJetDet D β s (π y)
  coordForm : ∀ M k f, D.IsAutomorphicForm M k f → D'.IsAutomorphicForm (M * L) k fun y => J y ^ k * f (π y)
def SpanProductsTransfer : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Datum2) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam scaleFactor19
  (B : ℝ) (L ν : ℕ), D.n ≤ n → D'.n ≤ n → M ≤ Δ → M' ≤ Δ → 0 ≤ B → 0 < L → 0 < ν →
  CoordinateRankEmbedding D M w z Δ → CoordinateRankEmbedding D' M' w' z' Δ → logBalancedWordCount D M w z β lam ((Δ + 2) ^ c) B → logBalancedWordCount D' M' w' z' β' scaleFactor19 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((Δ + B + Real.log (L * ν) + 2) ^ c) d ∧ ∀ π J, shift_invariant_of_le D D' β β' π J L → LocalPowers D'.X (fun y => z (π y)) z' ν → ∀ i,
    IntegralBoundedRelation D'.X ((Δ + B + Real.log (L * ν) + 2) ^ c) w (fun y => d * (scaleFactor19 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z'
def HeightDecreaseFromInputs : Prop := ModelChartReductionBridge → existsUnitJacobianMinor → SpanProductsTransfer → crossIntegralityBound

end PureShimura2.ModelValuationsAndHeights.H
