/- Reading edition
Defines reduced matrix regions and theta function families, then formulates analytic,
differential, and parametrization hypotheses for obtaining counting bounds and analytic
curves.
-/

import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs
import P.AdditionalResults.T.ThetaSeriesFrameworkStatements

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.C
open Siegel2 Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
open GrowthBounds (E slotDegree ScaleAtLeast65536 LevelFunction Place2 TowerZeroBound ComplexDegreeBound ComplexFunction Ext IsSmoothComplexFunction coordFunction)
open GrowthBounds.P (sameValueAt HasExpGrowthOnReals scaleChain InputCodeIndex thetaChar zeroCharTheta firstMomentMatrix logHeight2 twistedBlock hPos13 expDot BoxInputIndex)
open MixedShimura2 (siegelBlockMatrices tau2 traceOrthogonalCenter PreservesUpper)
open PfaffianCounting (hasGraphSizeBound Condition HasBoundedPartials)
variable {g r : ℕ}

def IsReducedSiegelMatrix (τ : CoordinateFamily g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν
def optionalCoordinate (i : Option (Fin g)) (u : sameValueAt g) : ℂ := i.elim 1 u
abbrev ThetaMomentIndex (g M : ℕ) := LayeredIndex g M × Option (Fin g) × Option (Fin g)
def normExponent (M : ℕ) (a : ThetaMomentIndex g M) (p : Point3 g × sameValueAt g) : ℂ :=
  InputCodeIndex M a.1 (fun u => optionalCoordinate a.2.1 u * optionalCoordinate a.2.2 u * expDot p.2 u) p.1 / zeroCharTheta M p.1
def hCoeffZeroNe (M : ℕ) : hPos13 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g → Point3 g → ℂ :=
  Sum.elim (twistedBlock M) (Sum.elim (fun p v => firstMomentMatrix M v p.1 p.2) fun p v => logHeight2 M v p.1 p.2)
def thetaNonvanishingDomain (g M : ℕ) : Set (Point3 g × sameValueAt g) := {p | p.1 ∈ LevelFunction g ∧ thetaChar M 0 0 (expDot p.2) p.1 ≠ 0}
def HasPolynomialRepresentation (M : ℕ) {ν : Type} (φ : ν → Point3 g × sameValueAt g → ℂ) (b : ℕ) (f : Point3 g × sameValueAt g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ p ∈ thetaNonvanishingDomain g M, f p = MvPolynomial.eval (fun a => φ a p) P
def thetaMomentWithZeroSlice (M : ℕ) : ThetaMomentIndex g M ⊕ ThetaMomentIndex g M → Point3 g × sameValueAt g → ℂ := Sum.elim (fun a p => normExponent M a (p.1, 0)) (normExponent M)
def ignoreExtra (τ : Point3 g) (z : sameValueAt g) (w : ℂ) : Point3 (g + 1) := upperTriangularCoords (of fun i j =>
  Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i)
def inverseSqrtGenerators (I : Type) [Fintype I] : List (hasGraphSizeBound I) := Finset.univ.toList.map fun l x => (√(1 + x l * x l))⁻¹
def pairIndicator2 (o : Option (archimedeanSum r)) (j : Fin r) : ℂ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def lowerRightBlock (T : CoordinateFamily (g + r)) : CoordinateFamily r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)
def BoundedWittIndex (T : CoordinateFamily (g + r)) : Prop := T.IsSymm ∧ IsReducedSiegelMatrix (tau2 T) ∧ (∀ i j, |(T i j).re| ≤ (g + 2) ^ 2) ∧
  ∃ α : Matrix (Fin g) (Fin r) ℝ, (∀ i j, |α i j| ≤ 3 / 2) ∧ (traceOrthogonalCenter T).map im = (tau2 T).map im * α

def QuarticThetaMomentDegreeBound : Prop := ∀ g M, BoxInputIndex g M → ∀ (c : LayeredIndex g M) i j k l,
  Place2 (hCoeffZeroNe M) 100 fun v => InputCodeIndex M c (fun u => optionalCoordinate i u * optionalCoordinate j u * optionalCoordinate k u * optionalCoordinate l u) v / zeroCharTheta M v
def ReducedSiegelParametrization : Prop := (∀ g (v : Point3 g), IsReducedSiegelMatrix (sym v) → v ∈ LevelFunction g) ∧ ∀ g M b, GrowthBounds.Good g M b →
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (L : List (hasGraphSizeBound Λ)) (T : (Λ → ℝ) → Point3 g),
    Fintype.card Λ = 2 * Fintype.card (archimedeanSum g) ∧ TowerZeroBound L 10 (E 3 b) ∧ (∀ f ∈ L, Condition f) ∧
    (∀ t, T t ∈ LevelFunction g ∧ Function.Injective (fderiv ℝ T t)) ∧ (∀ v, IsReducedSiegelMatrix (sym v) → v ∈ Set.range T) ∧
    (∀ p, ComplexDegreeBound L (E 3 b) fun t => T t p) ∧ ∀ a, ComplexDegreeBound L (E 4 b) fun t => normExponent M a (T t, 0)
def BoundedFrobeniusPrime : Prop := ∀ g r, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Y : (I → ℝ) → CoordinateFamily (g + r)),
  Fintype.card I ≤ 2 * (g + r) ^ 2 ∧ HasBoundedPartials 4 (inverseSqrtGenerators I) ∧ Function.Injective Y ∧
  (∀ i j, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => Y x i j) ∧ (∀ x, BoundedWittIndex (Y x)) ∧
  ∀ b, slotDegree 3 (g + 8) ≤ b → ∀ T, IsBoundedApproximation b T → T ∈ Set.range Y
def BoundedResidueBasisDegree : Prop := ∀ g (τ : Point3 g) (z : sameValueAt g) (w : ℂ) (α : Fin g → ℝ),
  (sym (ignoreExtra τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (ignoreExtra τ z w) i.castSucc (Fin.last g) = z i ∧
    sym (ignoreExtra τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (ignoreExtra τ z w) i.castSucc j.castSucc = sym τ i j) ∧
  (IsReducedSiegelMatrix (sym τ) → (∀ i, |(z i).re| ≤ 3 / 4) → |w.re| ≤ 3 / 4 → (∀ i, (g + 1) * |α i| ≤ 3 / 4) →
    (fun i => (z i).im) = (sym τ).map im *ᵥ α → 2 * ∑ i, ∑ j, |coordFunction τ i j| + 1 ≤ w.im → IsReducedSiegelMatrix (sym (ignoreExtra τ z w)))
def ThetaSeriesAnalyticDerivative : Prop := ∀ g Λ (a b : Fin g → ℝ) F (p : Point3 g × sameValueAt g), 0 < Λ → HasExpGrowthOnReals F → p.1 ∈ heightSubmodule g →
  AnalyticAt ℂ (fun p : Point3 g × sameValueAt g => scaleChain Λ a b (fun u => F u * expDot p.2 u) p.1) p ∧
  ∀ ξ, fderiv ℂ (fun p : Point3 g × sameValueAt g => scaleChain Λ a b (fun u => F u * expDot p.2 u) p.1) p ξ =
    scaleChain Λ a b (fun u => (Real.pi * I * (u ⬝ᵥ sym ξ.1 *ᵥ u) + u ⬝ᵥ ξ.2) * F u * expDot p.2 u) p.1
def arithmeticSubgroup : Prop := ∀ g M, BoxInputIndex g M → ∀ v ∈ LevelFunction g, ∀ (z : sameValueAt g) (α : Fin g → ℝ), (∀ j, |α j| ≤ 3) →
  (fun i => (z i).im) = (sym v).map im *ᵥ α → thetaChar M 0 0 (expDot ((2 * Real.pi * I) • z)) v ≠ 0
def PeriodDomainCompatibility : Prop := ∀ g r M (T : CoordinateFamily (g + r)) (k : PreservesUpper g r M), T.IsSymm → MixedShimura2.co M T k =
  ex (pairIndicator2 k.1 ⬝ᵥ lowerRightBlock T *ᵥ pairIndicator2 k.1 / 2) * InputCodeIndex M k.2 (expDot ((2 * Real.pi * I) • traceOrthogonalCenter T *ᵥ pairIndicator2 k.1)) (upperTriangularCoords (tau2 T))
def ThetaDifferentialClosure : Prop := ∀ g M, BoxInputIndex g M → ∃ (ν : Type) (_ : Fintype ν) (den : ν → Point3 g × sameValueAt g → ℂ),
  Fintype.card ν ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2 ∧ (∀ a, HasPolynomialRepresentation M (thetaMomentWithZeroSlice M) (g + 1) (den a) ∧ ∀ p ∈ thetaNonvanishingDomain g M, den a p ≠ 0) ∧
  ∀ a, AnalyticOnNhd ℂ (Sum.elim (thetaMomentWithZeroSlice M) (fun a p => (den a p)⁻¹) a) (thetaNonvanishingDomain g M) ∧ ∀ ξ,
    HasPolynomialRepresentation M (Sum.elim (thetaMomentWithZeroSlice M) fun a p => (den a p)⁻¹) M fun p => fderiv ℂ (Sum.elim (thetaMomentWithZeroSlice M) (fun a p => (den a p)⁻¹) a) p ξ
def ContDiffExponentialPowerSeries : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (ι : Type) (c : ι → ℂ) (ℓ : ι → V →L[ℂ] ℂ)
  (j : ι → ℕ) (v : V) (s ρ : ℝ), 0 < s → 0 < ρ → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) * ρ ^ j n) →
  ContDiffAt ℂ 1 (fun p : V × ℂ => ∑' n, c n * exp (ℓ n p.1) * p.2 ^ j n) (v, 0)
def LocalIntegrality2 : Prop := ∀ g M (K : ℕ), BoxInputIndex (g + 1) M → 2 * K < M → ∀ a : ThetaMomentIndex g M,
  ∃ (Φ : Point3 (g + 1) × ℝ → ℂ) (c : ThetaMomentIndex (g + 1) M → ℂ), ∀ τ z w,
    (τ ∈ LevelFunction g → (∃ l : ℝ, ignoreExtra τ z (w + l * I) ∈ heightSubmodule (g + 1)) → ContDiffAt ℝ 1 Φ (ignoreExtra τ z w, 0) ∧
      Φ (ignoreExtra τ z w, 0) = ex (K ^ 2 * w / 2) * normExponent M a (τ, (2 * Real.pi * I * K) • z)) ∧
    ∀ l : ℝ, ignoreExtra τ z (w + l * I) ∈ heightSubmodule (g + 1) → Φ (ignoreExtra τ z w, Real.exp (-(Real.pi * l))) =
      Real.exp (Real.pi * l * K ^ 2) * ∑ d, c d * normExponent M d (ignoreExtra τ z (w + l * I), 0)
def TaggedLimitProperty : Prop := ∀ (I Λ N B ν : Type) [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Fintype N] [Fintype B]
  [Fintype ν] (L : List (hasGraphSizeBound Λ)) (L' : List (hasGraphSizeBound I)) (c b : ℕ) (T : (Λ → ℝ) → B → ℂ) (Y : ℝ → N → (I → ℝ) → B → ℂ)
  (f : ℝ → ν → (B → ℂ) → ℂ) (φ : N × ν → ComplexFunction I) (Φ : N × ν → (I → ℝ) × ℝ → ℂ), 16 ≤ b → TowerZeroBound L c b → (∀ u ∈ L, Condition u) →
  Fintype.card I ≤ b → Fintype.card N ≤ b → Fintype.card Λ ≤ b → Fintype.card Λ = 2 * Fintype.card B →
  (∀ j, ComplexDegreeBound L b fun t => T t j) → (∀ t, Function.Injective (fderiv ℝ T t)) → (∀ q k j, ComplexDegreeBound (inverseSqrtGenerators I) b fun x => Y q k x j) →
  (∀ q a, (ComplexDegreeBound L b fun t => f q a (T t)) ∧ ∀ t, DifferentiableAt ℝ (f q a) (T t)) → (∀ a, IsSmoothComplexFunction (φ a)) →
  (∀ a x, ContDiffAt ℝ 1 (Φ a) (x, 0) ∧ Φ a (x, 0) = φ a x) →
  (∀ x₀, ∀ᶠ p in 𝓝 ((x₀, 0) : (I → ℝ) × ℝ), 0 < p.2 → ∀ k, Y p.2 k p.1 ∈ Set.range T ∧
    ∀ a, Φ (k, a) p = f p.2 a (Y p.2 k p.1)) → Ext (inverseSqrtGenerators I) φ L' → TowerZeroBound L' (c + 3) b
def MixedThetaParametrization (g r M b b' : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (hasGraphSizeBound I)) (K : PfaffianCounting.SchemeClass 14)
  (Y : (I → ℝ) → CoordinateFamily (g + r)) (s : ComplexFunction I), Fintype.card I ≤ b' ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b' ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (PfaffianCounting.pull e))) ∧ Continuous Y ∧ Function.Injective Y ∧ (∀ t, Y t ∈ siegelBlockMatrices g r ∧ s t ≠ 0) ∧
  (∀ p, IsBoundedApproximation b p → p ∈ Set.range Y) ∧ (∀ i j, ComplexDegreeBound L b' fun t => Y t i j) ∧ ∀ k, ComplexDegreeBound L b' fun t => s t * MixedShimura2.co M (Y t) k
def EffectiveThetaRepresentationBound : Prop := ∀ g r M b R, GrowthBounds.Good (g + 1) M b → b ≤ R → g + r ≤ R → MixedThetaParametrization g r M R (E 8 R)
def MixedParametrizationFromInputs : Prop := ReducedSiegelParametrization → BoundedFrobeniusPrime → BoundedResidueBasisDegree → arithmeticSubgroup → PeriodDomainCompatibility → ThetaDifferentialClosure → LocalIntegrality2 → TaggedLimitProperty → EffectiveThetaRepresentationBound
def pointCountingAssembly : Prop := (∀ g M, logT 5 g M → GrowthBounds.Good g M (E 20 M)) → PeriodDomainCompatibility → ThetaSeriesAnalyticDerivative → EffectiveThetaRepresentationBound → CountingToAnalyticCurve

end ZilberPink3.C
