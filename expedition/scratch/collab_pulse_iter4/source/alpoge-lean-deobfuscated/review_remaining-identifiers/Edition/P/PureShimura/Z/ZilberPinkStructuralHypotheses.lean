/- Reading edition
Defines the projection compatibility predicate, chart coordinates with an inverted
denominator, and the structural hypotheses on analytic arcs, sections, transcendence
degree, special closures and optimal subvarieties used in the main assembly.
-/

import P.PureShimura.A.AlgebraicFlowHypotheses
import P.PureShimura.W.WeaklySpecialStrataAndDefect
import P.PureShimura.C.CoreStatementsAndTheirImplications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.G
open Matrix MvPolynomial Filter Topology PureShimura2.FunctionalTranscendence
open Siegel2 (HasTranscendenceDegreeAtMost partitionEntropy)
variable (D : Datum2)

def CongruentLevel (y : Vec2 D.n ℝ) (Q : SquareMatrix D.n ℂ) : Prop := (1 - D.bracket2 y) * Q = 0 ∧ ∃ u, Q * u = D.bracket2 y
def quadraticCombination {n m : ℕ} (c : Option (Fin m) × Option (Fin m) → SquareMatrix n ℂ) (η : Fin m → ℂ) : SquareMatrix n ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
def affineCoord2 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (h : MvPolynomial κ ℂ) (y : A) (o : Option κ) : ℂ :=
  o.elim (eval (Siegel2.F.embed2 θ c₀ y) h)⁻¹ (Siegel2.F.embed2 θ c₀ y)
def uniformAuxiliaryCoordinateData (M : ℕ) (S : Set (Vec2 D.n ℝ)) : Prop := ∃ U y, D.TorsionMatrixCompatibility U y ∧ S = orbitSet (D.level2 M) (D.subspaceSlice U y)

def HasInvariantPlacementSize : Prop := ForAllThetaBases fun D _ κ _ θ => ∀ c : ThetaCoordinateChange D, ∀ y₁ ∈ D.X, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ)
  (H : (Fin c.N → ℂ) → SquareMatrix D.n ℂ) (X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ) (a : Fin c.N → Option κ → MvPolynomial (Option κ) ℂ)
  (B : Fin c.N → SquareMatrix D.n (MvPolynomial (Option κ) ℂ)), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
  (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧
  (∀ z, (∀ f, (∀ y ∈ D.X, eval (θ y) h ≠ 0 → eval (affineCoord2 θ c₀ h y) f = 0) → eval z f = 0) →
    ∃ y ∈ D.X, eval (θ y) h ≠ 0 ∧ affineCoord2 θ c₀ h y = z) ∧
  ∀ v ∈ c.Ω, eval (θ (c.pt v)) h ≠ 0 → θ (c.pt v) c₀ ≠ 0 ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
    D.bracket2 D.y₀ * H v * D.bracket2 (c.pt v) = H v * D.bracket2 (c.pt v) ∧ D.bracket2 (c.pt v) * (H v)⁻¹ * D.bracket2 D.y₀ = (H v)⁻¹ * D.bracket2 D.y₀ ∧
    (∀ z, ∃ r : Fin c.N → ℂ, z = ∑ k, r k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => affineCoord2 θ c₀ h (c.pt v) o) v (X k v) = eval (affineCoord2 θ c₀ h (c.pt v)) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((B k).map (eval (affineCoord2 θ c₀ h (c.pt v))) * H v) p q
def AnalyticCurveStatement : Prop := ForAllThetaBases fun D M κ _ θ => ∀ (c : ThetaCoordinateChange D) W W' (c₀ : κ) U y, Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W →
  Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) W' → ¬ W ⊆ W' → (∀ x ∈ D.X, x ∉ W' → θ x c₀ ≠ 0) → D.TorsionMatrixCompatibility U y →
  W ⊆ orbitSet (D.level2 M) (D.subspaceSlice U y) → ∃ γ ∈ D.level2 M, ∃ (j : Fin (Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W) → κ)
    (s : (Fin (Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W) → ℂ) → Fin c.N → ℂ), AnalyticAt ℂ s 0 ∧ s 0 ∈ c.Ω ∧ c.pt (s 0) ∉ W' ∧
    ∀ᶠ τ in 𝓝 0, c.pt (s τ) ∈ W ∩ act2 γ '' D.subspaceSlice U y ∧
      ∀ i, Siegel2.F.embed2 θ c₀ (c.pt (s τ)) (j i) = Siegel2.F.embed2 θ c₀ (c.pt (s 0)) (j i) + τ i
def AnalyticProjectionSections : Prop := ∀ (D : Datum2) (c : ThetaCoordinateChange D) U y₁, D.TorsionMatrixCompatibility U y₁ → ∃ (q : _ → SquareMatrix D.n ℂ) (η : (Fin c.N → ℂ) → Fin (D.hFinMod U y₁) → ℂ)
  (R : (Fin c.N → ℂ) → SquareMatrix D.n ℂ), (∀ y ∈ D.X, ∀ z, CongruentLevel D y (quadraticCombination q z) → y ∈ D.subspaceSlice U y₁) ∧ ∀ v ∈ c.Ω, AnalyticAt ℂ η v ∧
    (∀ i i', AnalyticAt ℂ (fun v => R v i i') v) ∧ (c.pt v ∈ D.subspaceSlice U y₁ → (1 - D.bracket2 (c.pt v)) * quadraticCombination q (η v) = 0 ∧
      quadraticCombination q (η v) * R v * D.bracket2 (c.pt v) = D.bracket2 (c.pt v))
def TranscendenceDegreeComparison : Prop := ∀ (D : Datum2) (y : ℂ → Vec2 D.n ℝ) (Q : ℂ → SquareMatrix D.n ℂ) (a : ℕ), D.LocalModelGrowth y → Siegel2.IsHolomorphicAtIdentity (partitionEntropy Q) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, CongruentLevel D (y t) (Q t)) → HasTranscendenceDegreeAtMost a (partitionEntropy Q) → HasTranscendenceDegreeAtMost a fun t => D.co D.y₀ (y t)
def BoundedSeminormKernelGenerators : Prop := ForAllThetaBases fun D M κ _ θ => ∀ U, ∃ (𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ)) (m : ℕ),
  (∀ y, D.TorsionMatrixCompatibility U y → D.hFinMod U y = m) ∧ ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ q)) f = 0) ↔
      ∃ y, D.TorsionMatrixCompatibility U y ∧ p ∈ orbitSet (D.level2 M) {y} ∧ q ∈ orbitSet (D.level2 M) (D.subspaceSlice U y))
def SpecialClosureCountableCover : Prop := ForAllThetaBases fun D M _ _ θ => Siegel2.F.hasSpecialClosure D.X (Siegel2.F.coordForm θ) (uniformAuxiliaryCoordinateData D M) ∧
  ∀ W (𝒞 : Set (Set (Vec2 D.n ℝ))), Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W → 𝒞.Countable →
    (∀ Z ∈ 𝒞, Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def FinitenessStatement2 : Prop := ForAllThetaBases fun D M _ _ θ => ∀ V, Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) V → ∃ 𝒰 : Set (RationalSubspace D.n), 𝒰.Finite ∧
  ∀ W, Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm θ) (uniformAuxiliaryCoordinateData D M) V W → ∃ U ∈ 𝒰, ∃ y, D.TorsionMatrixCompatibility U y ∧
    IsLeast {S | uniformAuxiliaryCoordinateData D M S ∧ W ⊆ S} (orbitSet (D.level2 M) (D.subspaceSlice U y))
def GeometryFromTransportAndInverse : Prop := zariskiLimit → PeriodCoordinateTopology → HasInvariantPlacementSize → AnalyticCurveStatement → AnalyticProjectionSections → TranscendenceDegreeComparison → BoundedSeminormKernelGenerators → SpecialClosureCountableCover → AnalyticUniformization → ThetaAlgebraicityFromTorsion → F.CanonicalHeights2 → F.LieDomainTransportByIsomorphism → FinitenessStatement2
def uniformPrimeIndexedPeriodBound : Prop := ThetaBaseExistence → AnalyticUniformization → ThetaAlgebraicityFromTorsion → CharacterizationStatement → TranscendenceDegreeComparison → SpecialClosureCountableCover → FinitenessStatement2 → WellDefinednessStatements

end PureShimura2.G
