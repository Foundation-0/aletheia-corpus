/- Reading edition
Defines torsion fixing modulo nonunits, Galois compatibility of transition matrices, and
Frobenius lift data on adic families, stating existence of such models for almost all
primes.
-/

import P.PureShimura.G.GlobalIntegralChartModels
import P.PureShimura.P.ProportionalChartGluingConditions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : Place2 p) {D : Datum2} (C : D.ThetaFamilyData) (s : GradedPairingData) {l : ℕ} (H : Transfer4.WeightedLieData s.N l)
  (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M)) (Φ : ∀ {M} (a : GaussianRayAgreement v C s M), (a.R →+* a.R) → SquareMatrix s.N a.R)
def InvarianceCondition : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), Lift a φ →
  ∃ g ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def CellAssignment : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.IsThetaFrobCongruent σ ∨ v.IsInertiaOnAlgebraic σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : SquareMatrix s.N ℂ), IsBoundedIsogeny D D d α → a.On2 x y E → b.On2 x₁ (translateWitt α y) E₁ → C.GaloisCompatibleData σ y y' u →
    C.GaloisCompatibleData σ (translateWitt α y) (translateWitt β y') u₁ → IsRationallyIntertwined u u₁ α β → a.On2 (σ'.comp x) y' E' → b.On2 (σ'.comp x₁) (translateWitt β y') E₁' →
    E₁ * ratMatrixToComplex α = k * E → E₁' * ratMatrixToComplex β = k.map σ * E'
def galoisTransitionCompatible : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V) M, v.IsThetaFrobCongruent σ → (∀ x, (σ' x : ℂ) = σ x) →
  ∀ a ∈ 𝒜 M, ∀ a' ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ b' ∈ 𝒜 M, ∀ (ι : b.R ≃+* a.R) (ι' : b'.R ≃+* a'.R),
  (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) → (∀ i, ι' (b'.t i) = a'.t i ∧ ∀ c, ι' (b'.A i c) = a'.A i c) →
  ∀ u₀ uPrimeZero, (∀ x y E y' u, a.On2 x y E → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) u₀ → ∃ E', b.On2 ((σ'.comp x).comp ι.toRingHom) y' E') →
  (∀ x y E y' u, a'.On2 x y E → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) uPrimeZero → ∃ E', b'.On2 ((σ'.comp x).comp ι'.toRingHom) y' E') →
  ∀ d α β x y E x' E' y₁ u u' E₁ E₁' (Γ : SquareMatrix s.N ℂ), IsBoundedIsogeny D D d α → a.On2 x y E → a'.On2 x' (translateWitt α y) E' → C.GaloisCompatibleData σ y y₁ u →
    C.GaloisCompatibleData σ (translateWitt α y) (translateWitt β y₁) u' → IsRationallyIntertwined u u' α β → sameValueAt M (u M) u₀ → sameValueAt M (u' M) uPrimeZero →
    b.On2 ((σ'.comp x).comp ι.toRingHom) y₁ E₁ → b'.On2 ((σ'.comp x').comp ι'.toRingHom) (translateWitt β y₁) E₁' →
    E' * ratMatrixToComplex α = Γ * E → E₁' * ratMatrixToComplex β = Γ.map σ * E₁
structure FrobeniusLiftData {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (GlobalChartModel C s K N)) (c : Vec2 D.n ℝ) (δ : SquareMatrix D.n ℚ) : Prop
    extends AdicReductionOfGlobalCharts C s v H 𝒢 δ 𝒜 Φ where
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → IsBoundedIsogeny D D d α → a.On2 x (translateWitt α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  exists_congruence_height_bound : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → isWeightTriangular (Φ a φ) → Nat.Coprime d p → IsBoundedIsogeny D D d β → a.On2 x (translateWitt β c) E →
    ∃ γ ∈ D.level2 3, ∃ β', IsBoundedIsogeny D D d β' ∧ δ * queryKey γ.1 * β = β' * δ ∧ FieldInequalityAt a a p φ (Φ a φ) (δ * queryKey γ.1) x (translateWitt β c)
  inr : InvarianceCondition v C s H 𝒜 Φ
  sg : CellAssignment v C s 𝒜
  signOf2 : galoisTransitionCompatible v C s 𝒜
  tg : HasBoxTagIndices 𝒜
  exists_avoiding_lift_maximal : hasCommonRefinementOfProportional 𝒜
def existsFrobeniusLiftModel (S : Scheme2) : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (GlobalChartModel (S.C D) s K N₀)), s.L = H.L ∧ FiniteGrowthAlgebra.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ FiniteIntegralCover (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : Place2 p, (∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, ReductionSplitData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, FrobeniusLiftData v (S.C D) s H 𝒜 Φ 𝒢 c δ))

end PureShimura2.normProduct
