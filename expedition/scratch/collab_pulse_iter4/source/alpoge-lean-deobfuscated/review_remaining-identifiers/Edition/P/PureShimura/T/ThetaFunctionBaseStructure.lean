/- Reading edition
Defines a theta base structure of growth-controlled functions separating lattice orbits
and controlling tangent directions, plus closedness, product, and existence-with-matching
properties stated as propositions.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup
open Matrix Complex MvPolynomial PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm)

structure ThetaBaseData (D : Datum2) (M : ℕ) (Λ : Subgroup (IntGL D.n)) (k : ℕ) {κ : Type} [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) : Prop where
  coordForm : 0 < k ∧ 0 < M ∧ 3 ∣ M ∧ HasLocalProductExpansion.IntegralOverCoordinates D M Λ ∧ ∀ i, (fun y => θ y i) ∈ D.polynomialGrowthFunctions ∧ HasLocalProductExpansion.AutomorphyHypothesis D Λ k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, NonzeroScalarProportional (θ y) (θ y') → y' ∈ orbitSet (D.level2 M) {y}
  theta_tangent_eq_zero_of_proportional : ∀ y, D.LocalModelGrowth y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  boundedCoannihilator : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ orbitSet Λ K
def thetaClosedSetsProperty : Prop := ∀ (D : Datum2) M Λ k (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ), ThetaBaseData D M Λ k θ →
  ∀ W, approxClosure D M W → Siegel2.F.Closed2 D.X (coordForm θ) W
def thetaBaseProductProperty : Prop := ForAllThetaCoordinateModels fun D D' E e => ∀ M Λ Λ' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : Vec2 D.n ℝ → κ → ℂ)
  (θ' : Vec2 D'.n ℝ → κ' → ℂ), ThetaBaseData D M Λ k θ → ThetaBaseData D' M Λ' k' θ' → ∃ lambdaProd, ThetaBaseData E M lambdaProd (k * k')
    (stateAt e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def thetaBaseExistenceWithMatching : Prop := ForAllPeriodSetups fun _ D ρ π => ∀ T, IsSiegelCorrespondence ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (Λ : Subgroup (IntGL D.n)) (k : ℕ) (κ : Type)
  (_ : Fintype κ) (θ : Vec2 D.n ℝ → κ → ℂ), ThetaBaseData D M Λ k θ ∧ ∀ σ y y' u, T.GaloisCompatibleData σ y y' u → ∃ A : Matrix κ κ ℂ,
    ∀ x' ∈ D.X, ∃ x, T.IsConjugateAtLevel σ u M x x' ∧ NonzeroScalarProportional (fun i => σ (θ x i)) (A *ᵥ θ x')
end PureShimura2.LinearGroup
