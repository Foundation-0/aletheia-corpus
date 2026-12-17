/- Reading edition
States hypotheses that Frobenius structures are p times integral group elements, that
Galois conjugation respects isogeny relations among period data, and that isogenies factor
into coprime and p-power parts.
-/

import P.PureShimura.C.ChartMeetAndFiniteEtaleExtensions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix
variable {p : ℕ} [Fact p.Prime] (v : normProduct.Place2 p) {D : Datum2} (C : D.ThetaFamilyData) (s : normProduct.GradedPairingData) {l : ℕ} (H : Transfer4.WeightedLieData s.N l)
  (𝒜 : ∀ M, Set (normProduct.GaussianRayAgreement v C s M)) (Φ : ∀ {M} (a : normProduct.GaussianRayAgreement v C s M), (a.R →+* a.R) → SquareMatrix s.N a.R)
def InvarianceCondition : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), normProduct.Lift a φ →
  ∃ g ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def CellAssignment : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.IsThetaFrobCongruent σ ∨ v.IsInertiaOnAlgebraic σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : SquareMatrix s.N ℂ), normProduct.IsBoundedIsogeny D D d α → a.On2 x y E → b.On2 x₁ (normProduct.translateWitt α y) E₁ → C.GaloisCompatibleData σ y y' u →
    C.GaloisCompatibleData σ (normProduct.translateWitt α y) (normProduct.translateWitt β y') u₁ → IsRationallyIntertwined u u₁ α β → a.On2 (σ'.comp x) y' E' → b.On2 (σ'.comp x₁) (normProduct.translateWitt β y') E₁' →
    E₁ * normProduct.ratMatrixToComplex α = k * E → E₁' * normProduct.ratMatrixToComplex β = k.map σ * E'
def hasCoprimePPowerFactorization (D : Datum2) (p : ℕ) : Prop := ∀ d α, normProduct.IsBoundedIsogeny D D d α → ∃ d' α' j β, Nat.Coprime d' p ∧ normProduct.IsBoundedIsogeny D D d' α' ∧
  normProduct.IsBoundedIsogeny D D (p ^ j) β ∧ normProduct.Eqv p 3 β 1 ∧ α = α' * β
end PureShimura2.LatticeModel
