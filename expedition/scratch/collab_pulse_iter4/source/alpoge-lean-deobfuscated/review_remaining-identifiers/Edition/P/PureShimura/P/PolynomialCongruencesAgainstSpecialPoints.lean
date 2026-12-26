/- Reading edition
Defines evaluations of polynomials in chart coordinates and transport entries, and
predicates asserting that vanishing or p-power divisibility at all special isogenous
points propagates to given ring points.
-/

import P.PureShimura.F.FrobeniusLocalCrystalStepData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2 MvPolynomial

variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D C p) {M : ℕ} (N : ℕ) (a a' : normProduct.GaussianRayAgreement e.w C e.s M)
  (κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)) {A : Type} [CommRing A] (j : e.W →+* A)
abbrev IsTranslationBound := MvPolynomial (a.R ⊕ a'.R ⊕ Fin e.s.N × Fin e.s.N) e.W
def val (x : a.R →+* A) (x' : a'.R →+* A) (Γ : SquareMatrix e.s.N A) (f : IsTranslationBound e a a') : A :=
  eval₂ j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2)) f
def IsSplitGadget (α : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V) (Γ : SquareMatrix e.s.N e.w.V) : Prop :=
  normProduct.IsBoundedIsogeny D D (p ^ (2 * N)) α ∧ congruentModAwayFromP M (auxWidth p α) κ ∧ ∃ E E', a.On2 x y E ∧ a'.On2 x' (normProduct.translateWitt α y) E' ∧
    (p : ℂ) ^ (2 * N) • (E' * normProduct.ratMatrixToComplex α) = Γ.map e.w.V.subtype * E
def upperHalf (x : a.R →+* A) (x' : a'.R →+* A) (Γ : SquareMatrix e.s.N A) : Prop :=
  ∀ f, (∀ α y ξ baseHom2 Γ', IsSplitGadget e N a a' κ α y ξ baseHom2 Γ' → val e a a' e.ι ξ baseHom2 Γ' f = 0) → val e a a' j x x' Γ f = 0
def IsInvariantFamily (α : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) : Prop := ∃ d β β' τ h, Nat.Coprime d p ∧ normProduct.IsBoundedIsogeny D D d β ∧ normProduct.IsBoundedIsogeny D D d β' ∧
  y = normProduct.translateWitt β D.y₀ ∧ normProduct.DiagonalTorsion e.w e.𝔱 3 h τ ∧ normProduct.IsBoundedIsogeny D D (p ^ N) τ ∧ h ∈ Submodule.span ℂ (permutationTags '' (project2 e.𝔱 : Set (Vec2 D.n ℝ))) ∧
  (∀ x, (∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) ∧ α * β = β' * (τ * e.δ ^ N)
def exponentialTransportMatrix (x : a.R →+* A) (x' : a'.R →+* A) (Γ : SquareMatrix e.s.N A) : Prop := ∀ (i : ℕ) f, (∀ α y ξ baseHom2 Γ', IsInvariantFamily e N α y →
  IsSplitGadget e N a a' κ α y ξ baseHom2 Γ' → (p : e.w.V) ^ i ∣ val e a a' e.ι ξ baseHom2 Γ' f) → (p : A) ^ i ∣ val e a a' j x x' Γ f
def HasExpGrowthOnReals (φ : A →+* A) : Prop := TorsionApproximation p A ∧ Lift p φ ∧ φ.comp j = j.comp e.frobeniusOnValuationRing ∧ (Ideal.span {(p : A)}).IsMaximal
def pairConsistencyIndicator (x : a.R →+* A) : Prop := ∃ ξ y E, a.On2 ξ y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w, e.ι w = ξ c ∧ x c = j w
def IsLiftedFrobeniusMatrix (φ : A →+* A) (x : a.R →+* A) (G : SquareMatrix e.s.N A) : Prop := ∃ φ₀, normProduct.Lift a φ₀ ∧ IsLiftCompatible p e.H (e.selectCoordinateBlock a φ₀) φ x G
def iterate_shifted_ack_le {n : ℕ} (φ : A →+* A) (G : SquareMatrix n A) : ℕ → SquareMatrix n A
  | 0 => 1
  | N + 1 => (iterate_shifted_ack_le φ G N).map φ * G
def neatCompatibleMonoid (Γ₀ : SquareMatrix e.s.N A) : Prop := ∀ (F : Type) [Field F] [CharZero F] (f : A →+* F),
  ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring F), Γ₀.map f = (p : F) ^ N • g
def FixesLowVectors {k : Type} [Field k] (ρ : A →+* LaurentSeries k) {R : Type} [CommRing R] (x : R →+* A) : Prop :=
  ∀ f, ρ (x f) ∈ (algebraMap (PowerSeries k) (LaurentSeries k)).range
def ForAllLevels (Q : ∀ {M : ℕ} (_ : normProduct.GaussianRayAgreement e.w C e.s M) (O : Type) [CommRing O], (e.W →+* O) → (O →+* O) → Prop) : Prop :=
  ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ (O : Type) [CommRing O] j φ, HasExpGrowthOnReals e j φ → Q a O j φ
structure LocalHypotheses : Prop where
  exists_lift9 : ForAllLevels e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k) N x G G' Γ₀,
    Function.Surjective ρ → ρ p = 0 → pairConsistencyIndicator e a j x → FixesLowVectors ρ x → IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) →
    HasIndexFactorization p e.H e.μ ⊤ G' → IsUnit (weightOneMinor e.H e.μ G') → neatCompatibleMonoid e N Γ₀ → Intertwining2 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ levelCongruenceSet D p 3, ∃ x' g G₂, FixesLowVectors ρ x' ∧ Lie.isAutomorphismMatrix e.H.L g ∧
      exponentialTransportMatrix e N a a' κ j x x' (g * (Γ₀.map (φ ^ N : O →+* O) * iterate_shifted_ack_le φ G N)) ∧ IsLiftedFrobeniusMatrix e a' φ x' G₂ ∧
      Intertwining2 φ (G'.map (φ ^ N : O →+* O)) G₂ g
  wittVariables : ForAllLevels e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ levelCongruenceSet D p 3, ∀ κ₂ ∈ levelCongruenceSet D p 3,
    ∀ x₁ x₂ Γ (g : SquareMatrix e.s.N O), IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) → IsUnit g → exponentialTransportMatrix e N a a₁ κ₁ j x x₁ Γ →
      exponentialTransportMatrix e N a a₂ κ₂ j x x₂ (g * Γ) → exponentialTransportMatrix e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
  power_series_congruence_lift_of_inputs : ForAllLevels e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ levelCongruenceSet D p 3, ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → IsLiftedFrobeniusMatrix e a φ' x G → IsLiftedFrobeniusMatrix e a' φ' x' G' → IsUnit (weightOneMinor e.H e.μ G) →
    Intertwining2 φ' G G' Γ → isWeightTriangular e.H e.μ Γ → exponentialTransportMatrix e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → exponentialTransportMatrix e N a a' κ (PowerSeries.C.comp j) x x' Γ
  alg : ForAllLevels e fun {M} a O _ j _ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ x x' Γ, upperHalf e N a a' κ j x x' Γ →
    (∀ i, IsAlgebraic ↥(x.range ⊔ j.range) (x' (a'.t i))) ∧ ∀ i i', IsAlgebraic ↥(x.range ⊔ j.range) (Γ i i')
  extended_group_law_consequences : ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M), ∀ N κ ξ baseHom2 Γ, upperHalf e N a a' κ e.ι ξ baseHom2 Γ →
    ∃ α y, IsSplitGadget e N a a' κ α y ξ baseHom2 Γ
def RetractionForLocalCharts : Prop := forAllLargePrimeData fun e _ => LocalHypotheses e

end PureShimura2.LatticeModel
