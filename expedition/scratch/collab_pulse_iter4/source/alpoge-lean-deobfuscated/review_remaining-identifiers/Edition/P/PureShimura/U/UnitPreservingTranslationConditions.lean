/- Reading edition
Defines when charts admit translations by congruent rational automorphisms preserving
units of linear combinations of coordinates, and when points pulled back along an over-map
lift to the refining chart.
-/

import P.PureShimura.P.ProportionalChartGluingConditions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : Place2 p} {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData}
def IsAdmissibleIsogeny (D : Datum2) (r m : ℕ) (U : RationalSubspace D.n) (α : SquareMatrix D.n ℚ) : Prop := (∃ j, IsBoundedIsogeny D D (r ^ j) α) ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
  ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a
def unitPreservingTranslation (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M)) (r m : ℕ) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M),
  ∀ U, U = ⊤ ∨ isAdaptedTripleBlock c 𝔱 U → ∀ x, ∀ y ∈ D.subspaceSlice U c, ∀ E (n : ℕ) (b : Fin n → v.V) (h : Fin n → a.R), a.On2 x y E →
    IsUnit (∑ l, b l * x (h l)) → ∃ α x' E', IsAdmissibleIsogeny D r m U α ∧ a.On2 x' (translateWitt α c) E' ∧ IsUnit (∑ l, b l * x' (h l))
def overLiftsPoints (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M)) : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ c ∈ 𝒜 M, ∀ η g x y E, Over c a η g 1 →
  a.On2 (RingHom.comp x η) y E → ∃ E', c.On2 x y E'

end PureShimura2.normProduct
