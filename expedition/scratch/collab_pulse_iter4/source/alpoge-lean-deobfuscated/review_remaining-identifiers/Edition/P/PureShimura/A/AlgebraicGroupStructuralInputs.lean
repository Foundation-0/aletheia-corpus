/- Reading edition
Formulates structural hypotheses about algebraic groups, including centralizers of regular
torus elements, span preservation under conjugation, commuting fixed vectors of
unipotent-type elements, p-adic logarithm generators and admissibility transport.
-/

import P.PureShimura.T.TorusCentralizerAndCoreReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2

def ratVecCast {n : ℕ} (F : Type) [Field F] [CharZero F] (a : Vec2 n ℚ) : Vec2 n F := fun i => (a i : F)
def baseChangeSpan {n : ℕ} (F : Type) [Field F] [CharZero F] (U : RationalSubspace n) : Submodule F (Vec2 n F) :=
  Submodule.span F ((fun x i => (x i : F)) '' (U : Set (Vec2 n ℚ)))
def InertiaAutoFixesIntegral : Prop := ∀ (D : Datum2), ∀ y ∈ D.X, ∀ d δ (F : Type) [Field F] [CharZero F], normProduct.IsBoundedIsogeny D D d δ → normProduct.translateWitt δ y = y →
  inUnipotentClosure D.L (δ.map (Rat.cast : ℚ → F)) → (∀ m : ℕ, 0 < m → ∀ a b, δ ^ m *ᵥ a = a → δ ^ m *ᵥ b = b → ad D.L ℚ a *ᵥ b = 0) →
  ∃ 𝔱, isAdmissibleTorusPoint D 𝔱 y ∧ ∀ m : ℕ, 0 < m → (∀ a, δ ^ m *ᵥ a = a ↔ a ∈ 𝔱) ∧ ∀ x, ∃ a ∈ 𝔱, ∃ z, x = a + (δ ^ m - 1) *ᵥ z
def RegularTorusCentralizer : Prop := ∀ n l (H : Transfer4.WeightedLieData n l), FiniteGrowthAlgebra.Std H → ∀ (F : Type) [Field F] [CharZero F], ∀ t ∈ FiniteGrowthAlgebra.T H (⊤ : Subring F),
  (∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → t i i ^ m ≠ 1) → ∀ g ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring F), g * t = t * g → g ∈ FiniteGrowthAlgebra.T H ⊤
def TorusCentralizerInAdjoin : Prop := ∀ (D : Datum2) 𝔱 x, isAdmissibleTorusPoint D 𝔱 x → ∃ t ∈ 𝔱, ∀ (F : Type) [Field F] [CharZero F] (g : SquareMatrix D.n F), Lie.isAutomorphismMatrix D.L g →
  (∀ a ∈ 𝔱, g *ᵥ ratVecCast F a = ratVecCast F a) → g ∈ Algebra.adjoin F {ad D.L F (ratVecCast F t)}
def InverseTransportPreservesSpan : Prop := ∀ (D : Datum2) U y 𝔱 x ρ, D.IsAdmissibleExtension U y → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → isAdmissibleTorusPoint D 𝔱 x → isFixedTorusConjugate D 𝔱 ρ →
  (∀ m : ℕ, 0 < m → ∀ a, ρ ^ m *ᵥ a = a → a ∈ 𝔱) → ∀ (F : Type) [Field F] [CharZero F] (a g : SquareMatrix D.n F), Lie.isAutomorphismMatrix D.L a →
  ρ.map Rat.cast * a = a * g → (∀ z ∈ U, g *ᵥ ratVecCast F z ∈ baseChangeSpan F U) → ∀ z ∈ 𝔱, a⁻¹ *ᵥ ratVecCast F z ∈ baseChangeSpan F U
def FixedVectorsCommuteUnipotent : Prop := ∀ (D : Datum2) (F : Type) [Field F] [CharZero F] (g A : SquareMatrix D.n F) (h : Vec2 D.n F), inUnipotentClosure D.L g → tripleNormLimit (ad D.L F h) →
  (∀ b b', ad D.L F h *ᵥ b = 0 → ad D.L F h *ᵥ b' = 0 → ad D.L F b *ᵥ b' = 0) → ad D.L F h * A = 0 →
  (∀ v, (g - 1) ^ D.n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) → ∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L F a *ᵥ b = 0
def PadicLogarithmGenerator : Prop := ∀ (D : Datum2) (l : ℕ) [Fact l.Prime] (g : SquareMatrix D.n ℚ_[l]), 2 < l → Lie.isAutomorphismMatrix D.L g →
  (∀ i j, ‖(g - 1) i j‖ ≤ ‖(l : ℚ_[l])‖ ∧ ‖g⁻¹ i j‖ ≤ 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[l] {g} ∧
    ∀ z, ad D.L _ a *ᵥ z = 0 ↔ g *ᵥ z = z
def TransportPreservesAdmissible : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ y u U, C.GaloisCompatibleData σ y y u → D.IsAdmissibleExtension U y → IsModularlyIntertwined u U U

end PureShimura2.LatticeModel
