/- Reading edition
States two input properties for Lie algebras of exceptional type E6 or E7, a generation
dichotomy for simple subalgebras normalized by a Cartan subalgebra and
Killing-orthogonality of cube-idempotent Cartan elements.
-/

import P.PureShimura.L.LieLatticeHodgeSpecifications

set_option autoImplicit false
namespace PureShimura2.BinaryPolynomial2
def GramDeterminantAndGenerationBounds : Prop := Lie.ForAllSystems fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.IntegralChangeOfBasis H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.realizedDominantWeights b 𝔲, μ ≠ 0) → H ≤ 𝔲.normalizer →
    (∀ N W : Submodule ℂ 𝔤, (∀ z : 𝔤, (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a ∈ N, ⁅z, a⁆ ∈ N) →
      (∀ a ∈ N, ∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ⁅z, a⁆ = 0 → a ∈ W) → N ≤ W) ∨
    ∃ ν ∈ H, Lie.adIntEigenspaceSum ν = ⊤ ∧ Lie.adIntEigenspaceSum ((2 : ℂ)⁻¹ • ν) = 𝔲.toSubmodule ⊔ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤).toSubmodule
def ExceptionalOrthogonality : Prop := Lie.ForAllSystems fun {𝔤 _ _ H _} b => Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  ∀ x ∈ H, ∀ y ∈ H, LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x → LieAlgebra.ad ℂ 𝔤 y ^ 3 = LieAlgebra.ad ℂ 𝔤 y →
    killingForm ℂ 𝔤 x y = 0 → x = 0 ∨ y = 0
end PureShimura2.BinaryPolynomial2
