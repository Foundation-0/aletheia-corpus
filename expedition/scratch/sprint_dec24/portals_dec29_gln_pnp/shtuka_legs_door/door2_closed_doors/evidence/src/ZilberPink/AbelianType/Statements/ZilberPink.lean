import ZilberPink.Siegel.Statement
import ZilberPink.Shimura.Statement

set_option autoImplicit false
noncomputable section
namespace IsobaricSumTheory
open Matrix ShimuraZilberPink
open SiegelZilberPink (Pt Mat siegel IsComplexStructureOf)

variable {n : ℕ} (L : LieLat n) (J₀ : Fin n → ℝ)

structure Cover (g m : ℕ) where
  ρ : Fin n → Mat g ℚ
  z : Fin m → Mat g ℚ
  t : Fin m → ℝ
  τ₀ : Pt g
  ind : LinearIndependent ℚ ρ
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (L.c i k j : ℚ) • ρ k
  spρ : ∀ i, (ρ i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * ρ i = 0
  mem_symplecticLieAlgebra : ∀ k, (z k)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * z k = 0
  cen : ∀ k, (∀ i, z k * ρ i = ρ i * z k) ∧ ∀ l, z k * z l = z l * z k
  mem : τ₀ ∈ siegel g
  cx : IsComplexStructureOf τ₀ ((2 : ℝ) • ∑ i, J₀ i • (ρ i).map (Rat.cast : ℚ → ℝ) + ∑ k, t k • (z k).map (Rat.cast : ℚ → ℝ))

def ZilberPink : Prop :=
  ∀ (n : ℕ) (L : LieLat n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ pts L →
    (∃ g m, Nonempty (Cover L J₀ g m)) → Arithmetic L J₀ Γ → Sound L J₀ Γ ∧
      (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧ AtypFinite L J₀ Γ

end IsobaricSumTheory
