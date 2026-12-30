import ZilberPink.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix
variable {g : ℕ}

abbrev SymplecticIntVec (g : ℕ) := SymplecticIndex g → ℤ
def sp (a b : SymplecticIntVec g) : ℤ := a ⬝ᵥ J (Fin g) ℤ *ᵥ b
def hf (m : SymplecticIndex g → Fin 2) : SymplecticIntVec g := fun i => ((m i : ℕ) : ℤ)
def sg (n : SymplecticIntVec g) : ℤ := ∑ j, n (.inl j) * n (.inr j)

structure Sys {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : SymplecticIntVec g → F) : Prop where
  z0 : ζ 0 = 1
  zetaAdd : ∀ a b, ζ (a + b) = ζ a * ζ b
  zeta_half : ζ (4 * h ^ 2) = -1
  even : ∀ a, u (-a) = u a
  per : ∀ a n, u (a + (2 * h) • n) = ζ (4 * h ^ 2 * sg n + 2 * h * sp n a) * u a
  riemannRelation₂ : ∃ s : (SymplecticIndex g → Fin 2) → ℤ, ∀ a b c d y : SymplecticIntVec g, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ m : SymplecticIndex g → Fin 2, ζ (4 * h ^ 2 * s m + 2 * h * sp y (hf m)) *
      (u (a + y + h • hf m) * u (b + y + h • hf m) * u (c + y + h • hf m) * u (d + y + h • hf m))
def NullNonzeroInEachClass {F : Type} [CommRing F] (h : ℤ) (u : SymplecticIntVec g → F) : Prop := ∀ a, ∃ m : SymplecticIntVec g, u (a + h • m) ≠ 0
def Prim {F : Type} [CommRing F] (l : ℤ) (ζ : ℤ → F) : Prop := ∀ n : ℤ, ζ (32 * l * n) = 1 → l ∣ n
def zC (h : ℕ) (n : ℤ) : ℂ := ex (n / (8 * h ^ 2))
def uC (h : ℕ) (τ : Pt g) (a : SymplecticIntVec g) : ℂ := th τ fun i => (a i : ℚ) / (2 * h)
def SiegelNullsSystem : Prop := ∀ g (h : ℕ), 0 < h → ∀ τ ∈ siegel g, Sys h (zC h) (uC h τ) ∧ NullNonzeroInEachClass h (uC h τ)

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
def Top (v : Valuation F Γ) (h : ℤ) (u : SymplecticIntVec g → F) (a : SymplecticIntVec g) : Prop := ∀ m : SymplecticIntVec g, v (u (a + h • m)) ≤ v (u a)
def Good (v : Valuation F Γ) (l : ℤ) (u : SymplecticIntVec g → F) : Prop :=
  ∀ c : SymplecticIntVec g, v (u (l • c)) ≤ 1 ∧ ∃ m : SymplecticIntVec g, v (u (l • c + (2 * l) • m)) = 1
def Inert (v : Valuation F Γ) (σ : F ≃+* F) : Prop :=
  (∀ a, v (σ a) = v a) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
end

end SiegelZilberPink.SiegelHeightBound
