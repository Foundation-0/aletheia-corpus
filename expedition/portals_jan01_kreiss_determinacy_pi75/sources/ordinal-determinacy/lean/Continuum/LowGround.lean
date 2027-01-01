import Continuum.LowTwoWidths
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}

theorem one_ground (high : Bool) : ∃ ℓ ℓ₁ : Language, ∀ V U α β δ φ ψ K G P R H Q T ε F,
    Long.Pair91 high V U α β δ φ ψ K G P R H Q T →
    Reflection.MMPlusPlus V α → Weak.Universal (Berkeley.N V).carrier →
    Cut V K (extension K H) ε → Long.targetWidth high β δ < ε →
    let M := extension K H
    let I := (Long.targetWidth high β δ).toZFSet
    let A := Low.conditions M I ε.toZFSet
    let Y := Star.hereditary (extension M F) I
    Forcing.Generic M A (reverse A) F →
    Describes ℓ Y (Long.bare (rankIn (Berkeley.N V).carrier ε)) ∧
    Describes ℓ₁ Y (Long.bare (rankIn K ε)) ∧
    Algebras.Recovered V K M := by
  obtain ⟨ℓ,j⟩ := one_auxiliary
  obtain ⟨ξ,e⟩ := names_rank
  obtain ⟨o,b⟩ := width_formulas high
  obtain ⟨ℓ₁,u⟩ := languageK ℓ ξ o
  refine ⟨ℓ,ℓ₁,?_⟩
  intro V U α β δ φ ψ K G P R H Q T ε F p m t c l M I A Y f
  have h := j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m t c l f
  obtain ⟨⟨_,v⟩,r,a⟩ := collection p m t c l f h
  exact ⟨h,describeK v ((row_gap p).trans l) r e (width_named p v.win c l b) u,a⟩

end
end CanonicalContinuum.Low
