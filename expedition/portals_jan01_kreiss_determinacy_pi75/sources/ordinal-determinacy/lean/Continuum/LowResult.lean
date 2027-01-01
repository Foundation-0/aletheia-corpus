import Continuum.LowComparison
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

/-- One pair of class definitions and one ordinary game formula per width,
chosen before the exterior, the reflecting cut and both generic filters. -/
theorem note161 (high : Bool) : ∃ ℓ ℓ₁ : Language, ∃ game : Form (Fin 2),
    ∀ V U α β δ φ ψ K G P R H Q T ε F,
    Long.Pair91 high V U α β δ φ ψ K G P R H Q T →
    Reflection.MMPlusPlus V α → Weak.Universal (Berkeley.N V).carrier →
    Cut V K (extension K H) ε → Long.targetWidth high β δ < ε →
    let M := extension K H
    let γ := Long.targetWidth high β δ
    let A := Low.conditions M γ.toZFSet ε.toZFSet
    let Y := Star.hereditary (extension M F) γ.toZFSet
    Forcing.Generic M A (reverse A) F →
    Describes ℓ Y (Long.bare (rankIn (Berkeley.N V).carrier ε)) ∧
    Describes ℓ₁ Y (Long.bare (rankIn K ε)) ∧
    Selected Y M game ∧ Comparison161 Y (extension M F) M K γ ε := by
  obtain ⟨ℓ,ℓ₁,d⟩ := one_ground high
  obtain ⟨q,u⟩ := single ℓ₁
  refine ⟨ℓ,ℓ₁,q,?_⟩
  intro V U α β δ φ ψ K G P R H Q T ε F p m t c l M γ A Y f
  obtain ⟨a,h,r⟩ := d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m t c l f
  have b := p.comparison.right
  have w := ready_at p p.longLists c.inner.1 l
  have s := u w b.count f c.restored.2 b.prefixData r.ground c.inner h
  refine ⟨a,h,s,compared p c l f h r ?_⟩
  obtain ⟨_,_,_,_,_,_,_,z⟩ := s
  exact z

end
end CanonicalContinuum.Low
