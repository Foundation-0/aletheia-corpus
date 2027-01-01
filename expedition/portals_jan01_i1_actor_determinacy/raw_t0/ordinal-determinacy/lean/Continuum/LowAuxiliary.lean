import Continuum.LowLanguageJ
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
open UniversalDet.Successor UniversalDet.Search.Code.Small
local notation "BoxP" => prod P Q
local notation "BoxR" => pairOrder P R Q (prod P Q)
open UniversalDet.Foundations
open CanonicalContinuum.Positions
variable {ρ : UniversalDet.Ord}
local notation "I₀" => ρ.toZFSet
local notation "Y₀" => η.toZFSet
variable {high : Bool} {φ ψ : Form (Fin 1)} {χ : Form (Fin 2)}
local notation "WW" => Long.targetWidth high α β
local notation "RR" => Long.targetWidth high β δ
local notation "XX" => extension K H
local notation "PC" => Low.conditions (extension K H) (Ordinal.toZFSet RR) E₀
variable (pair₀ : Long.Pair91 high V U α β δ φ ψ K G P R H Q T)
local notation "OV" => extension XX F
local notation "OH" => Star.hereditary OV (Ordinal.toZFSet RR)
local notation "MD" => rankIn XX ε
open CanonicalContinuum.Algebras
local notation "JV" => Expanded.carrier (Berkeley.N V)
local notation "JD" => rankIn JV ε
variable {ξ θ : Form (Fin 2)} {ℓ ℓ₀ : Language}
include pair₀
theorem agreement (e : E₀ ∈ K) (l : RR < ε) (f : Forcing.Generic XX PC (reverse PC) F) :
    Canonical.Identity XX OV := by
  have p := pair₀
  have b := p.comparison.right
  have w := ready_at p p.longLists e l
  exact Canonical.identity_of_agreement (Canonical.closed b.zfc b.count b.large
    (base w) (top w) (literal w) f)

theorem terminal (u : Weak.Universal JV) : Terminal V K XX WW :=
  ⟨pair₀.count,pair₀.large,pair₀.exactGround,pair₀.before,pair₀.comparison.right,u⟩

theorem auxiliary (mm : Reflection.MMPlusPlus V α) (t : Weak.Universal JV)
    (c : Cut V K XX ε) (l : RR < ε) (f : Forcing.Generic XX PC (reverse PC) F)
    (r : Reader χ) (g : ClubReader ξ) (j : LanguageJ χ ξ ℓ) :
    Describes ℓ OH (Long.bare JD) := by
  have p := pair₀
  obtain ⟨θ,o⟩ := Reflection.note92
  have z := (o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p mm).2.1
  exact describeJ (opened p c l f) (agreement p c.inner.1 l f) g (recognized p mm c l f r)
    z (fun _ i => family_in p c (cut_ord i)) (terminal p t).same c.restored.1 j

omit pair₀ in
theorem one_auxiliary : ∃ ℓ : Language, ∀ high V U α β δ φ ψ K G P R H Q T ε F,
    Long.Pair91 high V U α β δ φ ψ K G P R H Q T →
    Reflection.MMPlusPlus V α → Weak.Universal (Berkeley.N V).carrier →
    Cut V K (extension K H) ε → Long.targetWidth high β δ < ε →
    let M := extension K H
    let I := (Long.targetWidth high β δ).toZFSet
    let A := Low.conditions M I ε.toZFSet
    Forcing.Generic M A (reverse A) F →
    Describes ℓ (Star.hereditary (extension M F) I)
      (Long.bare (rankIn (Berkeley.N V).carrier ε)) := by
  obtain ⟨χ,r⟩ := one_reader
  obtain ⟨ξ,g⟩ := club_reader
  obtain ⟨ℓ,j⟩ := languageJ χ ξ
  exact ⟨ℓ,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m t c l f => auxiliary p m t c l f r g j⟩

end
end CanonicalContinuum.Low
