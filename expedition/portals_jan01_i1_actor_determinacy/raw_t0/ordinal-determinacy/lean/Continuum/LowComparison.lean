import Continuum.LowGround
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

structure Comparison161 (H V M K : Z) (γ ε : UniversalDet.Ord) : Prop where
  height : Next V γ ε
  ordinals : ∀ η : UniversalDet.Ord, η.toZFSet ∈ H ↔ η < ε
  games : ∀ η < ε, View H V η.toZFSet
  verdicts : ∀ η < ε, ∀ A ∈ M,
    (∀ i, Wins H η.toZFSet A i ↔ Wins M η.toZFSet A i) ∧
    (WinnerIn H η.toZFSet A ↔ WinnerIn M η.toZFSet A) ∧
    (¬ WinnerIn H η.toZFSet A ↔ ¬ WinnerIn M η.toZFSet A) ∧
    ¬ (Wins H η.toZFSet A .first ∧ Wins H η.toZFSet A .second)
  payoffs : ∀ η < ε, ∀ A,
    (Defined H η.toZFSet A ↔ IsPayoff V η.toZFSet A ∧ OD V A) ∧
    (IsPayoff V η.toZFSet A ∧ OD V A ↔ IsPayoff M η.toZFSet A ∧ OD M A) ∧
    (IsPayoff M η.toZFSet A ∧ OD M A ↔ IsPayoff K η.toZFSet A ∧ OD K A) ∧
    (IsPayoff K η.toZFSet A ∧ OD K A ↔
      IsPayoff (rankIn K ε) η.toZFSet A ∧ OD (rankIn K ε) A)
  test : Scheme H ↔ UniversalOD M
  exact : Scheme H ↔ Psi K

include pair₀ in
theorem compared {ℓ : Language} (c : Cut V K XX ε) (l : RR < ε)
    (f : Forcing.Generic XX PC (reverse PC) F)
    (h : Describes ℓ OH (Long.bare (rankIn K ε))) (r : Algebras.Recovered V K XX)
    (s : Scheme OH ↔ UniversalOD XX) : Comparison161 OH OV XX K RR ε := by
  have p := pair₀
  have b := p.comparison.right
  have d := c.restored.2
  have z := High.strong b.zfc d
  have w := ready_at p p.longLists c.inner.1 l
  exact ⟨(successor w b.zfc b.count f (High.big b.zfc.1 d) z).1,(opened p c l f).ord,
    fun _ i => view w f z i,fun _ i _ j => little_wins w b.zfc b.count f z i j,
    fun _ i _ => classes w b.count f d b.prefixData r.ground c.inner
      (Algebras.class_of_description h) i,s,s.trans r.test⟩

end
end CanonicalContinuum.Low
