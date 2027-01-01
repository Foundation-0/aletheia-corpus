import Continuum.LowResult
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
def CollapseAt (M : Z) (γ ε : UniversalDet.Ord) (F : Z) :=
  let A := Low.conditions M γ.toZFSet ε.toZFSet
  Forcing.Generic M A (reverse A) F

theorem filters (c : Cut V K XX ε) (l : RR < ε) : ∃ F, CollapseAt XX RR ε F := by
  have w := ready_at pair₀ pair₀.longLists c.inner.1 l
  obtain ⟨F,f,_⟩ := (base w).through pair₀.comparison.right.count (top w).1
  exact ⟨F,f⟩

theorem low_scheme (m : Reflection.MMPlusPlus V α) (t : Weak.Universal JV)
    (c : Cut V K XX ε) (l : RR < ε) (f : CollapseAt XX RR ε F) :
    Scheme OH ↔ UniversalOD XX := by
  obtain ⟨_,_,_,e⟩ := note161 high
  exact (e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pair₀ m t c l f).2.2.2.test

theorem some_all (m : Reflection.MMPlusPlus V α) (t : Weak.Universal JV)
    (c : Cut V K XX ε) (l : RR < ε) :
    (UniversalOD XX ↔ ∃ F, CollapseAt XX RR ε F ∧
      Scheme (Star.hereditary (extension XX F) (Ordinal.toZFSet RR))) ∧
    (UniversalOD XX ↔ ∀ F, CollapseAt XX RR ε F →
      Scheme (Star.hereditary (extension XX F) (Ordinal.toZFSet RR))) := by
  obtain ⟨F,f⟩ := filters pair₀ c l
  exact ⟨⟨fun h => ⟨_,f,(low_scheme pair₀ m t c l f).mpr h⟩,
      fun ⟨_,k,s⟩ => (low_scheme pair₀ m t c l k).mp s⟩,
    ⟨fun h _ k => (low_scheme pair₀ m t c l k).mpr h,
      fun h => (low_scheme pair₀ m t c l f).mp (h F f)⟩⟩

theorem arbitrarily_high (m : Reflection.MMPlusPlus V α) (t : Weak.Universal JV)
    (s : Reuse.Supply V) (a : Δ ∈ XX) :
    ∃ ε > η, Cut V K XX ε ∧ RR < ε ∧
      (∃ F, CollapseAt XX RR ε F) ∧
      (UniversalOD XX ↔ ∀ F, CollapseAt XX RR ε F →
        Scheme (Star.hereditary (extension XX F) (Ordinal.toZFSet RR))) := by
  obtain ⟨ε,j,c,w⟩ := usable pair₀ s a
  exact ⟨ε,j,c,w.below,filters pair₀ c w.below,(some_all pair₀ m t c w.below).2⟩

end
end CanonicalContinuum.Low
