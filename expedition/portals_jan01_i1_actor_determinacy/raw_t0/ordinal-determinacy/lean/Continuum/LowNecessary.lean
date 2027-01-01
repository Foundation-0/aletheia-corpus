import Continuum.LowDefinitions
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

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
variable (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
variable (gen : Forcing.Generic M (conditions M γ.toZFSet ε.toZFSet) (reverse (conditions M γ.toZFSet ε.toZFSet)) G)
include w m cnt gen
theorem little_wins (r : PowerBound M ε) (l : α < ε) (k : A ∈ M) :
    (∀ i, Wins HH A₀ A i ↔ Wins M A₀ A i) ∧
    (WinnerIn HH A₀ A ↔ WinnerIn M A₀ A) ∧
    (¬ WinnerIn HH A₀ A ↔ ¬ WinnerIn M A₀ A) ∧
    ¬ (Wins HH A₀ A .first ∧ Wins HH A₀ A .second) := by
  have x := low m.1 w.height l
  have t := view w gen r l
  have v := shared w m cnt gen
  have y (i : Seat) := t.wins.trans (v.wins _ x _ k i)
  exact ⟨y,outcomes m.1 x y⟩

theorem down (r : PowerBound M ε) (l : α < ε) (d : Defined HH A₀ A) :
    IsPayoff M A₀ A ∧ OD M A := by
  have t := view w gen r l
  have v := transfer w m cnt gen
  obtain ⟨a,b⟩ := t.up (hclass t.model (v.shared.ground w.row)) d
  obtain ⟨p,k⟩ := pay_down m.1 v.shared v.down (low m.1 w.height l) a (od_iff.mp b)
  exact ⟨p,od_iff.mpr k⟩

theorem necessary (o : Omega.Big M ε) (r : PowerBound M ε) (u : UniversalOD M) :
    Scheme HH := by
  have v := shared w m cnt gen
  have h := (successor w m cnt gen o r).1
  intro α a z A d
  have l := (ordinal_iff v.model.1 (v.ground w.row) w.infinite.le h).mp a
  obtain ⟨p,k⟩ := down w m cnt gen r l d
  exact (little_wins w m cnt gen r l p.1).2.1.mpr (u α (low m.1 w.height l) z A p k)

end
end CanonicalContinuum.Low
