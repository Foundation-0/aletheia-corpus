import Continuum.OwnSequence
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

def WinsWith (M K X : Z) (seat : Seat) (σ : Strategy (Letter K)) :=
  strategyZ σ ∈ M ∧ ∀ x : Play (Letter K), playZ x ∈ M →
    Follows seat σ x → Outcome seat (payoff M K X) (playZ x)

theorem beats (m : ModelsZF M) (k : K ∈ M) (a : playZ x₁ ∈ M)
    (p : Bounds M K Y .second x₁) (h : playZ x₁ ∈ X)
    (v : strategyZ σ₁ ∈ Y) : ¬ WinsWith M K X .second σ₁ := by
  rintro ⟨b,w⟩
  let y := against (enumerator x₁) σ₁
  have u : playZ y ∈ M := Match.internal m k (enum_mem m k _ a) b
  have i : Follows .first (enumerator x₁) y := against_first _ _
  have j : Follows .second σ₁ y := against_second _ _
  apply w y u j
  apply second_loses m u (by rw [listed i]; exact h)
  intro n t
  unfold Obstruction.Good
  rw [scripted i _ t]
  intro l r
  have z := turn_index t
  simp only [playerIndex] at z
  cases s : turn l with
  | first =>
    rw [scripted i _ s]
    apply p.increasing
    have e := turn_index s
    simp only [playerIndex] at e
    omega
  | second =>
    apply p.reply v u j s (by omega)
    intro q f c
    have e : turn q = .first := by cases b : turn q; rfl; exact absurd b c
    exact ⟨q/2,by omega,scripted i _ e⟩

theorem evades (d : Family M Λ Y) (a : OD M Y) (w : WinsWith M Λ (old M Λ) .second s₁) :
    strategyZ s₁ ∉ Y := by
  obtain ⟨x,b,p⟩ := d.run_hod a .second
  intro v
  exact beats d.model.1 d.alphabet (HOD.od b).1 p
    ((old_iff d.model.1).mpr ⟨b,p.increasing⟩) v w

theorem not_od (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (w : WinsWith M Λ (old M Λ) .second s₁) : ¬ OD M (strategyZ s₁) := by
  intro a
  have h : Def M IsOrdinal {strategyZ s₁} :=
    Parameters.adjoin m.1 (od_iff.mp a) (Def.empty m.1)
  exact evades (single m k l w.1) (od_iff.mpr h) w (mem_singleton.mpr rfl)

end
end CanonicalContinuum.OwnMoves
