import Continuum.OwnShared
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

/-- All-limit conclusion and the additional club conclusions at uncountable
cofinality. These statements do not posit any uniform selection of witnesses. -/
structure Result (M : Z) (κ : UniversalDet.Ord) : Prop where
  game : IsPayoff M κ.toZFSet (payoff M κ.toZFSet (old M κ.toZFSet))
  od : OD M (payoff M κ.toZFSet (old M κ.toZFSet))
  first : ¬ Wins M κ.toZFSet (payoff M κ.toZFSet (old M κ.toZFSet)) .first
  second : Wins M κ.toZFSet (payoff M κ.toZFSet (old M κ.toZFSet)) .second
  strategies : ∀ σ, WinsWith M κ.toZFSet (old M κ.toZFSet) .second σ →
    ∀ T, OD M T → SmallAt M κ.toZFSet T → ∀ t ∈ T, ¬ Def M (Params {t}) (strategyZ σ)
  exists_club : ¬ Omega.CofOmega M κ → ∃ C, Omega.Club M κ C ∧ Avoids M C
  clubs : ¬ Omega.CofOmega M κ → ∀ C, Omega.Club M κ C → Avoids M C →
    ∀ T, OD M T → SmallAt M κ.toZFSet T → C ∉ T ∧ ∀ t ∈ T, ¬ Def M (Params {t}) C

theorem result (m : ModelsZFC M) (u : UniversalOD M) (k : Λ ∈ M)
    (l : Order.IsSuccLimit κ) : Result M κ := by
  have g := old_game m.1 k
  have h := hod_second m u k l
  exact ⟨g.1,g.2,h.1,h.2.1,fun _ w _ a s _ => avoids_parameters m k l w a s,
    avoids m u k l,fun r _ c d _ a s => ⟨avoids_families m k l r c d a s,
      fun _ => avoids_definitions m k l r c d a s⟩⟩

theorem pair318 (h : Canonical.MatchPair B C) (k : Λ ∈ B) (l : Order.IsSuccLimit κ) :
    (Omega.CofOmega C κ ↔ Omega.CofOmega B κ) ∧ old C Λ = old B Λ ∧
    payoff C Λ (old C Λ) = payoff B Λ (old B Λ) ∧ Result B κ ∧ Result C κ ∧
    (¬ Omega.CofOmega B κ → ∃ D, Omega.Club B κ D ∧ Omega.Club C κ D ∧
      Avoids B D ∧ Avoids C D) := by
  have q := h.comparison
  have m := q.transfer.model
  have s := q.shared
  have p := shared_payoff m.1 s k q.hod
  have u := q.determined.mp h.determined
  exact ⟨shared_count s k,p.1,p.2,result m u k l,result s.model h.determined (s.ground k) l,
    shared_club m u s q.hod k l⟩

theorem objective {extra : Z → Prop} (h : Canonical.Long extra B) :
    ∃ C, Canonical.MatchPair B C ∧ ∀ κ : UniversalDet.Ord, κ.toZFSet ∈ B →
      Order.IsSuccLimit κ → Result B κ ∧ Result C κ ∧
        (¬ Omega.CofOmega B κ → ∃ D, Omega.Club B κ D ∧ Omega.Club C κ D ∧
          Avoids B D ∧ Avoids C D) := by
  obtain ⟨C,v⟩ := Canonical.different_continua h
  exact ⟨C,v,fun _ k l => (pair318 v k l).2.2.2⟩

end
end CanonicalContinuum.OwnMoves
