import Continuum.OwnEvasion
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
variable {f g : ℕ → ℕ} {c : Play (Letter K)} {c₁ : Play (Letter κ.toZFSet)}

/-- The reply after the nth prescribed move lies strictly inside its interval. -/
structure Placed (M K X : Z) (c : Play (Letter K)) (f : ℕ → ℕ) (x : Play (Letter K)) : Prop where
  inside : playZ x ∈ M
  hit : playZ x ∈ X
  grows : Increasing x
  start : (x 0).val ∈ (c 0).val
  above : ∀ n, (c (f n)).val ∈ (x (n+1)).val
  below : ∀ n, (x (n+1)).val ∈ (c (f n + 1)).val

def followsInput (σ : Strategy (Letter K)) (c : Play (Letter K)) (f : ℕ → ℕ) :=
  against σ (enumerator (c ∘ f))

theorem supplied (σ : Strategy (Letter K)) (c : Play (Letter K)) (f : ℕ → ℕ) (n : ℕ) :
    followsInput σ c f (2*n+1) = c (f n) := by
  rw [followsInput,scripted (against_second σ (enumerator (c ∘ f))) (2*n+1) (player_turn .second n)]
  simp only [Function.comp_apply]
  rw [show (2*n+1)/2 = n by omega]

theorem prescribed_good (p : Bounds M K Y .first c) (a : strategyZ σ₁ ∈ Y)
    (h : playZ (followsInput σ₁ c f) ∈ M) (r : StrictMono f)
    (j : turn n = .second) : Good (followsInput σ₁ c f) n := by
  let x := followsInput σ₁ c f
  have u : Follows .first σ₁ x := against_first _ _
  have v : Follows .second (enumerator (c ∘ f)) x := against_second _ _
  have e := turn_index j
  simp only [playerIndex] at e
  have l : n/2 ≤ f (n/2) := r.id_le _
  intro i t
  change (x i).val ∈ (x n).val
  rw [scripted v _ j,Function.comp_apply]
  cases q : turn i with
  | second =>
    rw [scripted v _ q,Function.comp_apply]
    apply p.increasing
    apply r
    have z := turn_index q
    simp only [playerIndex] at z
    omega
  | first =>
    apply p.reply a h u q (by omega)
    intro y b w
    have d : turn y = .second := by cases t : turn y; exact absurd t w; rfl
    refine ⟨_,r (show y/2 < n/2 by omega),scripted v _ d⟩

theorem response_bound (p : Bounds M K Y .first c) (a : strategyZ σ₁ ∈ Y)
    (h : playZ (followsInput σ₁ c f) ∈ M) (r : StrictMono f) (n : ℕ) :
    (followsInput σ₁ c f (2*(n+1))).val ∈ (c (f n + 1)).val := by
  have u : Follows .first σ₁ (followsInput σ₁ c f) := against_first _ _
  have l : n ≤ f n := r.id_le _
  apply p.reply (n := 2*(n+1)) a h u (player_turn .first (n+1)) (by omega)
  intro y b w
  have d : turn y = .second := by cases t : turn y; exact absurd t w; rfl
  have v : Follows .second (enumerator (c ∘ f)) (followsInput σ₁ c f) := against_second _ _
  exact ⟨_,Nat.lt_succ_of_le (r.monotone (show y/2 ≤ n by omega)),scripted v _ d⟩

end
end CanonicalContinuum.OwnMoves
