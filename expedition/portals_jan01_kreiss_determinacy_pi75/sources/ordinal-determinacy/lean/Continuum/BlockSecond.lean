import Continuum.DetectPlay
namespace CanonicalContinuum.Obstruction
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

open CanonicalContinuum.Stationary hiding turn
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet
open CanonicalContinuum.Definition
variable {Ξ : Z → Prop}
open CanonicalContinuum.Validation UniversalDet.Companion
open UniversalDet.Search.Code.Small
variable {σ₁ σ₂ : Strategy (Letter K)} {U₁ : Z}

open UniversalDet.ClubGame
variable {x₁ x₂ : Play (Letter K)}


variable {s₁ : Strategy (Letter κ.toZFSet)} {seat : Seat}

theorem response (m : ModelsZFC V) (b : Omega.Big V κ) (u : strategyZ s₁ ∈ V) :
    ∃ C, Omega.Club V κ C ∧ ∀ t ∈ C, Supremum.Preserves s₁ t := by
  obtain ⟨C,h,g⟩ := Response.club m b.card b.uncountable b.reg s₁ u
  refine ⟨C,h,fun t i => ?_⟩
  obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (h.sub i)
  exact g α l i

theorem shield (f : Follows seat σ₁ x₁) (p : Supremum.Preserves σ₁ z) {n : ℕ}
    (u : ∀ i < n, turn i ≠ seat → (x₁ i).val ∈ z) :
    ∀ i < n, (x₁ i).val ∈ z := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro h
    by_cases a : turn i = seat
    · rw [f i a]
      apply p
      intro x v
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp v
      exact ih _ j.isLt (j.isLt.trans h)
    exact u i h a

theorem scripted (f : Follows seat (enumerator x₂) x₁) (n : ℕ) (t : turn n = seat) :
    x₁ n = x₂ (n/2) := by
  rw [f _ t,enumerator,Search.prefix_length]

theorem Pool.no_second (d : Pool V J μ) (b : Omega.Big V κ) (l : μ < κ) :
    ¬ Wins V Λ (game V J Λ) .second := by
  rintro ⟨s,hs,w⟩
  obtain ⟨C,c,g⟩ := response d.model b hs
  obtain ⟨x,hx,inc,p⟩ := d.sequence b l c.mem ((Omega.closed_iff c.mem).mpr c)
  have a := enum_mem d.model.1 b.card.1 x (core_iff.mp hx).1
  let y := against (enumerator x) s
  have u : playZ y ∈ V := Match.internal d.model.1 b.card.1 a hs
  have i : Follows .first (enumerator x) y := against_first _ _
  have j : Follows .second s y := against_second _ _
  apply w y u j
  apply if_first_good d.model.1 u _ hx
  · refine ⟨fun n => 2*n,fun i j l => by dsimp; omega,fun n => ?_⟩
    rw [scripted i (2*n) (player_turn .first n)]
    congr 1
    omega
  intro n t
  unfold Good
  rw [scripted i _ t]
  apply shield j (g _ (p _))
  intro k l h
  have r : turn k = .first := by cases e : turn k; rfl; exact absurd e h
  rw [scripted i _ r]
  apply inc
  have z := turn_index t
  simp only [playerIndex] at z
  omega

end
end CanonicalContinuum.Obstruction
