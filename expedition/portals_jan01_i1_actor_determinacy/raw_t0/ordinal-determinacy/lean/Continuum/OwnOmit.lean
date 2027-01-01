import Continuum.OwnShelter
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

theorem no_second (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (a : MeetsClubs M X κ) :
    ¬ Wins M Λ (payoff M Λ X) .second := by
  rintro ⟨σ,h,w⟩
  obtain ⟨C,c,g⟩ := (single m k l h).shelters ((uncountable_iff m.1 k l).mpr r) .second
  obtain ⟨x,u,p,v,b⟩ := a _ c
  exact beats (σ₁ := σ) m.1 k u (g.bounds v b) p (mem_singleton.mpr rfl) ⟨h,w⟩

theorem first_club (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (a : MeetsClubs M X κ)
    (w : WinnerIn M Λ (payoff M Λ X)) :
    ∃ σ, WinsWith M Λ X .first σ ∧ ∃ D, Omega.Club M κ D ∧
      ∀ z ∈ D, Limit.NoLast z ∧ ∃ C, Omega.Club M κ C ∧ Omega.Unbounded z C ∧
        ∀ c : Play (Letter Λ), Increasing c → (∀ i, (c i).val ∈ C) →
          Bounds M Λ {strategyZ σ} .first c := by
  have u : Wins M Λ (payoff M Λ X) .first := w.resolve_right (no_second m k l r a)
  obtain ⟨σ,h,p⟩ := u
  have b := (uncountable_iff m.1 k l).mpr r
  obtain ⟨C,c,t⟩ := (single m k l h).shelters b .first
  obtain ⟨D,d,g⟩ := limit_points m k b c
  exact ⟨σ,⟨h,p⟩,D,d,fun z i => ⟨(g z i).1,C,c,(g z i).2,fun _ j v => t.bounds j v⟩⟩

theorem omits (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (u : UniversalOD M) (a : OD M X)
    (d : ModelsZF D) (p : X ⊆ D) (h : A ∈ M) (b : A ⊆ omegaZ) (t : A ∉ D) :
    ∃ C, Omega.Club M κ C ∧ ∀ x : Play (Letter Λ), playZ x ∈ M →
      playZ x ∈ X → Increasing x → ¬ ∀ i, (x i).val ∈ C := by
  have v := defined m.1 k a
  have w := u _ k l.pos _ v.1 v.2
  by_contra g
  have f : MeetsClubs M X κ := by
    intro C c
    by_contra j
    exact g ⟨C,c,fun x i e z y => j ⟨x,i,e,z,y⟩⟩
  exact missing m k l d p h b t (w.resolve_right (no_second m k l r f))

end
end CanonicalContinuum.OwnMoves
