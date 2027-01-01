import Continuum.OwnCompare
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

theorem pair_codes (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (w : WinsWith M Λ X .first s₁) :
    ∃ c : Play (Letter Λ), playZ c ∈ M ∧ Increasing c ∧
      ∀ A ∈ M, A ⊆ omegaZ → ∃ x y,
        Placed M Λ X c (lane A true) x ∧ Placed M Λ X c (lane A false) y ∧
        comparison (playZ x) (playZ y) = A := by
  have d := single m k l w.1
  obtain ⟨c,h,p⟩ := d.run_inside .first
  refine ⟨_,h,p.increasing,?_⟩
  intro A i a
  have g (b : Bool) := place m.1 k w p (mem_singleton.mpr rfl)
    (lane_strict A b) (lane_mem m.1 k h i b)
  exact ⟨_,_,g true,g false,exact_comparison d.ordinal p.increasing a (g true) (g false)⟩

theorem missing (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (d : ModelsZF D) (p : X ⊆ D) (h : A ∈ M) (a : A ⊆ omegaZ) (r : A ∉ D) :
    ¬ Wins M Λ (payoff M Λ X) .first := by
  rintro ⟨σ,u,v⟩
  obtain ⟨_,_,_,t⟩ := pair_codes m k l (show WinsWith M Λ X .first σ from ⟨u,v⟩)
  obtain ⟨_,_,j,e,f⟩ := t A h a
  exact r (f ▸ comparison_in d (p j.hit) (p e.hit))

theorem hod_second (m : ModelsZFC M) (u₀ : UniversalOD M) (k : Λ ∈ M)
    (l : Order.IsSuccLimit κ) :
    ¬ Wins M Λ (payoff M Λ (old M Λ)) .first ∧
    Wins M Λ (payoff M Λ (old M Λ)) .second ∧
    ∀ σ, WinsWith M Λ (old M Λ) .second σ → ∀ Y, Family M Λ Y → OD M Y → strategyZ σ ∉ Y := by
  obtain ⟨_,i,b,z⟩ := TailGame.universal m.1 u₀
  have f := missing (X := old M Λ) m k l (Parameters.hod_zf m.1)
    (fun _ a => (mem_sep.mp a).2.1) i b z
  have r := old_game m.1 k
  exact ⟨f,(u₀ _ k l.pos _ r.1 r.2).resolve_left f,fun _ w _ d h => evades d h w⟩

end
end CanonicalContinuum.OwnMoves
