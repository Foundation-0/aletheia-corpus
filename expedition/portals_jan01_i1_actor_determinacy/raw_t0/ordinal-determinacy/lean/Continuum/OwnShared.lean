import Continuum.OwnCommon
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

theorem shared_count (s : Shared B C) (k : Λ ∈ B) :
    Omega.CofOmega C κ ↔ Omega.CofOmega B κ := by
  constructor
  · rintro ⟨l,F,a,h,w⟩
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp h
    exact ⟨l,_,s.plays _ k x a,h,w⟩
  rintro ⟨l,F,a,h,w⟩
  exact ⟨l,_,s.ground a,h,w⟩

theorem shared_scores (m : ModelsZF B) (n : ModelsZF C) :
    Scores B w₀ o₀ K X (playZ x₁) ↔ Scores C w₀ o₀ K X (playZ x₁) := by
  unfold Scores Forfeit
  apply or_congr
  · apply exists_congr; intro i
    apply and_congr_right; intro h
    obtain ⟨l,rfl⟩ := omegaZ_cases h
    rw [right_iff m,right_iff n]
  exact and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => (part_iff m).trans (part_iff n).symm

theorem shared_payoff (m : ModelsZF B) (s : Shared B C) (k : K ∈ B) (a : HOD C = HOD B) :
    old C K = old B K ∧ payoff C K (old C K) = payoff B K (old B K) := by
  have e : sequences C K = sequences B K := by
    ext z
    constructor
    · intro t
      obtain ⟨x,h,rfl⟩ := as_play t
      exact all_sequences _ (s.plays _ k x h)
    intro t
    obtain ⟨x,h,rfl⟩ := as_play t
    exact all_sequences _ (s.ground h)
  have j : old C K = old B K := by rw [old,old,e,a]
  refine ⟨j,?_⟩
  rw [payoff,payoff,j,e]
  ext z
  rw [mem_sep,mem_sep]
  apply and_congr_right
  intro t
  obtain ⟨_,_,rfl⟩ := as_play t
  exact shared_scores s.model.1 m

theorem shared_club (m : ModelsZFC B) (u : UniversalOD B) (s : Shared B C)
    (a : HOD C = HOD B) (k : Λ ∈ B) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega B κ) :
    ∃ D, Omega.Club B κ D ∧ Omega.Club C κ D ∧ Avoids B D ∧ Avoids C D := by
  obtain ⟨D,d,v⟩ := avoids m u k l r
  refine ⟨D,d,(Omega.closed_iff (s.ground d.mem)).mp ((Omega.closed_iff d.mem).mpr d),v,?_⟩
  rwa [Avoids,a]

end
end CanonicalContinuum.OwnMoves
