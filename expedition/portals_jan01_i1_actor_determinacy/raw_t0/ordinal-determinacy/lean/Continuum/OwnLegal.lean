import Continuum.OwnMoves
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

theorem first_wins (m : ModelsZF M) (h : playZ x₁ ∈ payoff M K X)
    (r : ∀ n, turn n = .second → Good x₁ n) : Increasing x₁ ∧ playZ (own x₁) ∈ X := by
  rcases (mem_sep.mp h).2 with ⟨i,a,b,e,_⟩|⟨w,G,l,p⟩
  · obtain ⟨n,rfl⟩ := omegaZ_cases a
    exact absurd ((sound_iff n).mpr (r _ ((right_iff m _).mp b))) e
  exact ⟨legal_iff.mp w,(part_iff m).mp p ▸ l⟩

theorem second_loses (m : ModelsZF M) (h : playZ x₁ ∈ M) (v : playZ (own x₁) ∈ X)
    (g : ∀ n, turn n = .first → Good x₁ n) : playZ x₁ ∈ payoff M K X := by
  classical
  refine mem_sep.mpr ⟨all_sequences x₁ h,?_⟩
  by_cases a : ∃ n, ¬ Good x₁ n
  · have r : turn (Nat.find a) = .second := by
      cases l : turn (Nat.find a) with
      | second => rfl
      | first => exact absurd (g _ l) (Nat.find_spec a)
    refine .inl ⟨_,natZ_in_omega _,(right_iff m _).mpr r,
      fun t => Nat.find_spec a ((sound_iff _).mp t),?_⟩
    intro i l
    obtain ⟨n,b,rfl⟩ := natZ_cases l
    exact (sound_iff n).mpr (not_not.mp (Nat.find_min a b))
  have k : Increasing x₁ := fun i j u => not_not.mp (fun t => a ⟨j,t⟩) i u
  exact .inr ⟨legal_iff.mpr k,_,v,(part_iff m).mpr rfl⟩

theorem listed (a : Follows .first (enumerator x₂) x₁) : own x₁ = x₂ := by
  funext i
  change x₁ (2*i) = _
  rw [scripted a (2*i) (player_turn .first i)]
  congr 1
  omega

def MeetsClubs (M X : Z) (κ : UniversalDet.Ord) :=
  ∀ C, Omega.Club M κ C → ∃ x : Play (Letter κ.toZFSet),
    playZ x ∈ M ∧ playZ x ∈ X ∧ Increasing x ∧ ∀ i, (x i).val ∈ C

theorem regular_no_second (m : ModelsZFC M) (b : Omega.Big M κ) (a : MeetsClubs M X κ) :
    ¬ Wins M Λ (payoff M Λ X) .second := by
  rintro ⟨s,hs,w⟩
  obtain ⟨C,c,g⟩ := response m b hs
  obtain ⟨x,hx,v,inc,p⟩ := a _ c
  let y := against (enumerator x) s
  have u : playZ y ∈ M := Match.internal m.1 b.card.1 (enum_mem m.1 b.card.1 x hx) hs
  have i : Follows .first (enumerator x) y := against_first _ _
  have j : Follows .second s y := against_second _ _
  apply w y u j
  apply second_loses m.1 u (by rw [listed i]; exact v)
  intro n t
  unfold Obstruction.Good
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
end CanonicalContinuum.OwnMoves
