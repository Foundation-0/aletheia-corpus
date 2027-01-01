import Continuum.BranchApart
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ

theorem pair_info (o : K.IsOrdinal) (h : Increasing c) (a : A ⊆ omegaZ)
    (b : B ⊆ omegaZ) (e : A ≠ B)
    (x : Placed M K X c (path R A) x₁) (y : Placed M K X c (path R B) x₂) :
    Reads R (playZ x₁) (playZ x₂) ∧ Apart x₁ x₂ ∧ x₁ ≠ x₂ := by
  have z : Reads R (playZ x₁) (playZ x₂) ∧ Apart x₁ x₂ := by
    obtain ⟨n,p|p⟩ := split_at a b e
    · obtain ⟨q,_,d⟩ := p.recovers o h x y
      exact ⟨.inl q,away o h x y d⟩
    obtain ⟨_,q,d⟩ := p.recovers o h y x
    exact ⟨.inr q,away o h x y (fun _ v => (d _ v).symm)⟩
  refine ⟨z.1,z.2,?_⟩
  obtain ⟨n,t⟩ := z.2
  exact fun p => t (n+1) (Nat.lt_succ_self _) _ (congrFun p _)

def Initial (x y : Play (Letter K)) (n : ℕ) := ∀ i < n, x i = y i

theorem depends (σ : Strategy (Letter K)) (c : Play (Letter K)) (R : Z) (p : Agree A B n) :
    Initial (branch σ c R A) (branch σ c R B) (n+2) := by
  intro i t
  have a : Follows .first σ (followsInput σ c (path R A)) := against_first _ _
  have b : Follows .first σ (followsInput σ c (path R B)) := against_first _ _
  apply same_reply a b _ (player_turn .first i)
  intro j l q
  have u : turn j = .second := by cases e : turn j; exact absurd e q; rfl
  have e := turn_index u
  simp only [playerIndex] at e
  simp only [playerIndex] at l
  rw [e,supplied,supplied]
  unfold path
  rw [node_same (A := A) (B := B) (n := j/2) (fun k r => p k (by omega))]

theorem decodes (o : K.IsOrdinal) (h : Increasing c) (a : A ⊆ omegaZ) (b : B ⊆ omegaZ)
    (x : Placed M K X c (path R A) x₁) (y : Placed M K X c (path R B) x₂)
    (p : Initial x₁ x₂ (n+2)) : Agree A B n := by
  by_cases e : A = B
  · subst B; exact fun _ _ => Iff.rfl
  obtain ⟨j,t|t⟩ := split_at a b e
  · have u := (t.recovers o h x y).2.2
    intro i r
    apply t.1 i
    by_contra l
    exact u (j+1) (by omega) (p _ (by omega))
  have u := (t.recovers o h y x).2.2
  intro i r
  symm
  apply t.1 i
  by_contra l
  exact u (j+1) (by omega) (p _ (by omega)).symm

end
end CanonicalContinuum.Branches
