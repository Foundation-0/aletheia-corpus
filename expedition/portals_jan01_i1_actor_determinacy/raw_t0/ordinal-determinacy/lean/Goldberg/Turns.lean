import CommonBase.Omega

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Stronger.Cone Boundary.ChoiceGame Companion
open Literature.Game
variable {σ : Strat} {α β : Seat} {f g : PlayNat} {n : ℕ}

def opp : Seat → Seat
  | .first => .second
  | .second => .first

def lead : Seat → ℕ
  | .first => 1
  | .second => 0

def Prefix (x y i : Z) := ∀ j ∈ i, j ∈ x ↔ j ∈ y

def Run (D x : Z) (α : Seat) (σ : Strat) :=
  match α with
  | .first => against σ (send D x)
  | .second => against (send D x) σ

theorem plays (m : ModelsZF D) (h : x ∈ Cantor D) (a : strategyZ σ ∈ D) (α : Seat) :
    playZ (Run D x α σ) ∈ D ∧ Follows α σ (Run D x α σ) ∧
      Follows (opp α) (send D x) (Run D x α σ) := by
  cases α
  · exact ⟨Match.internal m m.omega_mem a (send_old m h),against_first _ _,against_second _ _⟩
  · exact ⟨Match.internal m m.omega_mem (send_old m h) a,against_second _ _,against_first _ _⟩

theorem unique_play (a : Follows α σ f) (b : Follows (opp α) (send D x) f) :
    f = Run D x α σ := by
  cases α
  · exact against_unique a b
  · exact against_unique b a

theorem match_digit (m : ModelsZF D) (h : x ∈ Cantor D) (k : y ∈ Cantor D)
    (s : strategyZ σ ∈ D) (α : Seat) (p : Prefix x y (natZ n)) :
    ∀ i, i < 2*n + lead α → Run D x α σ i = Run D y α σ i := by
  obtain ⟨_,l,r⟩ := plays m h s α
  obtain ⟨_,a,b⟩ := plays m k s α
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro t
    by_cases e : turn i = α
    · rw [l _ e,a _ e]
      congr 1
      unfold prefixAt
      exact congrArg List.ofFn (funext fun j => ih _ j.isLt (lt_trans j.isLt t))
    have u : turn i = opp α := by
      cases α <;> cases w : turn i <;> first | rfl | exact (e w).elim
    have d : i / 2 < n := by
      cases α
      · simp only [lead] at t
        by_contra bad
        have v : i = playerIndex .first n := by simp only [playerIndex]; omega
        exact e (v.symm ▸ player_turn .first n)
      · simp only [lead] at t; omega
    rw [r _ u,b _ u]
    apply val_inj
    rw [send_val m h,send_val m k,Search.prefix_length,Search.prefix_length]
    simp only [bit,p _ (natZ_lt.mpr d)]

end
end VerificationMaster.Goldberg
