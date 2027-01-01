import Continuum.RefereeSelection
namespace CanonicalContinuum.TailGame.ByChoice
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Parameters
open CanonicalContinuum.Obstruction
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q a b i j k u p q r s t : Z}
variable {ι : Type} {d : Bool} {n l h : ℕ} {seat : Seat}
local notation "X₀" => Letter omegaZ
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
variable {x y : Play (Letter omegaZ)} {σ : Strategy (Letter omegaZ)}
variable {a₀ : Letter omegaZ} {k₀ : ℕ} {b₀ : List (Letter omegaZ)}
variable {sel : Selection M (space M omegaZ)}

def HoldsSide (r : Selection M (space M omegaZ)) (seat : Seat) (x : Play X₀) :=
  playZ x ∈ M ∧ (playZ x ∈ game r ↔ seat = .first)

theorem move_good (m : ModelsZF M) (a : HoldsSide sel seat x)
    (r : turn n = seat) (prev : ∀ j < n, Good x j) : Good x n := by
  by_cases k : Increasing x
  · exact fun j h => k j n h
  have e : playZ x ∈ payoff M ↔ playZ x ∈ game sel := by
    rw [payoff,game,mem_sep,mem_sep,Decide,Decision,legal_iff]
    simp only [k,false_and,or_false]
  exact own_good m (show OnSide M seat x from ⟨a.1,e.trans a.2⟩) r prev

theorem growing (m : ModelsZF M) (v : HoldsSide sel seat x)
    (w : HoldsSide sel seat (cut k₀ x)) (f : k₀ ≤ 1) (j : turn k₀ ≠ seat) (a : Good x k₀) :
    Increasing x := by
  suffices h : ∀ n, Good x n from fun i n l => h n i l
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : turn n = seat
    · exact move_good m v e ih
    by_cases b : n = k₀
    · exact b.symm ▸ a
    cases n with
    | zero => exact fun _ i => (Nat.not_lt_zero _ i).elim
    | succ n =>
      have y : turn n = seat := by
        by_contra c
        exact adjacent c e
      have l : k₀ < n := by
        have : n ≠ k₀ := by rintro rfl; exact j y
        omega
      have h : Good (cut k₀ x) n := by
        apply move_good m w y
        intro p u q t
        exact ih (skip k₀ p) (by unfold skip; split <;> omega) _ (skip_strict _ t)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have t := h i (Nat.lt_succ_self i)
      rw [cut_at _ (show k₀ ≤ i by omega),cut_at _ (show k₀ ≤ i+1 by omega)] at t
      intro p u
      rcases Nat.lt_succ_iff_lt_or_eq.mp u with r|rfl
      · exact ((isOrdinal_toZFSet Ordinal.omega0).mem (x (i+1+1)).property).mem_trans
          (ih (i+1) (Nat.lt_succ_self _) p r) t
      exact t

theorem impossible (m : ModelsZF M) (r : Selection M (space M omegaZ))
    (v : HoldsSide r seat x) (w : HoldsSide r seat (cut k₀ x))
    (f : k₀ ≤ 1) (j : turn k₀ ≠ seat) (a : Good x k₀) : False := by
  have k := growing m v w f j a
  have b : Increasing (cut k₀ x) := fun _ _ l => k _ _ (skip_strict _ l)
  have h := opposite m r v.1 k w.1 b (fun i e => cut_at i e)
  rw [w.2,v.2] at h
  exact iff_not_self h

end
end CanonicalContinuum.TailGame.ByChoice
