import Continuum.TailSwap
namespace CanonicalContinuum.TailGame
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

theorem legal_value (m : ModelsZF M) (h : playZ x ∈ M) (k : Increasing x) :
    playZ x ∈ payoff M ↔
      ∃ A ∈ M, selectOne M (options M (playZ x)) A ∧ Marks true M w₀ o₀ (playZ x) A := by
  rw [payoff,mem_sep,and_iff_right (all_sequences x h),Decide,
    and_iff_right (legal_iff.mpr k),choose_iff m h]
  exact or_iff_right (fun ⟨_,a,_,r,_⟩ => r (legal_iff.mpr k _ a))

theorem opposed (m : ModelsZF M) (r : ∀ a ∈ M, a ⊆ w₀ → OD M a)
    (h : playZ x ∈ M) (k : Increasing x) (b : playZ y ∈ M) (v : Increasing y)
    (e : ∀ j ≥ l, y j = x (j+1)) : playZ y ∈ payoff M ↔ playZ x ∉ payoff M := by
  have a := available m h k
  obtain ⟨u,f,w⟩ := Referee.chosen_exists Picks m
    (X := options M (playZ x)) ⟨_,r _ (in_space.mp (mem_sep.mp a).1).2
      (in_space.mp (mem_sep.mp a).1).1,a⟩
  rw [legal_value m b v,legal_value m h k,same_pool m e]
  constructor
  · rintro ⟨A,i,p,j⟩ ⟨B,t,c,d⟩
    obtain rfl := Referee.chosen_unique Picks m i t p c
    exact separate m d ((interchange m e true).mp j)
  intro z
  refine ⟨_,f,w,(interchange m e true).mpr ?_⟩
  exact (mem_sep.mp w.1).2.resolve_left (fun t => z ⟨_,f,w,t⟩)

def OnSide (M : Z) (seat : Seat) (x : Play X₀) :=
  playZ x ∈ M ∧ (playZ x ∈ payoff M ↔ seat = .first)

theorem own_good (m : ModelsZF M) (a : OnSide M seat x)
    (r : turn n = seat) (prev : ∀ j < n, Good x j) : Good x n := by
  by_contra h
  have e : playZ x ∈ payoff M ↔ turn n = .second := by
    constructor
    · intro i
      rcases (mem_sep.mp i).2 with ⟨j,l,t,s,w⟩|⟨b,_⟩
      · obtain ⟨k,rfl⟩ := omegaZ_cases l
        rcases lt_trichotomy k n with u|rfl|u
        · exact absurd ((sound_iff _).mpr (prev _ u)) s
        · exact (right_iff m _).mp t
        exact absurd ((sound_iff _).mp (w _ (natZ_lt.mpr u))) h
      exact (h ((sound_iff _).mp (b _ (natZ_in_omega n)))).elim
    intro t
    refine mem_sep.mpr ⟨all_sequences x a.1,.inl ⟨_,natZ_in_omega n,(right_iff m _).mpr t,
      fun i => h ((sound_iff _).mp i),?_⟩⟩
    intro j l
    obtain ⟨k,u,rfl⟩ := natZ_cases l
    exact (sound_iff _).mpr (prev _ u)
  rw [r,a.2] at e
  cases seat <;> simp at e

end
end CanonicalContinuum.TailGame
