import ExteriorHigh.GameBoard
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

variable {p q v z i k j' t f y x o u b c : Z}
open Descriptive
variable {s : Strategy (Letter K)} {x y : Play (Letter K)}

theorem continued (m : ModelsZF M) (hk : K ∈ M) (hs : strategyZ s ∈ M)
    (i : playZ y ∈ M) : ∃ x : Play (Letter K), playZ x ∈ M ∧ Follows .first s x ∧ right x = y := by
  obtain ⟨t,j,q⟩ := scripts m hk y i
  exact ⟨_,Match.internal m hk hs j,against_first _ _,q _ (against_second _ _)⟩

theorem finite (m : ModelsZF M) (hk : K ∈ M) (hs : strategyZ s ∈ M)
    (l : List (Letter K)) : ∃ x : Play (Letter K), playZ x ∈ M ∧ Follows .first s x ∧
      prefixAt (right x) l.length = l := by
  obtain ⟨y,i,t⟩ := pad_mem m hk (s []) l
  obtain ⟨x,j,f,e⟩ := continued m hk hs i
  exact ⟨x,j,f,by rwa [e]⟩

theorem same_first (f : Follows .first s x) (g : Follows .first s y)
    (h : prefixAt (right x) n = prefixAt (right y) n) :
    ∀ i ≤ n, left x i = left y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro l
    change x (playerIndex .first i) = y (playerIndex .first i)
    rw [f _ (player_turn _ _),g _ (player_turn _ _)]
    apply congrArg s
    apply agree_pre.mpr
    intro j v
    change j < 2*i at v
    rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with k|k
    · conv => lhs;arg 1;rw [k]
      conv => rhs;arg 1;rw [k]
      exact ih _ (by omega) (by omega)
    conv => lhs;arg 1;rw [k]
    conv => rhs;arg 1;rw [k]
    exact agree_pre.mp h (j/2) (by omega)

theorem earlier (f : Follows .first s x) (g : Follows .first s y)
    (h : prefixAt (right x) n = prefixAt (right y) n)
    (r : ∀ i < n, Good K X x i) : ∀ i < n, Good K X y i := by
  intro i l
  unfold Good
  rw [← same_first f g h i l.le,← agree_pre.mp h _ l]
  exact r i l

theorem trunc {l : List (Letter K)} {z : Letter K}
    (e : prefixAt x (l ++ [z]).length = l ++ [z]) :
    prefixAt x l.length = l ∧ x l.length = z := by
  rw [List.length_append,List.length_singleton,Search.prefix_succ] at e
  simpa using e

theorem closed (m : ModelsZF M) (hk : K ∈ M) : Closed K (board M X s) := by
  intro l z h
  obtain ⟨x,i,f,e,g⟩ := (board_iff m hk _).mp h
  exact (board_iff m hk l).mpr ⟨x,i,f,(trunc e).1,fun j u => g j (by simp;omega)⟩

theorem extend_board (m : ModelsZF M) (hk : K ∈ M) (hs : strategyZ s ∈ M)
    (l : List (Letter K)) (f : Follows .first s x) (e : prefixAt (right x) l.length = l)
    (g : ∀ i < l.length, Good K X x i) (z : Letter K)
    (b : Grant K X (left x l.length).val z.val) : posZ (l ++ [z]) ∈ board M X s := by
  obtain ⟨y,i,j,h⟩ := finite m hk hs (l ++ [z])
  have t := e.trans (trunc h).1.symm
  refine (board_iff m hk _).mpr ⟨y,i,j,h,?_⟩
  intro k v
  rw [List.length_append,List.length_singleton] at v
  rcases (Nat.le_of_lt_succ v).eq_or_lt with rfl|lt
  · unfold Good
    rwa [← same_first f j t _ le_rfl,(trunc h).2]
  exact earlier f j t g k lt

end
end UniversalDet.ExteriorHigh.Flow
