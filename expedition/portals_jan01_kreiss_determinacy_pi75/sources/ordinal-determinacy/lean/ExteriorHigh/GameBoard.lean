import ExteriorHigh.TrialProject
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

def Complies (O D R K X n p : Z) :=
  ∀ i ∈ n, ∃ j ∈ O, ∃ k ∈ O, pair i j ∈ D ∧ pair i k ∈ R ∧
    ∃ v ∈ K, pair j v ∈ p ∧ ∃ z ∈ K, pair k z ∈ p ∧ Grant K X v z

def Comes (M O o D R K X s q : Z) :=
  ∃ p ∈ M, IsFunc O K p ∧ Obeys M O o o K s p ∧ ∃ n ∈ O,
    ReadOdd O R K n p q ∧ Complies O D R K X n p

def board (M X : Z) (s : Strategy (Letter K)) :=
  (Positions M K).sep (Comes M omegaZ (natZ 0) (rounds .first) (rounds .second) K X (strategyZ s))

variable {s : Strategy (Letter K)}

set_option maxHeartbeats 2000000 in
theorem board_mem (m : ModelsZF M) (hk : K ∈ M) (hx : X ∈ M) (hs : strategyZ s ∈ M) :
    board M X s ∈ M := by
  have e : Expressible (fun M (v : Option (Fin 7) → Z) => Comes M (v (some 0)) (v (some 1))
      (v (some 2)) (v (some 3)) (v (some 4)) (v (some 5)) (v (some 6)) (v none)) := by
    unfold Comes Obeys Match.alt ReadOdd Complies Grant Response Auxiliary.Record
    firstOrder
  exact e.sep m (positions_in m hk) ![omegaZ,natZ 0,rounds .first,rounds .second,K,X,strategyZ s]
    (by intro i;fin_cases i;exact m.omega_mem;exact natZ_mem m _;exact rounds_mem m _
        exact rounds_mem m _;exact hk;exact hx;exact hs)

theorem complies_iff (x : Play (Letter K)) :
    Complies omegaZ (rounds .first) (rounds .second) K X (natZ n) (playZ x) ↔
      ∀ i < n, Good K X x i := by
  constructor
  · intro h i l
    obtain ⟨_,_,_,_,a,b,_,_,u,_,_,v,g⟩ := h _ (natZ_lt.mpr l)
    obtain rfl := (rounds_at _ _ _).mp a
    obtain rfl := (rounds_at _ _ _).mp b
    obtain rfl := (at_nat x _).mp u
    obtain rfl := (at_nat x _).mp v
    exact g
  intro h i hi
  obtain ⟨i,l,rfl⟩ := natZ_cases hi
  exact ⟨_,natZ_in_omega _,_,natZ_in_omega _,(rounds_at _ _ _).mpr rfl,
    (rounds_at _ _ _).mpr rfl,_,(left x i).property,(at_nat _ _).mpr rfl,
    _,(right x i).property,(at_nat _ _).mpr rfl,h i l⟩

theorem board_iff (m : ModelsZF M) (hk : K ∈ M) (l : List (Letter K)) :
    posZ l ∈ board M X s ↔ ∃ x : Play (Letter K), playZ x ∈ M ∧ Follows .first s x ∧
      prefixAt (right x) l.length = l ∧ ∀ i < l.length, Good K X x i := by
  rw [board,mem_sep,and_iff_right (position m hk _)]
  constructor
  · rintro ⟨p,h,f,o,_,i,r,t⟩
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
    obtain ⟨n,rfl⟩ := omegaZ_cases i
    have e := (read_odd (n := n) x (fun _ a => a)
      (fun _ _ => (at_nat _ _).mpr rfl)).mp r
    have eq := posZ_injective e
    exact ⟨x,h,(obeys_iff m hk s x (i := .first) (by simp)).mp o,
      by rw [eq,Search.prefix_length],by rw [eq,Search.prefix_length];exact (complies_iff x).mp t⟩
  rintro ⟨x,i,r,h,g⟩
  exact ⟨_,i,play_isFunc _,(obeys_iff m hk s x (i := .first) (by simp)).mpr r,
    _,natZ_in_omega _,(read_odd x (fun _ a => a) (fun _ _ => (at_nat _ _).mpr rfl)).mpr
      (congrArg posZ h.symm),(complies_iff x).mpr g⟩

end
end UniversalDet.ExteriorHigh.Flow
