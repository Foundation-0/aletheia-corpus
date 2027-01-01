import ExteriorHigh.TurnRead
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

theorem const_mem (m : ModelsZF M) (hk : K ∈ M) (a : Letter K) :
    playZ (fun _ => a) ∈ M := by
  have e : playZ (fun _ => a) = prod omegaZ {a.val} := by
    ext z
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := mem_range.mp h
      exact pair_mem_prod.mpr ⟨natZ_in_omega n,mem_singleton.mpr rfl⟩
    intro h
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp h
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := mem_singleton.mp hj
    exact (seqZ_apply _ _ _).mpr rfl
  rw [e]
  exact m.product m.omega_mem (m.sing (m.trans _ hk a.property))

theorem pad_mem (m : ModelsZF M) (hk : K ∈ M) (a : Letter K) (l : List (Letter K)) :
    ∃ x : Play (Letter K), playZ x ∈ M ∧ prefixAt x l.length = l := by
  induction l with
  | nil => exact ⟨_,const_mem m hk a,by simp [prefixAt]⟩
  | cons b l ih =>
    obtain ⟨x,i,e⟩ := ih
    exact ⟨_,prepend_mem m hk b x i,by rw [List.length_cons,Foundations.prefix_succ]; exact congrArg (List.cons b) e⟩

theorem agree_pre {x y : Play (Letter K)} {n : ℕ} :
    prefixAt x n = prefixAt y n ↔ ∀ i < n, x i = y i := by
  constructor
  · intro e i hi
    have a := (entry_pre (z := (x i).val) x hi).mpr rfl
    rw [e] at a
    exact Subtype.ext ((entry_pre y hi).mp a).symm
  intro h
  unfold prefixAt
  congr 1
  exact funext fun i => h i i.isLt

theorem prefix_short {x y : Play (Letter K)} {k n : ℕ} (h : prefixAt x n = prefixAt y n)
    (l : k ≤ n) : prefixAt x k = prefixAt y k :=
  agree_pre.mpr fun _ i => agree_pre.mp h _ (i.trans_le l)

theorem at_end {x : Play (Letter K)} (i : ℕ) (z : Letter K)
    (s : prefixAt x i ++ [z] = prefixAt x (i+1)) : x i = z := by
  rw [Search.prefix_succ] at s
  simpa using s.symm

end
end UniversalDet.ExteriorHigh.Flow
