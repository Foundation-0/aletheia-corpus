import Erdos1183.BarrierTarget

/-! The birth guard gives a lower score on the entire continuation
of any tested near-cap row for any fixed requested color. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}
variable {u₀ : Ray}

abbrev start (P : World) (r : Record) (a : Ray) :=
  (r.flat P a).origin (epoch P.B a.i) a.i (budget a.i)

theorem penult {j : Fin u₀.n}
    (hj : j ∈ (start P r u₀).mask (group u₀.i)) :
    Scan.pending P u₀.i (u₀.point j) r = true := by
  have hp := group_pos u₀.i
  have he := Nat.sub_add_cancel hp
  rw [← he,Origin.mask] at hj
  exact (r.through P u₀ j).mp hj

theorem before_word (hr : u₀.Full P S) (j : Fin u₀.n) :
    (start P r u₀).word j = r.bandWord P u₀.i u₀.i (u₀.point j) :=
  congrFun (r.output_at P u₀ (epoch_le hr.active)) j

theorem covered (hr : u₀.Full P S)
    (hh : (start P r u₀).covered (group u₀.i+1)) (g : ℕ) (w : Bool) :
    area u₀.i / 2 ≤ ∑ j : Fin u₀.n, score P u₀.i g w r (u₀.point j) := by
  let M := (start P r u₀).mask (group u₀.i)
  have hc : quota (epoch P.B u₀.i) u₀.i u₀.n (budget u₀.i) (group u₀.i) ≤ M.card :=
    hh _ (Nat.lt_succ_self _)
  have ha := hr.nominal.support_area hc
  rw [fee_eq] at ha
  have hi := hr.nominal.large
  have hb : 0 ≤ area u₀.i := by unfold area; positivity
  refine le_trans (b := ∑ _ ∈ M, gateFee u₀.i) ?_ ?_
  · rw [sum_const,nsmul_eq_mul]
    change 4 * area u₀.i ≤ _ at ha
    linarith only [ha,hb]
  refine (sum_le_sum (fun j hj => score_high (g := g) (w := w) hi (penult hj))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (score_range hi ..).1)

theorem earned (hr : u₀.Full P S) (hl : r.Legal P S)
    (ho : ∀ z ∈ cuts u₀.n, r.Holds P (u₀,z) (nextEpoch (epoch P.B u₀.i)))
    (hg : assign (epoch P.B u₀.i) ≤ g) (w : Bool) :
    area u₀.i / 2 ≤ ∑ j : Fin u₀.n, score P u₀.i g w r (u₀.point j) := by
  obtain ⟨z,hz,ht⟩ := target hl hr.toFits hg w
  have hh : (start P r u₀).guarded (Ticket.target (u₀,z)) (group u₀.i+1) := (ho z hz).guards
  rcases (start P r u₀).fork hh with hc|⟨k,_,_,_,he⟩
  · exact covered hr hc g w
  let M := errors (start P r u₀).word (Ticket.target (u₀,z)) \ (start P r u₀).mask k
  have ha : area u₀.i ≤ M.card := (Nat.le_ceil _).trans (Nat.cast_le.mpr he.le)
  have hh (j : Fin u₀.n) (hj : j ∈ M) : r.shift P g u₀.i (u₀.point j) ≠ w := by
    intro hw
    exact (mem_errors.mp (mem_sdiff.mp hj).1) ((before_word hr j).trans (ht j j.isLt hw))
  refine le_trans (b := ∑ _ ∈ M, (1/2:ℝ)) ?_ ?_
  · rw [sum_const,nsmul_eq_mul]
    linarith only [ha]
  refine (sum_le_sum (fun j hj => (score_error (hh j hj)).ge)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => (score_range hr.nominal.large ..).1)
end Barrier
end World
end
end Erdos1183
