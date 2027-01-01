import Erdos1183.BarrierScore
import Erdos1183.WorldIssue
import Erdos1183.TerminalAnchorAPI

/-! Transfer a prescribed terminal bit to the original guard by
absorbing every assigned suffix sign into a single cut. -/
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
variable {a₀ : Ray}

def area (i : ℕ) : ℝ := budget i * (i:ℝ)^2

theorem key {x y : ℕ} (he : P.phase.name i (group i) x = P.phase.name i (group i) y) :
    P.Sight (exacted (epoch P.B i)) (group i) x y :=
  (P.phase.positive (group_pos _)).mp he

theorem same_score (hl : r.Legal P S) (hx : x ∈ S) (hy : y ∈ S)
    (he : P.phase.name i (group i) x = P.phase.name i (group i) y) :
    score P i g w r x = score P i g w r y := by
  have hh : r.shift P g i x = r.shift P g i y := by
    apply hl.observe _ x hx y hy (key he)
    intro j hj hu a _ b _ h
    exact h.ordinary (exact_mono (epoch_mono _ hu.le)) (group_mono (Nat.zero_lt_of_lt hj) hu.le)
  rw [score,score,hh,Scan.pending,Scan.pending,
    hl.mask hx hy (P.phase.lower le_rfl (Nat.sub_le _ 1) he)]

theorem target (hl : r.Legal P S) (hr : a₀.Fits P S)
    (hg : assign (epoch P.B a₀.i) ≤ g) (w : Bool) :
    ∃ z ∈ cuts a₀.n, ∀ j < a₀.n, r.shift P g a₀.i (a₀.point j) = w →
      r.bandWord P a₀.i a₀.i (a₀.point j) = cutBit z j := by
  let I := assign (epoch P.B a₀.i)
  have hi : P.B < I := hr.active.trans (signed_by hr.active)
  obtain ⟨k,hk,he⟩ := Record.tail_changes hl hr g
  refine ⟨(a₀.n,k,w ^^ r.tail I g (a₀.point 0)),cut_iff.mpr ⟨le_rfl,hk⟩,?_⟩
  intro j hj hx
  rw [r.change_signs P hi hg,he j hj] at hx
  have aux (a b c d : Bool) (h : (a ^^ (b ^^ c)) = d) : a = ((d ^^ b) ^^ c) := by
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rw [cutBit,decide_eq_false (not_le.mpr hj),Bool.xor_false]
  exact aux _ _ _ _ hx
end Barrier
end World
end
end Erdos1183
