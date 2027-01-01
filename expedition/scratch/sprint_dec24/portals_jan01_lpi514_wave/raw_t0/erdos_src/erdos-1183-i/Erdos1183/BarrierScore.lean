import Erdos1183.BarrierSlots
import Erdos1183.BarrierDraw

/-! A local score before the last birth trial and a way to erase
the remaining suffix without reading its hidden supermasks. -/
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

def score (P : World) (i g : ℕ) (w : Bool) (r : Record) (x : ℕ) :=
  debit (gateFee i) w (r.shift P g i x) (Scan.pending P i x r)

theorem score_range (hi : Large i) (g : ℕ) (P : World) (w : Bool) (r : Record) (x : ℕ) :
    score P i g w r x ∈ Set.Icc (0:ℝ) 1 :=
  debit_range (fee_bounds hi) _ _ _

theorem score_high (hi : Large i) (hq : Scan.pending P i x r = true) :
    gateFee i ≤ score P i g w r x := by
  rw [score,hq]
  exact open_debit (fee_bounds hi).2 _ _

theorem score_error (hn : r.shift P g i x ≠ w) :
    score P i g w r x = 1/2 := by
  rw [score,debit,ite_eq_right hn]

def fails (P : World) (H : Finset ℕ) (i g U : ℕ) (w : Bool) (c : ℝ) (r : Record) :=
  c ≤ ∑ x ∈ H, score P i g w r x ∧ ∀ x ∈ H, r.shift P g U x = w

theorem visible (hh : Record.view H r = Record.view H s) :
    fails P H i g U w c r → fails P H i g U w c s := by
  intro h
  refine ⟨h.1.trans_eq (sum_congr rfl ?_),fun x hx =>
    (Record.Same.shift (Record.view_iff.mp hh _ hx) P _ _).symm.trans (h.2 x hx)⟩
  intro x hx
  have he := Record.view_iff.mp hh x hx
  rw [score,score,Scan.pending,Scan.pending,Record.Same.shift he,Record.Same.mask he]

theorem erase_suffix (hi : P.B < i) (hu : i < U)
    (hh : ∀ t, i < t → t < U → r.trial t (group i) x ≠ true) :
    r.shift P g U x = (r.shift P g i x ^^ (Scan.pending P i x r && r.trial i (group i) x)) := by
  have hn (t : ℕ) (ht : t ∈ Ico (i+1) U) : r.edit P t x = false := by
    obtain ⟨hl,he⟩ := mem_Ico.mp ht
    exact Bool.eq_false_iff.mpr fun h => hh _ hl he
      (r.mask_trial h (group_mono (Nat.zero_lt_of_lt hi) (Nat.le_of_succ_le hl)))
  have hz : blend (Ico (i+1) U) (fun t => r.edit P t x) = false := by
    rw [blend_congr (g := fun _ => false) hn]
    simp [blend]
  rw [Record.shift,Record.shift,blend_split (Nat.succ_le_succ hi.le) hu,hz,
    Bool.xor_false,blend_step hi,← Bool.xor_assoc,Scan.pending_last]
end Barrier
end World
end
end Erdos1183
