import Erdos1183.WordPhysical
import Erdos1183.ThreeMatches

/-! Split the hidden positions of an actual word at a flexible cutoff.
Each high digit has a raw neighbour on either side. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

open Erdos1183.Trajectory

structure Pane.Capable (A : Pane) (M N : ℕ) : Prop where
  metric : ∃ T : Trajectory.High M N A.m, radix T.p = A.P ∧ T.L = A.L ∧
    ∀ x y, A.fine x = A.fine y → joint T.b T.L T.B x = joint T.b T.L T.B y

namespace Layout

variable {U : Layout} {H e M N c i j : ℕ}

def higher (U : Layout) (H e c : ℕ) := (U.hidden H e).filter (fun i => c ≤ i)
def lower (U : Layout) (H e c : ℕ) := (U.hidden H e).filter (fun i => ¬ c ≤ i)

structure Spaced (U : Layout) (H e c M N : ℕ) : Prop where
  start : 0 < c
  up : ∀ i ∈ U.higher H e c, 4*N < U.R i
  down : ∀ i ∈ U.higher H e c, 4*N < U.R (i-1)
  good : ∀ i ∈ U.higher H e c, (U.slot i).Capable M N

namespace Spaced
variable (T : Spaced U H e c M N)

def family (T : Spaced U H e c M N) : Family ↥(U.higher H e c) ↥(U.lower H e c) M N where
  dim j := (U.slot j).m
  F j := (T.good j j.property).metric.choose
  D j := U.D j
  D₀ i := U.D i
  r₀ i := U.P i
  pos i := U.ppos i

theorem r (j : ↥(U.higher H e c)) : T.family.r j = U.P j :=
  (T.good j j.property).metric.choose_spec.1

theorem L (j : ↥(U.higher H e c)) : (T.family.F j).L = ((U.slot j).L:ℤ) :=
  (T.good j j.property).metric.choose_spec.2.1

include T in
theorem prev (j : ↥(U.higher H e c)) : U.D j = U.D (j.val-1)*U.P (j.val-1)*U.R (j.val-1) := by
  have hp : 0 < j.val := T.start.trans_le (mem_filter.mp j.property).2
  exact (congrArg U.D (Nat.sub_add_cancel hp)).symm.trans (U.next _)

def flank (T : Spaced U H e c M N) (j : ↥(U.higher H e c)) : Flanks N (U.D j) where
  lo := U.D (j.val-1)*U.P (j.val-1)
  lowWidth := U.R (j.val-1)
  highWidth := U.R j
  lower := T.prev j
  pos := Nat.mul_pos (U.pos _) (U.ppos _)
  enough := by
    rw [T.prev j,mul_comm (4*N)]
    exact Nat.mul_lt_mul_of_pos_left (T.down _ j.property) (Nat.mul_pos (U.pos _) (U.ppos _))
  upper := T.up _ j.property

end Spaced
end Layout
end
end Erdos1183.Word
