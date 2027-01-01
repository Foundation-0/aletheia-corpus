import Erdos1183.WordPhysical
import Erdos1183.AngleSparse

/-! Build a complete angular frame from the unresolved places of W. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

open Erdos1183.Angle

structure Pane.Angular (A : Pane) (M Z : ℕ) : Prop where
  regime : ∃ w G, Regime A.b M A.q A.L A.B A.C ((Z:ℤ)*A.B) w G

namespace Layout

variable {U : Layout} {H e Z M i j : ℕ}

structure Ready (U : Layout) (H e M Z : ℕ) : Prop where
  two : 2 ≤ Z
  gap : ∀ i ∈ U.hidden H e, 3*M < U.R i
  good : ∀ i ∈ U.hidden H e, (U.slot i).Angular M Z

namespace Ready
variable (T : Ready U H e M Z)


def channel (T : Ready U H e M Z) (i : ↥(U.hidden H e)) : Channel M where
  m := (U.slot i).m
  p := (U.slot i).p
  b := (U.slot i).b
  D := U.D i
  R := U.R i
  q := (U.slot i).q
  L := (U.slot i).L
  B := (U.slot i).B
  C := (U.slot i).C
  w := (T.good _ i.property).regime.choose
  G := (T.good _ i.property).regime.choose_spec.choose
  Z := Z
  pos := U.pos i
  gap := by exact_mod_cast T.gap _ i.property
  expand := by exact_mod_cast T.two
  control := (T.good _ i.property).regime.choose_spec.choose_spec

def frame (T : Ready U H e M Z) : Frame ↥(U.hidden H e) M (U.W H e) where
  data := T.channel
  agree := by
    intro a ha i
    have h := w_eq.mp ha.symm
    have hi := (mem_hidden.mp i.property).1
    exact ⟨h.fine i (Nat.zero_le _) hi (Nat.zero_le _),h.raw i (Nat.zero_le _) hi⟩
  sum := by
    intro a ha
    change a.v-a.u = ∑ i : ↥(U.hidden H e), U.diff a.v a.u i
    rw [sum_coe_sort]
    exact physical ha.symm

theorem whole {a : Pair} {i : ↥(U.hidden H e)} (he : U.W H e a.u = U.W H e a.v)
    (hi : Highest T.frame a i) :
    a.g (U.D i) = a.p (U.D i) (U.P i) := by
  have hv := mem_hidden.mp i.property
  have hu : U.Q (i.val+1) a.v = U.Q (i.val+1) a.u := by
    apply upper he.symm hv.1
    intro j hj hj'
    apply hi.2 ⟨j,hj⟩
    change U.D i < U.D j
    have hD := U.pos i
    have hp : 1 < U.P i := by have := U.ppos i; have := hv.2.2; omega
    have h : U.D i * U.P i ≤ U.D (i.val+1) := by
      rw [U.next]
      exact Nat.le_mul_of_pos_right _ (U.raw_pos _)
    exact ((lt_mul_of_one_lt_right hD hp).trans_le h).trans_le
      (Nat.le_of_dvd (U.pos _) (U.divides hj'))
  have hr := (w_eq.mp he.symm).raw i (Nat.zero_le _) hv.1
  change U.Q i a.v - U.Q i a.u = U.val i a.v - U.val i a.u
  rw [U.parts i a.v,U.parts i a.u,hu,hr,add_sub_add_right_eq_sub]

end Ready
end Layout
end
end Erdos1183.Word
