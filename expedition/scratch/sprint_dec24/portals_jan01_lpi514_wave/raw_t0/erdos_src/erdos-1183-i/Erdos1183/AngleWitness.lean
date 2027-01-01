import Erdos1183.AngleSparse

/-! The leading change is determined by a short interval of candidate
displacements. Nonzero physical change already implies nondivisibility,
even before any unwrapping. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}


namespace Channel
variable {U : Channel M} {a a' : Pair} {d E W A N Z : ℤ}

def size (U : Channel M) : ℤ := (U.D:ℤ)*U.G
def changeOf (U : Channel M) (a : Pair) := a.g U.D
def speed (U : Channel M) (a : Pair) := a.drift U.D (radix U.p) (phaseNum U.b)

structure Seen (U : Channel M) (d : ℤ) (a : Pair) : Prop where
  agree : U.Agrees a
  guard : ¬ U.Bad d a
  move : U.weight a ≠ 0
  pos : 0 < a.offset
  scale : 0 ≤ d

namespace Seen
variable (h : U.Seen d a)
include h

theorem clear : ¬(radix U.p:ℤ) ∣ a.g U.D := by
  intro hn
  exact h.move (by rw [weight,Pair.zero (radix_pos U.control.prime) hn,mul_zero])

theorem witness : Reliable U.b U.D U.L U.B M a.u d (U.Z*U.B) a := by
  have hd := h.scale
  have hm := U.control.mpos
  exact U.reliable h.agree (by rw [sub_self,abs_zero]; positivity) h.guard

theorem extent : 3*M^2*(d+(U.D:ℤ)) < U.size :=
  h.witness.extent U.control h.scale U.pos h.clear

theorem lower : (U.G:ℤ) < |U.speed a| :=
  U.control.lowerDrift _ _ h.agree.1 h.clear

theorem upper : |U.speed a| ≤ U.B :=
  delta_bound U.control.bpos (same_phase h.agree.1)

theorem small : (d+(U.D:ℤ))*|U.speed a| ≤ (U.D:ℤ)*(U.Z*U.B) := h.witness.slow

theorem vector : NearZero U.b U.L (U.changeOf a) := h.witness.vector U.control.toTame

theorem large : (U.G:ℤ) < |U.changeOf a| := by
  have hn : U.changeOf a ≠ 0 := by
    intro hz
    apply h.clear
    change (radix U.p:ℤ) ∣ U.changeOf a
    rw [hz]
    exact dvd_zero _
  refine U.control.gap _ hn ?_
  obtain ⟨v,hv,hL⟩ := h.vector.witness
  exact ⟨v,hv,fun j => (hL j).trans (le_mul_of_one_le_left U.control.lpos.le
    (by have := U.control.mpos; omega))⟩

theorem distant : U.size < a.offset + (U.D:ℤ) := by
  have hh : (U.D:ℤ) * |U.changeOf a| ≤ a.offset + (U.D:ℤ) := by
    rw [← abs_of_pos h.pos]
    exact floor_move U.pos a.v a.u
  exact (mul_lt_mul_of_pos_left h.large (by exact_mod_cast U.pos : (0:ℤ)<U.D)).trans_le hh

omit h in
theorem tail_bound : |a.offset-(U.D:ℤ)*U.changeOf a| ≤ (U.D:ℤ) := by
  rw [changeOf,Pair.basic U.D,add_sub_cancel_right]
  exact Digits.low_bound U.pos _ _

theorem unique {d' : ℤ} (h' : U.Seen d' a') (he : 2*E + 2*(U.D:ℤ) < U.size)
    (ha : |a.offset-W| ≤ E) (hb : |a'.offset-W| ≤ E) :
    U.changeOf a = U.changeOf a' := by
  by_contra hn
  have hv : NearZero U.b (3*M*U.L) (U.changeOf a-U.changeOf a') := by
    obtain ⟨v,hv,hb⟩ := (h.vector.sub h'.vector).witness
    exact ⟨v,hv,fun i => (hb i).trans (mul_le_mul_of_nonneg_right
        (by have := U.control.mpos; omega) U.control.lpos.le)⟩
  have hu : U.size < |(U.D:ℤ)*(U.changeOf a-U.changeOf a')| := by
    have hp : (0:ℤ) < U.D := by exact_mod_cast U.pos
    rw [abs_mul,abs_of_pos hp]
    exact mul_lt_mul_of_pos_left (U.control.gap _ (sub_ne_zero.mpr hn) hv) hp
  rw [mul_sub,lt_abs] at hu
  have := abs_le.mp (tail_bound (U := U) (a := a))
  have := abs_le.mp (tail_bound (U := U) (a := a'))
  have := abs_le.mp ha
  have := abs_le.mp hb
  omega

end Seen
end Channel
end
end Erdos1183.Angle
