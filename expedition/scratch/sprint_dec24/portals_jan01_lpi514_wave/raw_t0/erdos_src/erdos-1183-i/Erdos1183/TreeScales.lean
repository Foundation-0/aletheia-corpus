import Erdos1183.TreeDyadic
import Erdos1183.TreeExceptions

/-! Explicit numerical conditions for coarse overlap and fine
discarded times. The gains b and p have separate sources. -/

namespace Erdos1183.Tree.Dyadic
open Finset Nest
open scoped Classical BigOperators

variable {n a u p b c i j A M H s R D E U : ℕ}

def volume (a : ℕ) := 2^(9*a)
def mass (a : ℕ) := 2^(72*a)
def block (a : ℕ) := 2^(2*a)
def ratio (p : ℕ) := 2^(p+1)

structure Scales (n a u p b c : ℕ) : Prop where
  pos : 0 < n
  power : 0 < p
  coarse : Fits n u
  overlap : 2^20*(b+12) ≤ u
  inner : 1024*a ≤ b
  fine : 2^20*(p+12) ≤ a
  cost : 0 < c
  many : Nat.log 2 n ≤ c*a
  large : (64*c)^2 ≤ Rate.scale n

namespace Scales
variable (t : Scales n a u p b c)
include t

theorem fine_fit : Fits n a := by
  have := t.coarse.room
  have := t.inner
  have := t.overlap
  have := t.fine
  constructor <;> omega

theorem powers : p ≤ a ∧ a ≤ b ∧ b ≤ u ∧ 1600*a ≤ Nat.log 2 n := by
  have := t.coarse.room
  have := t.inner
  have := t.overlap
  have := t.fine
  omega

theorem lag_fits : 2 * Rate.scale n ≤ a := by
  have hc := t.cost
  have hl := t.large
  have h2 : 2*c ≤ Rate.scale n := by
    have : 64*c ≤ (64*c)^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hs : Rate.scale n = Nat.sqrt (Nat.log 2 n) := by
    have : 2 ≤ Rate.scale n := Rate.scale_two n
    have hh : 4 ≤ Rate.scale n := by
      have := (Nat.pow_le_pow_left (show 64*1 ≤ 64*c by omega) 2).trans hl
      omega
    unfold Rate.scale at *
    omega
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [← Nat.mul_assoc,Nat.mul_comm c 2]
  refine (Nat.mul_le_mul_right _ h2).trans ?_
  rw [hs,← sq]
  exact (Nat.sqrt_le' _).trans t.many

theorem supports (ha : A ≤ 2^a) :
    Rate.Supports t.fine_fit.band n A c :=
  ⟨t.cost,t.large,t.many,show a ≤ Nat.log 2 n by have := t.powers;omega,
    t.fine_fit.ample ha t.lag_fits⟩

theorem coarse_fits (ha : A ≤ 2^a) :
    A + t.fine_fit.band.period 0 ≤ volume u := by
  have hm := two_mono (show a ≤ 18*a by omega)
  have hl := t.fine_fit.high
  have h := t.powers
  have h' := t.inner
  have h'' := t.fine_fit.pos
  refine le_trans ?_ (two_mono (show 18*a+1 ≤ 9*u by omega))
  rw [pow_succ]
  omega


theorem child_low (ha : A ≤ 2^a)
    (hi : t.fine_fit.band.period (t.fine_fit.band.n-1) ≤ i+A) : volume a ≤ i := by
  have := t.fine_fit.last.trans hi
  have := ha.trans (two_mono (show a ≤ 9*a by omega))
  unfold volume
  omega

theorem child_high (ha : A ≤ 2^a) :
    (t.fine_fit.band.period 0 + 2*A)*mass a + 1 ≤ 2^(100*a) := by
  have hp := t.fine_fit.pos
  have h : t.fine_fit.band.period 0 + 2*A ≤ 2^(18*a+2) := by
    have := ha.trans (two_mono (show a ≤ 18*a by omega))
    have := t.fine_fit.high
    rw [pow_add]
    omega
  refine le_trans ?_ (two_mono (show 18*a+2+72*a+1 ≤ 100*a by omega))
  have hh := two_mul h (le_rfl : mass a ≤ 2^(72*a))
  have : 0 < (2:ℕ)^(18*a+2+72*a) := by positivity
  rw [pow_succ]
  omega

theorem shrink (ha : A ≤ 2^a) :
    ((t.fine_fit.band.period 0 + 2*A)*mass a + 1)^16 ≤ n := by
  refine (Nat.pow_le_pow_left (t.child_high ha) 16).trans ?_
  rw [← pow_mul]
  exact power_low t.pos (by have := t.powers;omega)

theorem heavy :
    (4*t.fine_fit.band.period 0+1)*2^p ≤ mass a + 1 := by
  have hle : 4*t.fine_fit.band.period 0+1 ≤ 2^(18*a+3) := by
    have := t.fine_fit.high
    have : 0 < (2:ℕ)^(18*a) := by positivity
    rw [pow_add]
    omega
  refine (two_mul hle le_rfl).trans ((two_mono ?_).trans (Nat.le_succ (mass a)))
  have := t.fine_fit.pos
  have := t.powers
  omega

theorem ends : 2*t.fine_fit.band.period 0*2^p ≤ n := by
  have := t.powers
  have := t.fine_fit.pos
  exact (two_mul (two_mul (by decide : 2 ≤ 2^1) t.fine_fit.high) le_rfl).trans
    (power_low t.pos (show 1+18*a+p ≤ Nat.log 2 n by omega))

end Scales


theorem allowance_aux (hm : A*2^p ≤ s) :
    (n*A / s) * 2^p ≤ n := by
  by_cases hs : s = 0
  · simp [hs]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hs)
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hm)

theorem allowance (n : ℕ) (ha : A ≤ 2^a) (hp : p ≤ a) (h : 0 < a) :
    Active.allowance n A (block a) (volume a) (ratio p) * 2^p ≤ 2*n := by
  have hb : A * (2*block a) * 2^p ≤ volume a := by
    refine (two_mul (two_mul ha (two_mul (by decide : 2 ≤ 2^1) (le_rfl : block a ≤ 2^(2*a))))
      le_rfl).trans (two_mono ?_)
    omega
  have hr : 2*2^p ≤ ratio p := by rw [ratio,pow_succ']
  rw [Active.allowance,Nat.mul_assoc,Nat.add_mul,_root_.two_mul n]
  exact Nat.add_le_add (allowance_aux hb) (allowance_aux hr)

theorem allowance_total (hs : E ≤ Active.allowance n A (block a) (volume a) (ratio p))
    (ha : A ≤ 2^a) (hp : p ≤ a) (h : 0 < a) :
    (E + quota n p) * 2^p ≤ 3*n := by
  have := (Nat.mul_le_mul_right (2^p) hs).trans (allowance n ha hp h)
  have := quota_high n p
  rw [Nat.add_mul]
  omega

theorem block_long (ha : A ≤ 2^a) (h : 0 < a) : 2*A ≤ block a :=
  (two_mul (by decide : 2 ≤ 2^1) ha).trans (two_mono (by omega))

theorem trace_cap_aux (hm : M ≤ 2^i) (hi : j*i ≤ a) :
    M^j ≤ 2^a := by
  refine (Nat.pow_le_pow_left hm _).trans ?_
  rw [← pow_mul,Nat.mul_comm]
  exact two_mono hi

theorem trace_cap (hm : M ≤ 2^i) (hi : 2^17*i ≤ a) :
    M^(8*16384) ≤ 2^a := trace_cap_aux hm hi

end Erdos1183.Tree.Dyadic



