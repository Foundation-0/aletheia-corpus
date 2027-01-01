import Erdos1183.TerminalAllowance
import Erdos1183.WorldConstants

/-! Numerical scales shared by all rows of an eligible address. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B n a K D C k m : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}

def divisor (A : Tree.Compare.Clock.Setup F) :=
  F.stop+A.light.A+A.heavy.A+A.denom+1

def lead (A : Tree.Compare.Clock.Setup F) (n : ℕ) := lg n/divisor A
def increment (A : Tree.Compare.Clock.Setup F) (n : ℕ) := lg n/(512*divisor A)
def volume (n : ℕ) := (lg n+1)^2
def rowBits (n : ℕ) := cost (idx n+2)
def sqBits (n : ℕ) := 2*(lg n+1)

theorem lead.large (A : Tree.Compare.Clock.Setup F) : Tendsto (lead A) atTop atTop := by
  have ha : 0 < divisor A := Nat.succ_pos _
  apply tendsto_atTop.2
  intro k
  filter_upwards [lg_large.eventually (eventually_ge_atTop (k*divisor A))] with n hn
  exact (Nat.le_div_iff_mul_le ha).mpr hn

theorem increment.eq (A : Tree.Compare.Clock.Setup F) (n : ℕ) :
    increment A n = lead A n / 512 := by
  unfold increment lead
  rw [Nat.div_div_eq_div_mul,mul_comm (divisor A)]

theorem lead.width (A : Tree.Compare.Clock.Setup F) (n : ℕ) :
    lg n+1 ≤ divisor A * (lead A n+1) := by
  have ha : 0 < divisor A := Nat.succ_pos _
  have h := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (lead A n))
  rw [mul_comm] at h
  exact h

theorem lead.small (ha : 0 < a) (h : a ≤ divisor A) (n : ℕ) :
    lead A n ≤ lg n/a := Nat.div_le_div_left h ha

theorem sqBits.bound (hn : 2 ≤ n) (hm : m ≤ n^2) : Bits (m+1) (sqBits n) := by
  have he := Nat.pow_lt_pow_left (lg_hi n) (by decide : (2:ℕ) ≠ 0)
  refine (Nat.succ_le_of_lt (hm.trans_lt he)).trans_eq ?_
  rw [← pow_mul,mul_comm,sqBits]

theorem square_margin (h : World.Calibrated A D C) (hl : 8 ≤ lead A n) :
    sqBits n*(2*A.k+1)+bill D (F.c+3) n+1 ≤ A.k*A.k*(lead A n/4) := by
  let t := World.demand F D
  have ht : 1 ≤ t := by unfold t World.demand; omega
  have hu : 1 ≤ divisor A := Nat.succ_pos _
  have hk := h.width
  change 1024*t*divisor A ≤ A.k at hk
  have h₁ := Nat.mul_le_mul_right (divisor A) (Nat.mul_le_mul_left 1024 ht)
  have h₂ := Nat.le_mul_of_pos_right (1024*t) hu
  have hq : 128*divisor A ≤ A.k := by omega
  have hr : 2*(2*A.k+1)+t+1 ≤ 8*A.k := by omega
  have hm : lg n+1 ≤ divisor A*(8*(lead A n/4)) :=
    (lead.width A n).trans (Nat.mul_le_mul_left _ (by omega))
  change 2*(lg n+1)*(2*A.k+1)+t*(lg n+1)+1 ≤ _
  calc
    _ ≤ (2*(2*A.k+1)+t+1)*(lg n+1) := by
      rw [add_mul,one_mul,add_mul,mul_right_comm 2]
      omega
    _ ≤ 8*A.k*(divisor A*(8*(lead A n/4))) := Nat.mul_le_mul hr hm
    _ = 64*divisor A*A.k*(lead A n/4) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem volume.order (n : ℕ) : volume n ≤ 2^(2*(idx n+1)) := by
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (lg_hi (lg n))) _

theorem volume.cube (hi : 2 ≤ idx n) : volume n*volume n*volume n ≤ rowLimit n := by
  have hh := volume.order n
  refine (Nat.mul_le_mul (Nat.mul_le_mul hh hh) hh).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem volume.square (hi : 2 ≤ idx n) : volume n*volume n ≤ rowLimit n :=
  (Nat.le_mul_of_pos_right _ (show 0 < volume n by unfold volume; positivity)).trans (volume.cube hi)

theorem volume.holds (h : a ≤ lg n+1) : a ≤ volume n :=
  h.trans (Nat.le_self_pow (by decide) _)

theorem volume.length (h : a ≤ lg n) : a*lg n+1+lg n ≤ volume n := by
  unfold volume
  nlinarith only [Nat.mul_le_mul_right (lg n) h]

end
end Erdos1183.Terminal.Run
