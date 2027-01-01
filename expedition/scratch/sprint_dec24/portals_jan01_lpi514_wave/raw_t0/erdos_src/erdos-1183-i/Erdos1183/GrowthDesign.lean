import Erdos1183.GrowthPoint
import Erdos1183.GrowthChannels
import Erdos1183.Bits

/-! All sizes used to choose one arithmetic slot. The extra 256
dimensions in the exponent absorb the two levels of advance funding. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design

def scaleLog (h : ℕ) := rank h-lg h/5-10
def binLog (h : ℕ) := rank h-lg h/5-3*order h-32
def dimLog (h : ℕ) := lg h/5+4*order h+256
def reserveLog (h : ℕ) := rank h+order h+192

def stretch (h : ℕ) := 2^scaleLog h
def grain (h : ℕ) := 2^binLog h
def dimension (h : ℕ) := 2^dimLog h
def reserve (h : ℕ) := 2^reserveLog h

def size (h : ℕ) := 2^stretch h
def cell (h : ℕ) := 2^grain h
def seed (h : ℕ) := size h ^ 8
def broad (h : ℕ) := size h ^ 3
def periodSize (h : ℕ) := (channels (group (fund h))).period

instance (h : ℕ) : NeZero (periodSize h) :=
  ⟨(valid _).positive.ne'⟩

theorem dim_pos (h : ℕ) : 0 < dimension h := Nat.pow_pos (by decide)
theorem grain_pos (h : ℕ) : 0 < grain h := Nat.pow_pos (by decide)
theorem stretch_pos (h : ℕ) : 0 < stretch h := Nat.pow_pos (by decide)
theorem reserve_pos (h : ℕ) : 0 < reserve h := Nat.pow_pos (by decide)
theorem size_pos (h : ℕ) : 0 < size h := Nat.pow_pos (by decide)
theorem cell_pos (h : ℕ) : 0 < cell h := Nat.pow_pos (by decide)
theorem broad_pos (h : ℕ) : 0 < broad h := Nat.pow_pos (size_pos h)

theorem dim_min (h : ℕ) : 6 ≤ dimension h :=
  le_trans (by decide : 6 ≤ (2:ℕ)^3)
    (Nat.pow_le_pow_right (by decide) (show 3 ≤ dimLog h by unfold dimLog; omega))

theorem capacity : ∀ᶠ h in atTop,
    grain h*dimension h = 2^(rank h+order h+224) := by
  filter_upwards [rank_strong 10 1,lg_large.eventually (weak_base 4 256)] with h hr ho
  rw [pow_one] at hr
  change 4*(order h+1)+256 ≤ lg h at ho
  rw [grain,dimension,← pow_add]
  refine congrArg (fun n : ℕ => (2:ℕ)^n) ?_
  unfold binLog dimLog
  omega
end Design
end
end Erdos1183.Growth
