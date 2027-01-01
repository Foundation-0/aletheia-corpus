import Erdos1183.WordSpread

/-! All bands above the step have zero quotient slope. The product
of their costs depends on the dimensions, but is independent of
the size of the primes and ordinary radices. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

variable {α ι : Type*} [Fintype ι] {s : Finset α} {M : ℕ} {t : ι → ℤ} {X Y : α → ℤ}

namespace Layout
variable {U : Layout} {H a e i j g v : ℕ}


namespace Rows
variable (r : U.Rows H a e i g M s t X Y)


def active (U : Layout) (j cost : ℕ) := if U.P j = 1 then 1 else cost

def aboveCost (U : Layout) (e j n M : ℕ) := digitCost n M *
  (active U j (carryCost n M * stillCost n M (U.slot j).m) * exactCost U e j n M)

theorem slot_cases {k : ℕ} (h : U.P j ≠ 1 → Few s (stream (U.fine j) t X Y) k) :
    Few s (stream (U.fine j) t X Y) (active U j k) := by
  unfold active
  split
  next hp =>
    apply Fixed.few
    intro x _ y _
    funext z
    apply (U.slot j).periodic
    change U.val j (X x+t z*Y x) = U.val j (X y+t z*Y y)
    simp [val,Digits.read,hp]
  next hp => exact h hp

include r

theorem zero_slope (hi : i < j) (x : α) (hx : x ∈ s) : U.Q j (Y x) = 0 := by
  have hd : U.D (i+1) ≤ U.D j := Nat.le_of_dvd (U.pos _) (U.divides hi)
  exact Int.ediv_eq_zero_of_lt (r.small x hx).1
    ((r.small x hx).2.trans_le (by exact_mod_cast hd))

theorem above_packet (hi : i < j) (hj : j < g) :
    Few s (stream (U.packet e j) t X Y) (aboveCost U e j (Fintype.card ι) M) := by
  unfold aboveCost
  refine pack ?_ (slot_cases ?_) (r.exact_few j)
  · have hf : Fixed s (fun x => U.raw j (Y x)) := by
      intro x hx y hy
      dsimp only
      rw [U.raw_eq,U.raw_eq,r.zero_slope hi x hx,r.zero_slope hi y hy]
    have hs := r.raw_cost hj hf.few
    rw [one_mul] at hs
    exact hs
  · intro hp
    have hv := r.regular j (r.low.trans hi.le) hj hp
    exact Tame.still_floor (Regular.toTame hv)
      (D := U.D j) (X := X) (Y := Y) (by exact_mod_cast U.pos _) r.times
      (r.fine_anchor hj) (r.zero_slope hi)

end Rows
end Layout
end
end Erdos1183.Word
