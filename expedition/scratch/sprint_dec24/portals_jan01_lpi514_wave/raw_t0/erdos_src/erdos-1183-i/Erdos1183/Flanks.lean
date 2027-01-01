import Erdos1183.DigitGap
import Erdos1183.TrajectoryFamily

/-! A local pair of unchanged raw flanks suffices for the exact high
valuation. A separate raw complement records the global displacement. -/
namespace Erdos1183.Trajectory
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Terminal Erdos1183.Terminal.Correction

variable {S : Finset ℕ} {k N M D m : ℕ} {p : Fin m → ℕ} {b : Choice p} {q L B C : ℤ}

variable {I J : Type*} [Fintype I] [Fintype J]

open Erdos1183.Digits

variable {β : Type*} {F : ℤ → β} {d : ℤ} {ref : Fin k → ℤ}


structure Flanks (N D : ℕ) where
  lo : ℕ
  lowWidth : ℕ
  highWidth : ℕ
  lower : D = lo*lowWidth
  pos : 0 < lo
  enough : 4*N*lo < D
  upper : 4*N < highWidth

def Flanks.equal (f : Flanks N D) (r : ℕ) (x y : ℤ) :=
  read f.lo f.lowWidth x = read f.lo f.lowWidth y ∧
  read (D*r) f.highWidth x = read (D*r) f.highWidth y

def Flanks.isolate {r : ℕ} (f : Flanks N D) (A : Match S k M) (hr : 0 < r)
    (hf : ∀ x ∈ S, f.equal r (A.here x) (A.there x)) :
    Isolated S A.code N D r (A.changeAt D r) where
  base := Match.linearForm A.d A.ref
  lo x := below D (A.here x) (A.there x)
  hi x := high D r f.highWidth (A.here x) (A.there x)
  R := f.highWidth
  U := f.lo
  dpos := Nat.zero_lt_of_lt f.enough
  rpos := hr
  below := by exact_mod_cast f.enough
  above := by exact_mod_cast f.upper
  small x hx := by
    rw [raw_low f.lower (hf x hx).1]
    exact low_bound f.pos _ _
  digit x _ := A.change_bound hr D x
  split x hx := (A.physical x).trans (gap_split (hf x hx).2)

namespace Family
variable (H : Family J I M N)

def rest (x : ℤ) := x - (∑ j, (H.D j:ℤ)*read (H.D j) (H.r j) x) -
      (∑ i, (H.D₀ i:ℤ)*read (H.D₀ i) (H.r₀ i) x)

theorem rest_change {x y : ℤ} (h : H.rest x = H.rest y) :
    x-y = (∑ j, (H.D j:ℤ)*change (H.D j) (H.r j) x y) +
      (∑ i, (H.D₀ i:ℤ)*change (H.D₀ i) (H.r₀ i) x y) := by
  simp only [change,mul_sub,sum_sub_distrib]
  unfold rest at h
  omega

def observe (j : J) (x : ℤ) := joint (H.F j).b (H.F j).L (H.F j).B (x/(H.D j:ℤ))

structure Covers (F : ℤ → β) where
  flanks : ∀ j, Flanks N (H.D j)
  readout : ∀ x y, F x = F y → ∀ j, H.observe j x = H.observe j y
  unchanged : ∀ x y, F x = F y → ∀ j, (flanks j).equal (H.r j) x y
  remainder : ∀ x y, F x = F y → H.rest x = H.rest y

end Family
end
end Erdos1183.Trajectory
