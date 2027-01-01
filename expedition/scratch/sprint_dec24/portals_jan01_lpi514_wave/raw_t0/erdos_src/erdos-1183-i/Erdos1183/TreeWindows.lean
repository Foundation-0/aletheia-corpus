import Erdos1183.TreeTwoLink

/-! Displacement windows along a monotone time axis. Successive cuts
are suprema of the ranks already passed. Their differences telescope
even when some of the class indices are absent. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

structure Axis where
  h : ℕ
  size : ℕ
  count : ℕ
  groupAt : ℕ → ℕ
  shift : ℕ → ℕ
  mono : Monotone groupAt
  ordered : Monotone shift
  valid : ∀ t, groupAt t < count
  bounded : ∀ t, shift t ≤ size

namespace Axis
variable (D : Axis) {t j k x z T A a y : ℕ}

def cut (j : ℕ) := ((range (D.h+1)).filter fun t => D.groupAt t < j).sup D.shift

def width (j : ℕ) := D.cut (j+1) - D.cut j

theorem cut_mono : Monotone D.cut := by
  intro j k hjk
  exact Finset.sup_mono fun _ ht =>
    mem_filter.mpr ⟨(mem_filter.mp ht).1,((mem_filter.mp ht).2).trans_le hjk⟩

theorem cut_bound (j : ℕ) : D.cut j ≤ D.size :=
  Finset.sup_le fun _ _ => D.bounded _

theorem at_time (ht : t ≤ D.h) :
    D.cut (D.groupAt t) ≤ D.shift t ∧ D.shift t ≤ D.cut (D.groupAt t+1) := by
  constructor
  · refine Finset.sup_le fun u hu => D.ordered ?_
    exact le_of_not_gt fun he => ((mem_filter.mp hu).2).not_ge (D.mono he.le)
  · exact le_sup (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ht),Nat.lt_succ_self _⟩)

theorem telescope (k : ℕ) : (∑ j ∈ range k, D.width j) = D.cut k := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    rw [sum_range_succ,ih,width,Nat.add_sub_of_le (D.cut_mono (Nat.le_succ _))]

def extent (A T j : ℕ) := D.width j + (A+3)*T

def start (a T j y : ℕ) := a + D.cut j + y - T

def region (a A T j y : ℕ) :=
  (range (D.extent A T j)).image (D.start a T j y + ·)

def Inside (a A T t y x : ℕ) : Prop :=
  a + D.shift t + y ≤ x ∧ x < a + D.shift t + y + (A+1)*T

theorem region_mem (ht : t ≤ D.h) (hx : D.Inside a A T t y x)
    (hz : z ≤ x+T) (hu : x ≤ z+T) :
    z ∈ D.region a A T (D.groupAt t) y := by
  have h := D.at_time ht
  unfold Inside at hx
  rw [Nat.add_mul,Nat.one_mul] at hx
  apply mem_image.mpr
  refine ⟨z - D.start a T (D.groupAt t) y,mem_range.mpr ?_,?_⟩
  · unfold start extent width
    rw [Nat.add_mul]
    omega
  · unfold start
    omega

theorem extent_min (A T j : ℕ) : T ≤ D.extent A T j := by
  rw [extent,Nat.add_mul]
  omega

theorem extent_sum (A T : ℕ) :
    (∑ j ∈ range D.count, D.extent A T j) ≤ D.size + D.count*((A+3)*T) := by
  simp only [extent,sum_add_distrib,D.telescope,sum_const,card_range,smul_eq_mul]
  exact Nat.add_le_add_right (D.cut_bound _) _

theorem total_span (A : ℕ) (h : D.count*T ≤ 3*(D.size+1)) :
    (∑ j ∈ range D.count, D.extent A T j) ≤ (3*A+10)*(D.size+1) := by
  refine (D.extent_sum A T).trans ?_
  calc
    _ = D.size + (A+3)*(D.count*T) := by ring
    _ ≤ D.size+1 + (A+3)*(3*(D.size+1)) :=
      Nat.add_le_add (Nat.le_succ _) (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

end Axis
end Erdos1183.Tree

