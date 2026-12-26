import Conjectures.Asides.Xkcd2529Detector
import Conjectures.Asides.Xkcd2529Variables
import Mathlib.Algebra.BigOperators.Field

/-! # Count a power of the number of lines by imposing joint thresholds

The threshold is h+1. Each ordered tuple contributes once if every
line in it reaches this threshold, including when a line repeats.
-/

namespace MarbleWalk.Approx
open Finset MarbleWalk.Polynomial
open scoped Classical
noncomputable section

def rich (h : ℕ) (S l : Finset Point) := h < (l ∩ S).card

def R (N k h : ℕ) (w : Path) := ((axes (N*k)).filter (rich h (beads N k w))).card

def joint (N k h : ℕ) {j : ℕ} (q : Fin j → Finset Point) :=
  ((space (N*k)).filter fun w => ∀ i, rich h (beads N k w) (q i)).card

def moments (N k h j : ℕ) : ℕ :=
  ∑ q ∈ Fintype.piFinset (fun _ : Fin j => axes (N*k)), joint N k h q

variable {N k h : ℕ} {w : Path}

theorem rich_iff (hN : 0 < N) (hk : 0 < k) (hw : SAW (N*k) w) :
    0 < R N k h w ↔ h < maximum N k w := by
  rw [R,card_pos,maximum,← not_le,← cap_iff (Nat.mul_pos hN hk) (marks_in hN hw le_rfl)]
  simp only [Finset.Nonempty,mem_filter,rich,not_forall,not_le,exists_prop]

theorem moments_eq (N k h j : ℕ) :
    (moments N k h j:ℝ) = ∑ w ∈ space (N*k), (R N k h w:ℝ)^j := by
  have e (w : Path) : (R N k h w:ℝ)^j =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin j => axes (N*k)),
        bit (∀ i, rich h (beads N k w) (q i)) := by
    rw [R,← bit_sum,Finset.sum_pow']
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : ∀ i, rich h (beads N k w) (q i)
    · rw [bit_true hq]
      exact prod_eq_one fun i _ => bit_true (hq i)
    rw [bit_false hq]
    push Not at hq
    obtain ⟨i,hi⟩ := hq
    exact prod_eq_zero (mem_univ i) (bit_false hi)
  simp_rw [e]
  rw [sum_comm,moments,Nat.cast_sum]
  exact sum_congr rfl fun q _ => (bit_sum _ _).symm

/-- The value at row d and column i uses moments up to index d+i. -/
def row (B : ℝ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => v i
  | 1, i => ((B+1)*v i - 2*v (i+1))/(B-1)
  | d+2, i => 2*((B+1)*row B v (d+1) i - 2*row B v (d+1) (i+1))/(B-1) - row B v d i

theorem row_sum (B : ℝ) (N k h d i : ℕ) :
    row B (fun j => moments N k h j) d i =
      ∑ w ∈ space (N*k), (R N k h w:ℝ)^i * T (arg B (R N k h w)) d := by
  induction d using Nat.twoStepInduction generalizing i with
  | zero => simp [row,moments_eq,T]
  | one =>
    rw [row,moments_eq,moments_eq,mul_sum,mul_sum,← sum_sub_distrib,Finset.sum_div]
    exact sum_congr rfl fun w _ => by rw [T,arg,pow_succ];ring
  | more d ih ih' =>
    rw [row,ih,ih',ih',mul_sum,mul_sum,← sum_sub_distrib,
      mul_sum,Finset.sum_div,← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [T.eq_3,arg,pow_succ _ i]
    ring

theorem row_congr (B : ℝ) {v u : ℕ → ℝ} (d i : ℕ)
    (h : ∀ j ≤ d+i, v j = u j) : row B v d i = row B u d i := by
  induction d using Nat.twoStepInduction generalizing i with
  | zero => rw [row,row,h i (by omega)]
  | one => rw [row,row,h i (by omega),h (i+1) (by omega)]
  | more d ih ih' =>
    rw [row,row,ih' i (fun j hj => h j (by omega)),
      ih' (i+1) (fun j hj => h j (by omega)),ih i (fun j hj => h j (by omega))]

end
end MarbleWalk.Approx
