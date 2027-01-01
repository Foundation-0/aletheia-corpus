import Erdos1183.TimeBoundary

/-! Indexing a finite initial segment of the epoch schedule. An
arbitrary shift B gives first height B+1. Queries preceding the
first height are rounded up to that first epoch. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time
variable {B J : ℕ}

def first (B : ℕ) : ℕ → ℕ
  | 0 => B+1
  | p+1 => nextEpoch (first B p)

theorem first_pos (B p : ℕ) : 0 < first B p := by
  induction p with
  | zero => exact Nat.succ_pos _
  | succ p ih => exact ih.trans (next_growth ih)

theorem first_strict (B : ℕ) : StrictMono (first B) :=
  strictMono_nat_of_lt_succ fun p => next_growth (first_pos B p)

theorem first_ge (B p : ℕ) : B < first B p :=
  lt_of_lt_of_le (show B < first B 0 from Nat.lt_succ_self _) ((first_strict B).monotone
    (Nat.zero_le _))

theorem meets (B t : ℕ) : ∃ p, t < first B (p+1) :=
  ⟨t,lt_of_lt_of_le (Nat.lt_succ_self t) ((first_strict B).id_le _)⟩

def indexAt (B t : ℕ) := Nat.find (meets B t)
def epoch (B t : ℕ) := first B (indexAt B t)

theorem next_index (B t : ℕ) : t < first B (indexAt B t+1) :=
  Nat.find_spec (meets B t)

theorem index_iff : indexAt B t ≤ p ↔ t < first B (p+1) :=
  ⟨fun h => (next_index B t).trans_le ((first_strict B).monotone (Nat.succ_le_succ h)),
    fun h => Nat.find_min' (meets B t) h⟩

theorem index_mono (B : ℕ) : Monotone (indexAt B) :=
  fun _ _ h => index_iff.mpr (h.trans_lt (next_index _ _))

theorem epoch_mono (B : ℕ) : Monotone (epoch B) :=
  (first_strict B).monotone.comp (index_mono B)

theorem epoch_gt (B t : ℕ) : B < epoch B t := first_ge .. 
theorem epoch_end (B t : ℕ) : t < nextEpoch (epoch B t) := next_index .. 

theorem epoch_le (h : B < t) : epoch B t ≤ t := by
  unfold epoch
  cases hh : indexAt B t with
  | zero => exact h
  | succ p => exact le_of_not_gt fun ht => by have := index_iff.mpr ht;omega

theorem index_eq (h : first B p ≤ t) (ht : t < first B (p+1)) : indexAt B t = p := by
  apply le_antisymm (index_iff.mpr ht)
  by_contra! hx
  exact (next_index B t).not_ge (((first_strict B).monotone hx).trans h)

theorem epoch_of (h : first B p ≤ t) (ht : t < nextEpoch (first B p)) :
    epoch B t = first B p := congrArg (first B) (index_eq h ht)

theorem index_first (B p : ℕ) : indexAt B (first B p) = p :=
  index_eq le_rfl ((first_strict B) (Nat.lt_succ_self _))

theorem epoch_first (B p : ℕ) : epoch B (first B p) = first B p :=
  congrArg (first B) (index_first B p)

theorem epoch_idem (B t : ℕ) : epoch B (epoch B t) = epoch B t := epoch_first ..

theorem epoch_range (h : epoch B t ≤ J) (hj : J < nextEpoch (epoch B t)) :
    epoch B J = epoch B t := epoch_of h hj
end Time
end
end Erdos1183.Growth
