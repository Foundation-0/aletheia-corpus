import Erdos1183.WordSpace

/-! The arithmetic trajectory hypotheses now follow from observations
of W, without adding any extra agreement tests. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


open Erdos1183.Trajectory
variable {M N : ℕ}

namespace Spaced

variable (T : Spaced U H e c M N)

theorem remainder (he : U.W H e x = U.W H e y) :
    T.family.rest x = T.family.rest y := by
  have hs : x-y = (∑ j : ↥(U.higher H e c), U.diff x y j) +
      (∑ j : ↥(U.lower H e c), U.diff x y j) := by
    rw [sum_coe_sort,sum_coe_sort,higher,lower,sum_filter_add_sum_filter_not]
    exact physical he
  unfold Family.rest
  simp only [T.r]
  simp only [diff,mul_sub,sum_sub_distrib] at hs
  change x - (∑ j : ↥(U.higher H e c), (U.D j:ℤ)*U.val j x) -
    (∑ j : ↥(U.lower H e c), (U.D j:ℤ)*U.val j x) =
    y - (∑ j : ↥(U.higher H e c), (U.D j:ℤ)*U.val j y) -
    (∑ j : ↥(U.lower H e c), (U.D j:ℤ)*U.val j y)
  omega

def covers (T : Spaced U H e c M N) : T.family.Covers (U.W H e) where
  flanks := T.flank
  readout := by
    intro x y he j
    have hi := (mem_hidden.mp (mem_filter.mp j.property).1).1
    exact (T.good j j.property).metric.choose_spec.2.2 _ _
      ((w_eq.mp he).fine j (Nat.zero_le _) hi (Nat.zero_le _))
  unchanged := by
    intro x y he j
    have hi := (mem_hidden.mp (mem_filter.mp j.property).1).1
    rw [T.r]
    exact ⟨(w_eq.mp he).raw (j.val-1) (Nat.zero_le _) (by omega),
      (w_eq.mp he).raw _ (Nat.zero_le _) hi⟩
  remainder := fun _ _ => T.remainder

end Spaced
end Layout
end
end Erdos1183.Word
