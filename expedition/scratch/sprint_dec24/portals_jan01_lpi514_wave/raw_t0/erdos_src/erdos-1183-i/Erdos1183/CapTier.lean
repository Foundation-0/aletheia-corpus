import Erdos1183.WordTwice
import Erdos1183.WordFrequency
import Erdos1183.GrowthBasics

/-! Integer dyadic step classes. The scale has a strict upper end,
which will apply to every representative of the row names. -/
namespace Erdos1183.Word.Layout
open Finset Rows Growth
open scoped Classical
noncomputable section

variable {U : Layout} {i j k d v w a b p q u c t s : ℕ}

def tier (U : Layout) (i d : ℕ) := 2^(lg (d/U.D i)+1)

structure ScaleBand (U : Layout) (i d v : ℕ) : Prop where
  lower : U.D i ≤ d
  upper : d < U.D (i+1)
  cover : d < v*U.D i
  charge : v*U.D i ≤ 2*d

theorem tier_spec (h : U.Band i d) : ScaleBand U i d (U.tier i d) := by
  have hl : U.D i ≤ d := by exact_mod_cast h.low
  have hu : d < U.D (i+1) := by exact_mod_cast h.high
  have hp := U.pos i
  have hh := Nat.div_pos hl hp
  refine ⟨hl,hu,(Nat.div_lt_iff_lt_mul hp).mp (lg_hi _),?_⟩
  rw [tier,pow_succ',mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (lg_lo hh)).trans
    (Nat.div_mul_le_self ..))

namespace ScaleBand
variable (h : ScaleBand U i d v)
include h

theorem pos : 0 < d := (U.pos i).trans_le h.lower
theorem span : 0 < v := Nat.pos_of_mul_pos_right ((Nat.zero_le d).trans_lt h.cover)

theorem range : v ≤ 2*U.P i*U.R i := by
  apply Nat.le_of_mul_le_mul_right _ (U.pos i)
  refine h.charge.trans ((Nat.mul_le_mul_left _ h.upper.le).trans_eq ?_)
  rw [U.next,Layout.P]
  ring

theorem factor_pos : 0 < factor U i v := by
  have ht : 0 < tail U i v := Nat.mul_pos
    (lt_min (U.raw_pos i) (Nat.succ_pos _)) (lt_min h.span (bins_pos U i))
  exact Nat.mul_pos (prod_pos fun j _ => Nat.mul_pos (U.raw_pos j) (bins_pos _ _)) ht
end ScaleBand
end
end Erdos1183.Word.Layout
