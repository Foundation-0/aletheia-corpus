import Erdos1183.CapTier

/-! Both directions of the partial radix estimate. -/
namespace Erdos1183.Word.Layout
open Finset Rows Growth
open scoped Classical
noncomputable section

variable {U : Layout} {i j k d v w a b p q u c t s : ℕ}

theorem head_upper (hs : ∀ j ≤ i, (U.slot j).Sparse) :
    U.volume i * (∏ j ∈ range i, U.R j * bins U j) ≤ 2^(U.dimensions i) * U.D i := by
  let hw : U.Window 0 i 1 ∅ :=
    ⟨Nat.zero_le _,Nat.one_pos,by simp,by simp,hs,by simp [Row.Fixed],by simp [Row.Fixed]⟩
  exact hw.lower

theorem tail_upper (h : (U.slot i).Sparse) :
    tail U i v ≤ 2*v*2^(U.slot i).m := by
  unfold tail
  by_cases hv : v < U.P i
  · have hh := Nat.mul_le_mul (min_le_right (U.R i) (v/U.P i+1))
      (min_le_left v (bins U i))
    rw [Nat.div_eq_of_lt hv,zero_add,one_mul] at hh
    rw [Nat.div_eq_of_lt hv,zero_add]
    exact hh.trans ((show v ≤ 2*v by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(U.slot i).m)))
  have hp := Nat.div_pos (le_of_not_gt hv) (U.ppos i)
  have hb : bins U i ≤ 2^(U.slot i).m * U.P i :=
    (Nat.le_mul_of_pos_right _ (pow_pos h.pos _)).trans h.upper
  calc
    _ ≤ (2*(v/U.P i))*(2^(U.slot i).m*U.P i) :=
      Nat.mul_le_mul ((min_le_right _ _).trans (by omega)) ((min_le_right _ _).trans hb)
    _ = 2*((v/U.P i)*U.P i)*2^(U.slot i).m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

namespace ScaleBand
variable (h : ScaleBand U i d v)
include h

theorem tail_lower : v ≤ 2*tail U i v * U.P i := by
  have hg : v ≤ 2*min (U.R i) (v/U.P i+1)*U.P i := by
    rcases le_total (U.R i) (v/U.P i+1) with hh|hh
    · rw [min_eq_left hh,mul_right_comm]
      exact h.range
    rw [min_eq_right hh,mul_assoc]
    have ht : v < (v/U.P i+1)*U.P i :=
      (Nat.div_lt_iff_lt_mul (U.ppos i)).mp (Nat.lt_succ_self _)
    omega
  exact hg.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ (lt_min h.span (bins_pos U i)))))

theorem compared (hs : ∀ j ≤ i, (U.slot j).Sparse) :
    U.volume i * factor U i v ≤ 4*d*2^(U.dimensions (i+1)) := by
  rw [factor,← mul_assoc]
  refine (Nat.mul_le_mul (head_upper hs) (tail_upper (v := v) (hs i le_rfl))).trans ?_
  unfold dimensions
  rw [sum_range_succ,pow_add]
  linarith only [Nat.mul_le_mul_right (2^(∑ j ∈ Finset.range i, (U.slot j).m)*2^(U.slot i).m) h.charge]

end ScaleBand
end
end Erdos1183.Word.Layout
