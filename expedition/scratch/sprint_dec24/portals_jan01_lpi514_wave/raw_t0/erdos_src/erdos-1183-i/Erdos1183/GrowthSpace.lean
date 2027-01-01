import Erdos1183.GrowthRoom

/-! Uniform space for all subsequent slots. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design

theorem space : ∀ᶠ h in atTop, Space h := by
  filter_upwards [period_paid,capacity,lg_large.eventually (weak_base 8 512),
    rank_strong 32 1,rank_weak 1 1,stretch_large 128 1,
    eventually_gt_atTop 1] with h hp hc ho hr hu hs hh
  change 8*(order h+1)+512 ≤ lg h at ho
  rw [pow_one] at hr hu hs
  have hd : dimLog h ≤ lg h := by unfold dimLog; omega
  have hi := lg_lo (by omega : 0 < h)
  refine ⟨hh,(Nat.pow_le_pow_right (by decide) hd).trans hi,
    Nat.lt_two_pow_self.le,hs,?_,?_,?_,?_,hp⟩
  · rw [show (128:ℕ) = 2^7 by decide,grain,stretch,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold binLog scaleLog
    omega
  · unfold reserveLog
    omega
  · exact Nat.pow_le_pow_right (by decide)
      (show dimLog h ≤ reserveLog h by unfold reserveLog; omega)
  · rw [hc,show (16:ℕ) = 2^4 by decide,reserve,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold reserveLog
    omega

namespace Space
variable (v : Space h)
include v

theorem stretch_big : 128 ≤ stretch h := le_trans (by omega : 128 ≤ 128*(h+1)) v.expand

theorem size_big : 512 ≤ size h :=
  Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_trans (by decide : 9 ≤ 128) v.stretch_big)

omit v in
theorem seed_ge : size h ≤ seed h := Nat.le_self_pow (by decide) _
theorem seed_big : 512 ≤ seed h := v.size_big.trans seed_ge

theorem cell_small : cell h ≤ size h :=
  Nat.pow_le_pow_right (by decide) (show grain h ≤ stretch h by have := v.fine; omega)

theorem dim_small : dimension h ≤ stretch h :=
  v.dim.trans (le_trans (by omega : h ≤ 128*(h+1)) v.expand)

theorem fine_room : 2*dimension h*cell h^2 ≤ size h := by
  have hm : dimension h ≤ 2^dimension h := Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)).trans ?_
  rw [← pow_succ',cell,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := v.dim
  have := v.expand
  have := v.fine
  omega

end Space
end Design
end
end Erdos1183.Growth
