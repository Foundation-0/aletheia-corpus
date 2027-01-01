import Erdos1183.TerminalRecipeScope

/-! The run-length losses fit simultaneously at every permitted
primary length. The saved count is rounded down only after paying
the rank, boundary, and step losses. -/

namespace Erdos1183.Terminal.Run.Recipe.Valid
open Finset Giant
open scoped Classical
noncomputable section

variable {P : Recipe} {i A n : ℕ} (H : P.Valid)
include H

theorem extra : 2^P.extra ≤ P.F := Nat.pow_le_pow_right (by decide) H.size

theorem tiny_charge (i : ℕ) :
    P.base*P.floor i*2^P.extra ≤ 2^i/P.F^6 := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos P.positive)).mpr
  calc
    _ = P.floor i*(P.base*2^P.extra*P.F^6) := by ring
    _ ≤ P.floor i*(P.F*P.F*P.F^6) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul H.root H.extra))
    _ = P.floor i*P.F^8 := by ring
    _ ≤ 2^i := Nat.div_mul_le_self _ _

theorem save (hn : n < P.limit i) (A : ℕ) :
    2^P.g*(P.targets n A*P.F)*2^(A+P.extra) ≤ 2^i/P.F^6 := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos P.positive)).mpr
  calc
    _ = P.targets n A*(2^A*(2^P.g*P.F*2^P.extra*P.F^6)) := by rw [pow_add]; ring
    _ ≤ P.targets n A*(2^A*(P.F*P.F*P.F*P.F^6)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ H.two) H.extra)))
    _ = P.targets n A*(2^A*P.F^9) := by ring
    _ ≤ P.targets n A*(2^A*P.F^12) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (P.power (by decide)))
    _ ≤ n+1 := Nat.div_mul_le_self _ _
    _ ≤ 2^i := Nat.le_trans hn (Nat.div_le_self _ _)

theorem fit (hi : i ∈ P.bands) (ha : (P.plan i).Length A) :
    (P.plan i).Fit (H.scope hi) A := by
  change 2*P.b ≤ A ∧ A ≤ P.cap at ha
  have hv := H.free
  have hs := H.small
  have hf := H.flat
  have hn := (Nat.mul_pos H.pos H.pos).trans_le H.height
  have hu : P.slack ≤ A := by omega
  have hr : RunScale P.Q P.g P.b P.h P.big A P.t (A - P.slack) :=
    ⟨H.pos,H.scale.positive,H.height,by omega,H.depth,H.need,
      (Nat.succ_le_succ ha.2).trans H.levels,H.slope,hu,
      Nat.sub_le_sub_right (Nat.le_succ A) _⟩
  refine ⟨hr,?_,?_,?_,?_,?_,?_,?_,fun _ _ ht => H.save ht A⟩
  · change A ≤ A - P.slack + P.slack
    omega
  · change A - A/20 + (P.slack+1)*P.slack ≤ A - P.slack
    omega
  · change A - A/20 + boundaryCost P.g P.big + P.g ≤ A - P.slack
    omega
  · change A ≤ 2*(4*A/5)
    omega
  · exact Nat.sub_le _ _
  · change A + P.b/64 + P.b/128 + P.b/128 + 2*(2*P.f) + 4*A/5 ≤ 2*(A - A/20)
    omega
  · change A + P.b/64 + 2 + P.b/8 ≤ (A+1-P.b/128)+(2*P.b+1-P.b/128)
    omega

theorem allowed {e : ℕ} (he : (P.plan i).Allowed e) :
    e ≤ P.giant i ∧ P.h*e ≤ P.giant i ∧ P.cap*e+P.heavy i ≤ P.giant i := by
  have ht : e < 2*2^i := he.2.2
  have hc := Nat.mul_le_mul_left P.cap ht.le
  have hs := Nat.mul_le_mul_right e H.comp
  have hp := H.tiny i
  rw [show P.giant i = P.cap*(2*2^i)+2^i by unfold giant; ring]
  have hd : 0 < P.cap :=
    (Nat.mul_pos H.pos H.pos).trans_le (H.height.trans H.comp)
  have := Nat.le_mul_of_pos_left e hd
  omega

theorem compare {e f : ℕ} (he : (P.plan i).Allowed e) (hf : 2^P.gap*2^i ≤ f) :
    P.cap*e < (P.b/8+1)*f := by
  have ht : e < 2*2^i := he.2.2
  have hd : 0 < P.cap :=
    (Nat.mul_pos H.pos H.pos).trans_le (H.height.trans H.comp)
  calc
    _ < P.cap*(2*2^i) := Nat.mul_lt_mul_of_pos_left ht hd
    _ = 2*P.cap*2^i := by ring
    _ ≤ (P.b/8+1)*2^P.gap*2^i := Nat.mul_le_mul_right _ H.gap
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hf

theorem reach (hi : i ∈ P.bands) : 2*2^i ≤ 4*P.F^8 * P.floor i := by
  have hq : 2^i < P.F^8 * (P.floor i+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos P.positive)).mp (Nat.lt_succ_self _)
  have ht := Nat.le_mul_of_pos_right (P.F^8) (H.tiny_pos hi)
  rw [mul_add,mul_one] at hq
  rw [mul_assoc]
  omega

end
end Erdos1183.Terminal.Run.Recipe.Valid
