import Erdos1183.TerminalRecipeReserve

/-! Uniform geometric costs at every dyadic step. These bounds also
apply when a dominant box and a projected pair are chosen on
different scales at the same node. -/

namespace Erdos1183.Terminal.Run.Recipe.Valid
open Finset Giant
open scoped Classical
noncomputable section

variable {P : Recipe} {i n : ℕ} (H : P.Valid)
include H

theorem load (hi : i ∈ P.bands) {x : ℕ} (hx : x ≤ P.heavy i + (H.scope hi).E) :
    P.limit i + 2*(H.scope hi).E + 2*x ≤ P.F^4*2^i := by
  have h₁ : P.limit i ≤ 2^i := Nat.div_le_self _ _
  have h₂ := H.tiny i
  have h₃ := H.potential hi
  have h₄ : 2^i ≤ P.F^3*2^i := Nat.le_mul_of_pos_left _ (Nat.pow_pos P.positive)
  have h₅ : 7*(P.F^3*2^i) ≤ P.F^4*2^i := by
    rw [pow_succ' P.F 3,mul_assoc P.F]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) H.bits)
  omega

theorem shift_count (hi : i ∈ P.bands) (hn : n ≤ P.F^4*2^i) :
    n/P.floor i+2 ≤ P.F^14 := by
  have hl : n/P.floor i ≤ P.F^13 := by
    apply Nat.le_of_mul_le_mul_right _ (H.tiny_pos hi)
    have hm : 2^i ≤ 4*P.F^8*P.floor i :=
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (H.reach hi)
    calc
      _ ≤ n := Nat.div_mul_le_self _ _
      _ ≤ P.F^4*2^i := hn
      _ ≤ P.F^4*(P.F*P.F^8*P.floor i) := Nat.mul_le_mul_left _ (hm.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (by decide) H.bits))))
      _ = _ := by ring
  exact add_power H.twice hl (H.twice.trans (Nat.le_self_pow (by decide) _))

theorem spread (hi : i ∈ P.bands) {x : ℕ} (hx : x ≤ P.heavy i + (H.scope hi).E) :
    (H.scope hi).spread x ≤ P.F^19 :=
  mul_power (H.shift_count hi (H.load hi hx)) H.trees

theorem pad (hi : i ∈ P.bands) : (H.scope hi).pad ≤ P.F^7 := by
  have hq : P.q+1 ≤ P.F := le_trans H.qlt H.two
  have hh : 2*(P.q+1)*(2*P.ratio) ≤ P.F^6 :=
    (Nat.mul_le_mul (Nat.mul_le_mul H.twice hq) (Nat.mul_le_mul H.twice H.ratio)).trans
      (le_of_eq (by ring))
  exact add_power H.twice (H.twice.trans (Nat.le_self_pow (by decide) _)) hh

theorem area (hi : i ∈ P.bands) : (H.scope hi).area ≤ P.F^16 := by
  have hl : Nat.log 2 P.N+1 ≤ P.F :=
    (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_mul_of_pos_left _ H.pos))).trans H.log
  have hq : 2*P.q+4 ≤ P.F^2 := by
    have hh : 2*P.q+4 ≤ 6*P.F := by
      have := H.q
      have := P.positive
      omega
    rw [sq]
    exact hh.trans (Nat.mul_le_mul_right _ (le_trans (by decide) H.bits))
  exact (Nat.mul_le_mul hl (Nat.mul_le_mul hq
    (Nat.mul_le_mul (Nat.mul_le_mul (H.menu hi) (H.menu hi)) (H.pad hi)))).trans
      (le_of_eq (by ring))

theorem relay (hi : i ∈ P.bands) :
    (P.plan i).charge (H.scope hi) *
      (H.scope hi).spread (P.heavy i + (H.scope hi).E) * P.mass ≤ P.F^50 :=
  (Nat.mul_le_mul (mul_power (H.charge hi) (H.spread hi le_rfl)) H.mass).trans
    (le_of_eq (by ring))

end
end Erdos1183.Terminal.Run.Recipe.Valid
