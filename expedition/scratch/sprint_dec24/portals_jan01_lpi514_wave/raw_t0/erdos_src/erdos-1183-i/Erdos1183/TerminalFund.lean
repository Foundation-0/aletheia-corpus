import Erdos1183.TerminalLocalTariff

/-! Numerical prepayment for local tariffs. A high common-letter
multiplicity and a repeated primary are paid at different rates. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Growth Growth.Design Word
open scoped Classical
noncomputable section

variable {β : Type*} {G : ℤ → β} {v : RunRow} {q F w B i M A j n t : ℕ}

structure Floors (v : RunRow) (q B i w : ℕ) : Prop where
  fixed : 256 ≤ 2^w
  size : v.gaps+1 ≤ 2^w
  query : q ≤ 2^w
  step : v.step ≤ 4*(2^w)^8*B
  repeatPay : 64*w ≤ stretch i
  crowd : 64*w ≤ budget i/128

namespace Floors
variable (h : Floors v q B i w)
include h

theorem cut :
    2*(q*(q*Anchor.degree v (Anchor.quota i v)))*strongCost v (2^w) ≤ B := by
  let F := 2^w
  have hf : 256 ≤ F := h.fixed
  have hp : 0 < F := by omega
  have hs : v.gaps+1 ≤ F := h.size
  have hq : q ≤ F := h.query
  have hk : Anchor.quota i v * (2^(v.gaps+1)*2^(budget i/128)) ≤ v.step :=
    Nat.div_mul_le_self _ _
  have hh : 8*F^32 ≤ 2^(budget i/128) := by
    have hu : 8 ≤ F^32 := (le_trans (by decide : 8 ≤ 256) hf).trans
      (Nat.le_self_pow (by decide) _)
    refine (Nat.mul_le_mul_right _ hu).trans ?_
    rw [← pow_add,show F = 2^w by rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := h.crowd;omega)
  have hr : 0 < 4*F^8 := by positivity
  apply Nat.le_of_mul_le_mul_left _ hr
  unfold Anchor.degree strongCost
  change 4*F^8*(2*(q*(q*((v.gaps+1)^2*Anchor.quota i v)))*(2^(v.gaps+1)*F^20)) ≤ _
  calc
    _ ≤ 4*F^8*(2*(F*(F*(F^2*Anchor.quota i v)))*(2^(v.gaps+1)*F^20)) := by
      gcongr
    _ = Anchor.quota i v*(2^(v.gaps+1)*(8*F^32)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)).trans (hk.trans h.step)

theorem list
    (he : (Anchor.repeated G v M).card*2^(400*stretch i) ≤
      (v.gaps+1)^2*((16+56*v.gaps)*v.step)) :
    8*(Anchor.repeated G v M).card*strongCost v (2^w) ≤
      B*2^(v.gaps+1-Kit.defect i) := by
  let F := 2^w
  let s := v.gaps+1
  let C := (Anchor.repeated G v M).card
  let a := Kit.defect i
  have hf : 256 ≤ F := h.fixed
  have hp : 0 < F := by omega
  have hs : s ≤ F := h.size
  have hg : 16+56*v.gaps ≤ 64*F := by unfold s at hs;omega
  have hj : C*2^(400*stretch i) ≤ 256*F^11*B := by
    exact he.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hs _)
      (Nat.mul_le_mul hg h.step)).trans_eq (by unfold F; ring))
  have hl : 2048*F^31*2^a ≤ 2^(400*stretch i) := by
    have h₀ : 2048 ≤ F^2 :=
      (le_trans (by decide : 2048 ≤ 256^2) (Nat.pow_le_pow_left hf _))
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₀)).trans ?_
    rw [← pow_add,show F = 2^w by rfl,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a Kit.defect;have := h.repeatPay;omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 256*F^11 by positivity)
  change 256*F^11*(8*C*(2^s*F^20)) ≤ 256*F^11*(B*2^(s-a))
  calc
    _ ≤ 256*F^11*(8*C*(2^(s-a+a)*F^20)) := by
      gcongr
      omega
    _ = C*(2048*F^31*2^a)*2^(s-a) := by rw [pow_add]; ring
    _ ≤ 256*F^11*B*2^(s-a) :=
      Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hl).trans hj)
    _ = _ := by ring

end Floors
end
end Erdos1183.Terminal.Run
