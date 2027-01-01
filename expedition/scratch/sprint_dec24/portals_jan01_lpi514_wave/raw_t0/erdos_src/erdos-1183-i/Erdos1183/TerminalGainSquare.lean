import Erdos1183.TerminalGainCombine
import Erdos1183.TerminalConicPairs

/-! The vertex prices being equal on three parallel columns forces
the quadratic part to have rank one. A separated equal-level pair
must have opposite normalized coordinates. -/

namespace Erdos1183.Terminal.Conic.Form
open Finset
open scoped Classical

variable {Q : Form} {u v x y : ℤ}

theorem flat (h₁ : Q.price 0 = Q.price 1) (h₂ : Q.price 1 = Q.price 2) :
    Q.B^2 = 4*Q.C*Q.A := by
  have hh : 2*Q.B^2 = 2*(4*Q.C*Q.A) := by
    unfold price along at h₁ h₂
    linear_combination h₁ - h₂
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) hh

theorem everywhere (h₁ : Q.price 0 = Q.price 1) (h₂ : Q.price 1 = Q.price 2) :
    Q.price x = Q.price y := by
  have h := flat h₁ h₂
  unfold price along at h₁ ⊢
  linear_combination (x^2-y^2-x+y)*h + (y-x)*h₁

theorem square_charge (hf : Q.B^2 = 4*Q.C*Q.A) :
    (Q.norm y v-Q.norm x u)^2 = 4*Q.C * Q.pure (y-x) (v-u) := by
  unfold norm along pure
  linear_combination (y-x)^2*hf

theorem separated (hC : Q.C ≠ 0)
    (h₁ : Q.price 0 = Q.price 1) (h₂ : Q.price 1 = Q.price 2)
    (hp : Q.val x u = Q.val y v) (he : Q.charge ((x,u),(y,v)) ≠ 0) :
    Q.norm x u + Q.norm y v = 0 ∧ Q.norm x u ≠ Q.norm y v := by
  have hn : Q.norm x u ≠ Q.norm y v := by
    intro hn
    have hq := square_charge (x := x) (y := y) (u := u) (v := v) (flat h₁ h₂)
    rw [hn,sub_self,zero_pow (by decide : 2 ≠ 0)] at hq
    exact mul_ne_zero (mul_ne_zero (by decide : (4:ℤ) ≠ 0) hC) he hq.symm
  exact ⟨paired (everywhere h₁ h₂) hp hn,hn⟩

end Erdos1183.Terminal.Conic.Form
