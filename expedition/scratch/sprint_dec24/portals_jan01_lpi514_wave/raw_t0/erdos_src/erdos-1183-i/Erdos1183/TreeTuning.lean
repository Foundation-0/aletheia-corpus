import Erdos1183.TreeDirections
import Erdos1183.TerminalTuningReach
import Erdos1183.TerminalTuningTree
import Erdos1183.TerminalTuningGrid

/-! Padded windows large enough to see all angular slots through
the polynomial scale of the current node. Both the padded rectangle
bits and the number of incoming labels fit in the slow allowance. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Terminal Terminal.Run Growth Growth.Design Growth.Time Filter Recipe.Tuning
open scoped Classical BigOperators
noncomputable section

def top (i : ℕ) := 2^(2^(order i/3))
def pad (h : ℕ) := 2^(h^2)
def count (h : ℕ) := 2*h^2

theorem rank_top (c d : ℕ) : ∀ᶠ i in atTop, c*(i+1)^d ≤ rank (top i) := by
  have hh : ∀ᶠ i in atTop, (c+d)*(lg i+1) ≤ order (top i) := by
    filter_upwards [Time.power_order ((c+d)^4) 4 3 (by decide)] with i h
    unfold order top lg
    rw [Nat.log_pow (by decide),root,mul_pow]
    exact h
  filter_upwards [hh] with i hi
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=c)).le
    (Nat.pow_le_pow_left (lg_hi i) d)).trans ?_
  rw [← pow_mul,← pow_add]
  refine (Nat.pow_le_pow_right (by decide) ?_).trans (rank_lower _)
  linarith only [hi,Nat.zero_le (c*lg i)]

theorem top_large : Tendsto top atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [order_large.eventually (eventually_ge_atTop (3*a))] with i hi
  exact (show a ≤ order i/3 by omega).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)

theorem cost_top : ∀ᶠ i in atTop, count (top i) ≤ parameter i := by
  filter_upwards [order_large.eventually (eventually_ge_atTop 18)] with i hi
  have hx : 2^(order i/3+2) ≤ powerIndex i :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hx
  have h₀ : 0 < 2^(order i/3) := Nat.pow_pos (by decide)
  rw [count,top,← pow_mul,← pow_succ',parameter]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem large (c : ℕ) : ∀ᶠ i in atTop, c*(i+1) ≤ count (top i) := by
  filter_upwards [rank_top c 1,top_large.eventually (rank_weak 1 1)] with i hi ht
  rw [pow_one] at hi
  rw [pow_one,one_mul] at ht
  exact hi.trans (((Nat.le_succ _).trans ht).trans
    ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ)))))

variable {H B c e s u n w l : ℕ} {R : Recipe.Tuning}

structure Good (H B c n u w e s : ℕ) : Prop where
  begin : Sweep.first ≤ e
  epoch : e+lg c+8 ≤ lg (lg n)
  hidden : c ≤ e
  level : H ≤ s
  exact_le : e ≤ s
  ratio : B ≤ u
  enough : Remote.limit B n ≤ rank s
  sparse : rank s+1 ≤ s
  budget : count s ≤ u
  reach : Reach e ((2^w)^256)

theorem good (H B c : ℕ) : ∀ᶠ n in atTop, ∀ J, lg (lg n) ≤ 2*J → J ≤ lg (lg n) →
    Good H B c n (parameter (lg (lg n))) (spend (lg (lg n))) (exacted J) (top (lg (lg n))) := by
  let ht := lg_large.comp lg_large
  let t := 2*(Dyadic.exponent B+32)
  filter_upwards [ht.eventually (exact_band (Sweep.first+c) (lg c+8)),
    ht.eventually (exact_reach 256),
    ht.eventually (top_large.eventually (eventually_ge_atTop H)),
    ht.eventually (parameter_large B 0),
    ht.eventually (rank_top t 1),
    ht.eventually (top_large.eventually (rank_weak 1 1)),
    ht.eventually cost_top] with n he hr hh hb ht' hs hu
  intro J hj hl
  obtain ⟨h₁,h₂,_⟩ := he J hj hl
  simp only [Function.comp_apply,pow_zero,mul_one,pow_one,one_mul] at hh hb ht' hs h₂
  have hm : Remote.limit B n ≤ rank (top (lg (lg n))) := by
    apply le_trans _ ht'
    unfold Remote.limit t
    nlinarith
  exact ⟨by omega,by omega,by omega,hh,by unfold Remote.limit at hm;omega,hb,hm,hs,hu,
    hr J hj hl⟩

end
end Erdos1183.Tree.Compare.Clock

