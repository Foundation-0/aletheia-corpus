import Erdos1183.TerminalMenuSize
import Erdos1183.GrowthBook
import Erdos1183.TimeOpen

/-! Uniform bit bounds for the menus and their exclusion costs.
Only the local scale and the inverse height enter the estimate. -/

namespace Erdos1183.Word.Layout
open Filter Growth Growth.Design Growth.Time
open scoped Classical
noncomputable section

variable {a b c d i H : ℕ}

def poolCost (b c : ℕ) := b+choiceCost b c+3
def trialCost (b c : ℕ) := 2*poolCost b c + aliasCost b c + choiceCost b c + 5

theorem trialCost_upper (hb : 0 < b) (hc : c ≤ b) :
    trialCost b c ≤ 512*b^3 := by
  have hb' : b ≤ b^2 := by simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 2)
  have hb'' : b^2 ≤ b^3 := Nat.pow_le_pow_right hb (by decide)
  have hh : aliasCost b c ≤ 16*b^2 := by
    rw [show 16*b^2 = (4*b)*(4*b) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hm : choiceCost b c ≤ 108*b^3 := by
    rw [show 108*b^3 = (27*b^2)*(4*b) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  unfold trialCost poolCost
  omega

theorem trialCost_small (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ c ≤ cost (i+2), trialCost (cost (i+2)) c ≤ 2^(i/d) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (cost_log_small (3*d) (9*d+2))
  filter_upwards [eventually_ge_atTop n] with i hi
  intro c hc
  refine (trialCost_upper (by unfold cost;positivity) hc).trans ?_
  rw [cost,show (512:ℕ) = 2^9 by decide,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hd).mpr
  have := hn (i+2) (by omega)
  linarith only [this]

theorem index_cost (i : ℕ) : i ≤ cost i := by
  have := (rank_pair i).1
  exact (lg_hi i).le.trans (Nat.pow_le_pow_right (by decide)
    (by unfold costLog;omega : lg i+1 ≤ costLog i))

theorem book_size (v : Kit H) (ha : a+1 ≤ costLog i) (hc : c ≤ i) :
    v.book.RemoteSize a c (cost i) := by
  constructor
  · have hp : 2^a+1 ≤ cost i := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by decide) ha)
      rw [pow_succ]
      have := (Bits.one a).le
      omega
    exact (Bits.mono (n := v.book.D a) (k := 2^a+1)
      (v.small_digits.place_upper a).le hp)
  exact fun j hj => (v.radix_cost _).mono (cost_mono (hj.le.trans hc))

theorem book_size_back (v : Kit H) :
    ∀ᶠ i in atTop, ∀ a ≤ back (i+2), ∀ c ≤ i+2,
      v.book.RemoteSize a c (cost (i+2)) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp back_low
  filter_upwards [eventually_ge_atTop n] with i hi
  intro a ha c hc
  have := ha.trans (hn (i+2) (by omega))
  exact book_size v (by unfold costLog;omega) hc

end
end Erdos1183.Word.Layout
