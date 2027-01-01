import Erdos1183.TerminalAnchorRates
import Erdos1183.PriceFast
import Erdos1183.TimeOpen

/-! Numerical payment of the four-hit channel bill. All estimates
hold uniformly for worlds with a fixed first slot. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open scoped Classical
noncomputable section

variable {H i n q : ℕ}

theorem q_bits (v : Kit H) (i : ℕ) :
    Bits (v.book.slot i).q (816*stretch i+2) := by
  change Bits (v.pane i).q _
  by_cases hi : On H i
  · rw [v.opened hi]
    exact (v.large _ hi.1).qbound (v.large _ hi.1).datum
  rw [v.shut hi]
  exact Bits.one _

theorem small_base : ∀ᶠ i in atTop, back i ≤ scaleLog i ∧ back i ≤ prior i := by
  filter_upwards [back_low,rank_strong 128 1,prior_span,
    prior_large.eventually (rank_weak 1 1)] with i h hr hp hw
  simp only [pow_one,one_mul] at hr hw
  unfold scaleLog
  omega

theorem invoice_bits (v : Kit H) (hb : back i ≤ scaleLog i) :
    Bits (v.book.invoice (back i) i) (817*stretch i+3*i+i^2+6) := by
  have hd : Bits (v.book.D (back i)) (stretch i+1) :=
    Bits.mono (n := v.book.D (back i)) (k := 2^back i+1)
      (v.small_digits.place_upper _).le (Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb) _)
  have h8 : Bits 8 3 := le_rfl
  have h := (h8.mul ((q_bits v i).mul
    (h8.pow_le (v.dimension_bound i)))).mul hd
  exact (h.mul ((Bits.refl _).mono (v.total_dim i))).mono (by omega)

theorem full_cost : ∀ᶠ i in atTop, ∀ d, coeff i d ≤ 2^(budget i*i) := by
  filter_upwards [Growth.period,rank_weak 16384 1] with i h hw
  rw [pow_one] at hw
  intro d
  refine ((Growth.valid _).u_le _).trans (h.trans (Nat.pow_le_pow_right (by decide) ?_))
  rw [width,mul_comm (budget i)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem tag_bits (hn : n ≤ pad i) (hq : q ≤ 2^(4*i)) :
    Bits (tagCount n q) (24*i+16) := by
  have hp := length_bits (i := i) hn
  exact ((hp.mul ((show Bits q (4*i) from hq).mul hp)).pow 4).mono (by omega)

theorem fees (H : ℕ) : ∀ᶠ i in atTop, ∀ P : World, P.H = H → Fees P i := by
  filter_upwards [small_base,Kit.prior_on (H := H),reserve_period,full_cost,paid_soon,
    budget_strong 4194304 2,eventually_gt_atTop 0] with i hb ha hr hf hs ht hi
  intro P hp
  subst H
  change 16384 * (1024 * stretch i) ≤ budget i at hs
  have h₂ : Bits 2 1 := le_rfl
  have hg := invoice_bits P.kit hb.1
  have he : 817*stretch i+3*i+i^2+6 + 1 ≤ budget i/256 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr
    nlinarith only [ht,hs,Nat.zero_le i,Nat.zero_le (i^2),Nat.zero_le (stretch i)]
  refine ⟨ha,hb.2,hr,hf,((hg.mul h₂).mono he).le,?_⟩
  intro n hn q hq
  have hu := (fast_small hi (Nat.le_succ (group i)) hn).2.2
  have hp := (q_bits P.kit (prior i)).mono
    (show 816*stretch (prior i)+2 ≤ 1632*stretch i+2 by
      have := rel_stretch (prior_lt hi).le
      omega)
  have h := (tag_bits hn hq).mul ((hg.mul ((h₂.mul hu).mul (hp.pow 2))).mul h₂)
  apply h.mono
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 256)).mpr
  unfold fastFee
  nlinarith only [ht,hs,Nat.zero_le i,Nat.zero_le (i^2),Nat.zero_le (stretch i)]

end
end Erdos1183.Terminal.Run.Anchor
