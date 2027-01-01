import Erdos1183.CleanLidLift
import Erdos1183.TimePrepared

/-!
The geometric spacing of active slots also controls the entire
bill of revealed slope residues. The bound is uniform in the later
epoch and its depth of disclosure.
-/
namespace Erdos1183.Growth.Design
open Finset Filter Time Word Word.Layout.Rows
open scoped Classical
noncomputable section

variable {H i j k e : ℕ}

def residue (H i j : ℕ) := if j ≤ i ∧ On H j then cost j else 0

theorem residue_pos (h : 0 < residue H i j) :
    j ≤ i ∧ Mark j ∧ residue H i j = cost j := by
  unfold residue at *
  split at h
  next hh =>
    exact ⟨hh.1,hh.2.2,ite_eq_left hh⟩
  omega

theorem residue_sum (H i g : ℕ) : ∑ j ∈ range g, residue H i j ≤ 2*cost i := by
  have hm (j k : ℕ) (hj : j < k) (ha : 0 < residue H i j) (hb : 0 < residue H i k) :
      2*residue H i j ≤ residue H i k := by
    obtain ⟨_,ha,ea⟩ := residue_pos ha
    obtain ⟨_,hb,eb⟩ := residue_pos hb
    rw [ea,eb,cost,cost,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by
      have := ha.gap hb hj
      have := order_mono hj.le
      unfold costLog
      omega)
  rcases sum_doubling _ hm g with h|⟨j,_,hp,hh⟩
  · exact h.le.trans (Nat.zero_le _)
  obtain ⟨hj,_,he⟩ := residue_pos hp
  rw [he] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (cost_mono hj))

def extraBits (i : ℕ) := (rank i+1)^6 * budget i

set_option exponentiation.threshold 260 in
theorem cost_fits : ∀ᶠ i in atTop, 2*cost i ≤ (rank i+1)^5 * budget i := by
  filter_upwards [budget_base,rank_large.eventually (eventually_ge_atTop (2^258))]
    with i h hb
  calc
    2*cost i = (2^257*(2^order i)^4)*2^rank i := by
      rw [cost,costLog,← pow_mul,← pow_add,← pow_add,← pow_succ']
      congr 1
      omega
    _ ≤ (2^257*(2^order i)^4)*(2*budget i) := Nat.mul_le_mul_left _ h
    _ = (2^258*(2^order i)^4)*budget i := by
      rw [show (2:ℕ)^258 = 2^257*2 from pow_succ 2 257]
      ac_rfl
    _ ≤ _ := by
      rw [show (rank i+1)^5 = (rank i+1)*(rank i+1)^4 from pow_succ' _ _]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hb.trans (Nat.le_succ _))
        (Nat.pow_le_pow_left ((rank_lower _).trans (Nat.le_succ _)) _))

namespace Kit
variable (v : Kit H)

theorem detail_bits (e i j : ℕ) :
    Bits (detail v.book e i j (pad i+1) (pad i)) (residue H i j + (12*(i+3)+18)) := by
  have hm : Bits (pad i) (i+2) := length_bits le_rfl
  have hw : Window (pad i+1) (pad i) (i+3) := ⟨hm.succ,hm.mono (Nat.le_succ _)⟩
  unfold detail
  split
  · refine Bits.mul ?_ hw.digit
    split
    · rename_i hj
      by_cases ha : On H j
      · rw [residue,ite_eq_left ⟨hj,ha⟩]
        exact v.radix_cost j
      rw [not_not.mp (mt (v.hidden_iff j).mp ha)]
      exact Bits.one _
    exact Bits.one _
  exact Bits.one _

theorem supplement_bits (e i : ℕ) :
    Bits ((pad i+1)*supplement v.book e i (border i) (pad i+1) (pad i))
      (i+3+(2*cost i + border i*(12*(i+3)+18))) := by
  have hh := Bits.prod (S := range (border i)) (b := fun j => residue H i j + (12*(i+3)+18))
    (fun j _ => v.detail_bits e i j)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hh
  exact (length_bits (i := i) (n := pad i) le_rfl).succ.mul
    (hh.mono (Nat.add_le_add_right (residue_sum ..) _))

theorem supplement_price : ∀ᶠ i in atTop, ∀ e,
    Bits ((pad i+1)*supplement v.book e i (border i) (pad i+1) (pad i)) (extraBits i) := by
  filter_upwards [cost_fits,budget_strong 64 3,rank_large.eventually (eventually_ge_atTop 1)]
    with i hc hb hr
  intro e
  have hh : border i ≤ (i+1)^2 := by
    have ht : lg i ≤ i := Nat.log_le_self ..
    unfold border
    nlinarith only [Nat.mul_le_mul_left i ht]
  have hv : i+3 + border i*(12*(i+3)+18) ≤ budget i := by
    refine le_trans ?_ hb
    nlinarith only [Nat.mul_le_mul_right (12*(i+3)+18) hh,Nat.zero_le i,
      Nat.zero_le (i^2),Nat.zero_le (i^3)]
  have he : budget i ≤ (rank i+1)^5 * budget i :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hm := Nat.mul_le_mul_right ((rank i+1)^5 * budget i) (show 2 ≤ rank i+1 by omega)
  refine (v.supplement_bits _ _).mono ?_
  rw [extraBits,pow_succ',mul_assoc]
  omega

end Kit
end
end Erdos1183.Growth.Design
