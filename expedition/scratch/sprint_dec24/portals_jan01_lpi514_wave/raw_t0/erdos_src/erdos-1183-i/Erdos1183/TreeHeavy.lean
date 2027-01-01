import Erdos1183.TreeBatches

/-! Explicit margins at heavy stops. The loss in the qualifying source
threshold equals the source list bits plus the element count bits up to
a fixed additive constant. -/

namespace Erdos1183.Tree.Incoming
open Finset Erdos1183.Tree.Dyadic Terminal
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {S : Finset ℕ} {L m g p k B Q h t : ℕ} {e₀ : ℕ → ℕ}
    {R : Board α β κ Ω ι} {v : Stage α}

def stopRate (t : ℕ) := 16*t
def peakCut (B m t : ℕ) := m / sliceBase B (stopRate t)
def expense (g p : ℕ) := bits (g+2) p + (g+2) + 6
def retained (k g p : ℕ) := k-expense g p

theorem stop_margin (ht : 0 < t) (hm : stopRate t ≤ m) (hk : m/t ≤ k) :
    4*(units m (stopRate t)+2) ≤ k := by
  refine le_trans ?_ hk
  apply (Nat.le_div_iff_mul_le ht).mpr
  rw [Nat.mul_right_comm]
  exact units_pay (d := stopRate t) (Nat.mul_pos (by decide) ht) hm
    (by unfold stopRate;omega)

theorem expense_ge (g p : ℕ) : g+8 ≤ expense g p := by unfold expense;omega

namespace Shape
variable (s : Shape S m B (stopRate t))

include s in
theorem peaks_pos (ht : 0 < t) : 0 < peakCut B m t := by
  have hh := s.positive (Nat.mul_pos (by decide) ht)
  unfold Dyadic.threshold at hh
  unfold peakCut
  omega

omit [DecidableEq α] in
theorem limits (ht : 0 < t)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → weight wt I ∈ S)
    (hQ : 0 < Q) (hc : Q*Q ≤ h)
    (ha : ∀ d, 0 < d → AntichainBound wt d Q h (peakCut B m t) p) :
    Limits wt Q h (peakCut B m t) (s.g+2) p := by
  refine ⟨hw,hQ,s.peaks_pos ht,hc,by omega,?_,ha⟩
  have := (rank_count hw hs).trans s.ranks
  rw [pow_add]
  omega

theorem batch (ht : 0 < t) (hm : stopRate t ≤ m) (hk : m/t ≤ k)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → weight wt I ∈ S)
    (hQ : 0 < Q) (hc : Q*Q ≤ h)
    (ha : ∀ d, 0 < d → AntichainBound wt d Q h (peakCut B m t) p)
    (hl : 2^k ≤ (ideals α).card) (hu : (ideals α).card < 2^(k+1))
    (hcost : expense s.g p ≤ units m (stopRate t)) :
    Batch wt Q h (peakCut B m t) (s.g+2) p (retained k s.g p) k := by
  have hh := stop_margin ht hm hk
  have he := expense_ge s.g p
  refine (s.limits ht hw hs hQ hc ha).batch (v := k-(s.g+2)-6) hl hu ?_ (by omega) ?_
  · unfold retained
    unfold expense at *
    omega
  · exact (s.all_low (Nat.mul_pos (by decide) ht) hw hs).trans (two_mono (by omega))

end Shape

noncomputable def logCopies (P : Node α) := Nat.log 2 P.copies

theorem stop_count (hv : R.Reached v) (hs : ¬R.F.Light v.P R.wt) :
    Nat.log 2 (v.P.length R.wt) / R.F.stop ≤ logCopies v.P ∧
    logCopies v.P * R.F.c ≤ Nat.log 2 (v.P.length R.wt) := by
  refine ⟨Nat.le_log_of_pow_le (by decide) (le_of_not_ge hs),?_⟩
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 v.P.copies_pos.ne') _).trans hv.count

theorem stopped (hp : R.Pending e₀ L v) (hs : ¬R.F.Light v.P R.wt)
    (hm : stopRate R.F.stop ≤ Nat.log 2 (v.P.length R.wt))
    (s : Shape (v.P.shifts R.wt) (Nat.log 2 (v.P.length R.wt)) B (stopRate R.F.stop))
    (hQ : 0 < Q) (hc : Q*Q ≤ h)
    (ha : ∀ d, 0 < d → AntichainBound (v.P.carrywt R.wt) d Q h
      (peakCut B (Nat.log 2 (v.P.length R.wt)) R.F.stop) p)
    (hcost : expense s.g p ≤ units (Nat.log 2 (v.P.length R.wt)) (stopRate R.F.stop)) :
    Batch (v.P.carrywt R.wt) Q h (peakCut B (Nat.log 2 (v.P.length R.wt)) R.F.stop)
      (s.g+2) p (retained (logCopies v.P) s.g p) (logCopies v.P) := by
  refine s.batch R.F.positive.2.2.2.2.2.2 hm (stop_count hp.reached hs).1
    (v.P.carrywt_pos R.pos) Node.carry_mem hQ hc ha ?_ ?_ hcost
  · rw [← Node.copy_count]
    exact Nat.pow_log_le_self 2 v.P.copies_pos.ne'
  · rw [← Node.copy_count]
    exact Nat.lt_pow_succ_log_self (by decide) _

end Erdos1183.Tree.Incoming

