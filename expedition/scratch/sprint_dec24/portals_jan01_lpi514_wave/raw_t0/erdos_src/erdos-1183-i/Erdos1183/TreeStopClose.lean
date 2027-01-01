import Erdos1183.TreeStopInputs

/-! The two incoming regimes at a pending vertex. Large-step
sources use the filtered word tests. A large share of small-step
sources uses the same clocks and geometry as the high branch. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal Terminal.Run Terminal.Neighbourhood Remote Incoming Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H : ℕ} {v : Kit H} {S : Finset ℕ}

structure StopTests (R : Board α β κ Ω ι) {u : BandPlan H R.B R.F.c P}
    (r : u.StopPlan v m R.F.stop) (S : Finset ℕ) (s : Tree.Stage α) : Prop where
  node : AtNode R u v m S s
  check : u.Checks v m S
  extra : u.Extra v m S
  grid : GridTests (s.P.shifts R.wt) r.M r.T r.L
  anti : ∀ d, 0 < d → AntichainBound (s.P.carrywt R.wt) d P.Q P.h P.b P.p
  fit : ∀ x ∈ S, x < v.book.D (m-1)
  claims : Claims v S (weight R.wt s.P.active) R.B m u.e r.a r.l (activeBound R.B P.N)
    r.k (logCopies s.P) u.loss r.C

namespace StopTests
variable {u : BandPlan H R.B R.F.c P} {r : u.StopPlan v m R.F.stop}
    (t : StopTests R r S s)
include t

theorem attained (hp : R.Pending e₀ L s) (hl : ¬ R.F.Light s.P R.wt) :
    Nat.log 2 P.N/R.F.stop ≤ logCopies s.P := by
  rw [t.node.length]
  exact (stop_count hp.reached hl).1

theorem batch (hp : R.Pending e₀ L s) (hl : ¬ R.F.Light s.P R.wt)
    (hh : (s.P.shifts R.wt).card ≤ 2^u.g) :
    Incoming.Batch (s.P.carrywt R.wt) P.Q P.h P.b (u.g+2) P.p
      (retained (logCopies s.P) u.g P.p) (logCopies s.P) := by
  have ht := R.F.positive.2.2.2.2.2.2
  have hc : u.loss ≤ Nat.log 2 P.N/R.F.stop := by have := r.many;omega
  have h := (r.shape hh t.grid).batch ht (r.scale ht) (t.attained hp hl)
    (s.P.carrywt_pos R.pos) Node.carry_mem u.valid.pos u.valid.height (p := P.p)
  rw [← r.peaks] at h
  refine h t.anti ?_ ?_ (u.expense_small ht hc)
  · rw [← Node.copy_count]
    exact Nat.pow_log_le_self 2 s.P.copies_pos.ne'
  · rw [← Node.copy_count]
    exact Nat.lt_pow_succ_log_self (by decide) _

theorem remote (hp : R.Pending e₀ L s) (hl : ¬ R.F.Light s.P R.wt) :
    Nonempty (Tested v s.P R.wt R.B m u.e u.g r.k (logCopies s.P) u.loss r.C) := by
  refine ⟨⟨S,r.a,r.l,activeBound R.B P.N,t.node.actual,t.fit,?_,?_,?_,?_,t.claims⟩⟩
  · rw [t.node.length]
    exact active_width hp
  · rw [← t.node.length]
    exact r.window
  · rw [← t.node.length]
    exact r.floor
  · rw [← t.node.length]
    exact r.many.trans (t.attained hp hl)

theorem close (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hl : ¬ R.F.Light s.P R.wt)
    (hz : fees (global v m R.F.c) R.wt P.Q s ≤ R.cross s)
    (h₁ : (quoteCost r.C (fibreCost r.k 1):ℝ) ≤ R.rate+1)
    (h₂ : ((8*P.coefficient:ℕ):ℝ) ≤ R.rate+1) :
    R.Closed s := by
  have hh := t.node.size hg hp hz
  have hb := t.batch hp hl hh
  have hr := (r.enough R.F.positive.2.2.2.2.2.2).trans (t.attained hp hl)
  obtain ⟨ht⟩ := t.remote hp hl
  have hs := short_share hg hp hl hz u.hidden h₁ hh hb (u.cost hh) hr ht
  exact t.node.close hg hp hz t.check t.extra h₂ ⟨hb,hs⟩ u.price_bits

end StopTests
end
end Erdos1183.Tree.Compare.BandPlan

