import Erdos1183.TreeStopScale

/-! Product-grid and row tests needed only if the carry is large.
The exponent in the remote estimates is the logarithm of the actual
copy count. All numerical bounds are independent of that exponent. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal Terminal.Neighbourhood Terminal.Run Remote Incoming Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H B c Q i t n : ℕ} {v : Kit H} {S : Finset ℕ}

structure StopPlan (u : BandPlan H B c P) (v : Kit H) (m t : ℕ) where
  ratio : ℕ
  M : ℕ
  T : ℕ
  L : ℕ
  A : ℕ
  i : ℕ
  a : ℕ
  l : ℕ
  k : ℕ
  C : ℕ
  pos : 0 < ratio
  peaks : P.b = peakCut ratio (Nat.log 2 P.N) t
  grid : GridScale M T L A i
  bound : L ≤ ratio*Nat.log 2 P.N
  save : gridLoss i (lossBits i u.g) T ≤ L
  slow : (u.g+1)^2*(gridLoss i (lossBits i u.g) T+1)*sliceBase ratio (stopRate t)
    ≤ Nat.log 2 P.N
  depth : sliceStart ratio (stopRate t) ≤ u.g
  window : Horizon v m u.e a l P.N
  floor : Floor P.N C (fibreCost k 1) u.g u.loss u.e
  many : 10*(u.loss+limit B P.N+2) ≤ Nat.log 2 P.N/t

namespace StopPlan
variable {u : BandPlan H B c P} (r : StopPlan u v m t)

include r

theorem peak_bound (ht : 0 < t) :
    P.b ≤ Nat.log 2 P.N/stopRate t := by
  rw [r.peaks,peakCut]
  have hh : 0 < stopRate t := Nat.mul_pos (by decide) ht
  refine Nat.div_le_div_left ?_ hh
  have hj : 0 < sliceFactor r.ratio (stopRate t) := (slice_base_bounds r.pos hh rfl rfl).1
  exact (Nat.le_mul_of_pos_left (stopRate t) (by decide : 0 < 20)).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < 3*sliceStart r.ratio (stopRate t)+25)).trans
      (Nat.le_mul_of_pos_right _ hj))

theorem scale (ht : 0 < t) : stopRate t ≤ Nat.log 2 P.N := by
  have hb := r.peak_bound ht
  have hp := u.valid.positive
  exact Nat.le_of_not_lt fun h => by rw [Nat.div_eq_of_lt h] at hb;omega

theorem enough (ht : 0 < t) : 2*P.b+u.loss ≤ Nat.log 2 P.N/t := by
  have hh := stop_margin ht (r.scale ht) le_rfl
  have hp := r.peak_bound ht
  have hm := r.many
  unfold Dyadic.units at hh
  omega

def shape (r : StopPlan u v m t) (hs : S.card ≤ 2^u.g) (hg : GridTests S r.M r.T r.L) :
    Shape S (Nat.log 2 P.N) r.ratio (stopRate t) :=
  ⟨u.g,r.M,r.T,r.L,r.A,r.i,r.pos,hs,r.grid,r.bound,hg,r.save,r.slow,r.depth⟩

end StopPlan
end
end Erdos1183.Tree.Compare.BandPlan

