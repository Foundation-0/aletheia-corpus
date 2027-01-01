import Erdos1183.TreeDiscard
import Erdos1183.TerminalSliceChoice
import Erdos1183.TerminalOptional

/-! Three uses of one family of local tests. The flat-antichain
threshold is fixed before sampling any rows, using the upper bound
on the AP cap and the target slice cost. -/

namespace Erdos1183.Tree.Dyadic
open Finset Nest Terminal
open scoped Classical BigOperators

variable {S : Finset ℕ} {m c r t n a p A x : ℕ}
    {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] {wt : α → ℕ}

structure Local (S : Finset ℕ) (m : ℕ) where
  B : ℕ
  K : ℕ
  q : ℕ
  M : ℕ
  T : ℕ
  L : ℕ
  B' : ℕ
  i : ℕ
  D : ℕ
  j : ℕ
  pos : 0 < B
  grid : GridScale M T L B' i
  bound : L ≤ B*m
  loss : gridLoss i D T ≤ L
  chains : K ≤ spanAt (2*j)
  prod : ProductBound (splitGap (2*j)+1) (2*L+1) q D
  tests : ProductTests S q M T L
  free : RectangleFree S K

def threshold (B c m : ℕ) := 2*(m / sliceBase B c)

namespace Local
variable (g : Local S m)

def cap := 2*g.L*g.K

def Ready (c r : ℕ) : Prop :=
  0 < c ∧ m ≤ c*r ∧
  (g.j+1)^2*(gridLoss g.i g.D g.T+1)*sliceBase g.B c ≤ m ∧
  sliceStart g.B c ≤ g.j

theorem slice (h : g.Ready c r) :
    ∃ d C, SliceScale (2*g.L) g.K g.q g.M g.T g.L g.B' g.i g.D
      (2*sliceStart g.B c) (2*g.j) d C (threshold g.B c m) ∧
      Terminal.sliceCost (2*g.L) d g.i g.D g.T g.L (2*sliceStart g.B c) (2*g.j) ≤ 2^r := by
  obtain ⟨hc,hr,hslow,hn⟩ := h
  obtain ⟨d,C,b,hsc,hb,hs⟩ := slice_scale g.pos hc hr g.grid g.bound g.loss hslow hn g.chains g.prod
  have hv := (slice_base_bounds g.pos hc rfl rfl).2.1
  have ht : threshold g.B c m ≤ 2*b := by
    unfold threshold
    apply Nat.mul_le_mul_left
    exact (Nat.div_le_div_right hb).trans (Nat.mul_div_cancel_left _ hv).le
  refine ⟨d,C,{hsc with peaks := ?_},hs⟩
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)) _) hsc.peaks

theorem threshold_pos (h : g.Ready c r) : 0 < threshold g.B c m := by
  have hv := (slice_base_bounds g.pos h.1 rfl rfl).2.1
  have hh : sliceBase g.B c ≤ m :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans h.2.2.1
  exact Nat.mul_pos (by decide) (Nat.div_pos hh hv)

theorem same_time (h : g.Ready c r) (hw : ∀ x, 0 < wt x)
    (hs : ∀ I, IsIdeal I → x+weight wt I ∈ S) (t : ℕ) :
    (lowTime (HighFamily wt (threshold g.B c m)) t).card ≤ 2^r := by
  obtain ⟨d,C,hsc,hc⟩ := g.slice h
  exact (hsc.low_time g.tests g.free hw hs t).trans hc

theorem optional (h : g.Ready c r) (hw : ∀ x, 0 < wt x)
    (hs : ∀ I, IsIdeal I → x+weight wt I ∈ S) : Cap α g.cap := by
  obtain ⟨d,C,hsc,_⟩ := g.slice h
  exact hsc.optional_cap g.tests g.free hw hs

theorem regular (h : g.Ready c r) (hw : ∀ x, 0 < wt x)
    (hs : ∀ I, IsIdeal I → x+weight wt I ∈ S)
    (hn : weight wt univ+1 = n) (ha : g.cap ≤ 2^a)
    (hp : 0 < a) (hr : 2^17*r ≤ a)
    (hu : Active.Starts S (threshold g.B c m) (block a) (ratio p)) :
    Regular α n g.cap a p (2^r) := by
  obtain ⟨d,C,hsc,hc⟩ := g.slice h
  refine ⟨trace_cap le_rfl hr,?_⟩
  rw [← hn]
  exact Active.valid_exception hsc g.tests g.free hu
    (by unfold ratio;positivity) (by unfold volume;positivity)
    hw hs (g.optional h hw hs) (block_long ha hp)
    (by unfold block;positivity) (g.threshold_pos h) hc

end Local
end Erdos1183.Tree.Dyadic


