import Erdos1183.TreeClockAddress

/-! Physical word tests for one address. The tests do not quantify
over weighted orders. They are common to all realizations of the
same address, colour and band clocks. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Terminal Terminal.Neighbourhood Terminal.Run Growth Growth.Design Word Remote Incoming
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {H B c n u w e d l m L a b k C K V p : ℕ} {v : Kit H} {A : Recipe.Tuning}
    {r : Address}

structure Tests (r : Address) (word : ℕ → Bool) (color : Bool) (v : Kit H)
    (z : Good H B c n u w e d) (h : A.Large n u w l) (m a b k C K p : ℕ) : Prop where
  cube : CubeFree (Dyadic.colour word color r.x r.n) p
  pad : r.Padded (r.sites word color) (v.book.D d) (Clock.pad d)
  sparse : r.Sparse v.book m e (r.sites word color) (u*lg n)
  tiny : r.Tiny word color (lg n/A.A) l
  rows : (z.plan h a b k C).LocalChecks v m (r.sites word color) K A.V

namespace Tests
variable {z : Good H R.B R.F.c n u w e d} {h : A.Large n u w l}
    (t : Tests (s.label R.wt) R.word R.color v z h m a b k C K p)
include t

theorem few (hp : R.Pending e₀ L s) : Few v.book m e s.P R.wt (u*lg n) :=
  t.sparse.few hp (Address.actual hp.reached) (Nat.mul_pos h.pos (h.pos.trans_le (digits h)))

theorem ready (hn : n = s.P.length R.wt) (hp : R.Pending e₀ L s)
    (hK : 0 < K) (hk : K ≤ u) (hc : p ≤ u) :
    BandPlan.Ready R (z.plan h a b k C) v m ((s.label R.wt).sites R.word R.color) s
      K A.V A.C (u^3) p := by
  have ha := Address.actual hp.reached
  obtain ⟨j,hj,hh⟩ := t.few hp
  refine ⟨⟨hn,ha,t.pad.node ha,⟨_,hj,hh.trans (enough h z)⟩,t.tiny⟩,
    h.grid hK hk z.budget hc,t.cube,t.rows⟩

theorem grid (hn : n = s.P.length R.wt) (hp : R.Pending e₀ L s)
    (hK : 0 < K) (hk : K ≤ u) (hc : p ≤ u)
    (ht : ∀ i ≥ l, (A.atSize n u w l).GridTests i K A.V (v.book.W m e)
      ((s.label R.wt).sites R.word R.color)) :
    GridTests (s.P.shifts R.wt) (side u (lg n)) (depth u (lg n)) (A.B*lg n) := by
  have hh := t.ready hn hp hK hk hc
  refine hh.node.grid hp ht hK (side_upper h) (side_room h)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < (4:ℕ))) ?_
  obtain ⟨j,hj,hj'⟩ := t.few hp
  exact ⟨_,hj,hj'.trans (labels h)⟩

end Tests
end
end Erdos1183.Tree.Compare.Clock
