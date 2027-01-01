import Erdos1183.TreeSheet

/-! Evaluate the bounded-step theorem on a genuine pending vertex
using the full-key tests, before making any expansion. -/

namespace Erdos1183.Tree.Compare.BandPlan
open Finset Terminal Terminal.Giant Terminal.Run Remote Incoming Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {P : Recipe} {m L H B c Q i j k g z : ℕ} {v : Kit H} {S : Finset ℕ}

def Extra (u : BandPlan H B c P) (v : Kit H) (m : ℕ) (S : Finset ℕ) :=
  ∀ i, ∀ hi : i ∈ P.bands,
    FullCross (P.plan i) (u.valid.scope hi) S (v.book.W m u.e)

namespace AtNode
variable {u : BandPlan H R.B R.F.c P} (t : AtNode R u v m S s)
include t

theorem evidence (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s) (ht : u.Checks v m S)
    (hx : u.Extra v m S) :
    Evidence u.valid s.P R.wt (u.valid.ready v m u.top u.reach).frame u.cap := by
  refine ⟨t.length,u.gap,u.valid.frame v m u.slots u.reach,R.pos,
    (t.size hg hp hz).trans ((Nat.le_add_left _ _).trans (u.room.trans u.valid.q)),
    fun d hd _ => t.lower hp d hd,fun _ hi => t.band hg hp hz ht hi,?_⟩
  intro i hi
  have hu := truncate hg hp hz (u.hidden.trans u.exact_le) (t.length ▸ u.enough)
  have ha := hp.reached.feasible.homogeneous.trans (filter_subset _ _)
  exact cross_transfer u.valid hi u.level u.exact_le u.gap u.reach
    (Recipe.place_bound v u.valid.node u.level u.enough) (Recipe.alias_bound hu ha) (hx i hi) t.actual

theorem close (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s) (ht : u.Checks v m S)
    (hx : u.Extra v m S)
    (hprice : ((8*P.coefficient:ℕ):ℝ) ≤ R.rate+1)
    (hs : ShortShare s.P R.wt P.Q P.h P.b g j z k)
    (hr : bits g j+2 ≤ P.w) : R.Closed s := by
  have hc : Clear (global v (min m u.top) u.e) s.P R.wt Q :=
    universal_clear v hg hp hz (min_le_left _ _) u.hidden
  apply hg.linear hprice
  exact (t.evidence hg hp hz ht hx).stop hs (u.valid.comp.trans u.valid.cap)
    (Dyadic.two_mono hr) u.reach ((P.power (by decide : 48 ≤ 200)).trans u.reach) hc

end AtNode
end
end Erdos1183.Tree.Compare.BandPlan
