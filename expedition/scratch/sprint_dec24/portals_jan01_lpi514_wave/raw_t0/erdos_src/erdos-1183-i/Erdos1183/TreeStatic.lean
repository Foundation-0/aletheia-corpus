import Erdos1183.TreeFirstGrid

/-! Static inputs at an eligible physical address. Each applies
simultaneously to the two terminal recipes. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Terminal Terminal.Run Growth Growth.Design Word Remote Incoming
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f g : ℕ → ℕ → ℝ}
    {H B n m N k L Q τ J C : ℕ} {v : Kit H} {r : Address} {S : Finset ℕ}
    {F : Profile B} {A : Setup F} {D : Recipe.Tuning} {w : ℕ → Bool} {b : Bool}

def Thin (v : Kit H) (m τ : ℕ) (r : Address) (w : ℕ → Bool) (b : Bool) :=
  r.Sparse v.book m (seedExact τ (idx r.n)) (r.sites w b) (uAt r.n*lg r.n)

structure Static (A : Setup F) (v : Kit H) (m τ : ℕ) (r : Address)
    (w : ℕ → Bool) (b : Bool) : Prop where
  scales : A.Open H τ r.n
  start : 0 ∈ r.shifts
  firm : r.Padded (r.sites w b) (v.book.D (padAt r.n)) (Rect.firm (padAt r.n))
  sparse : Thin v m τ r w b
  brief : ∀ y ∈ r.shifts, A.Brief r.n (colour w b (r.x+y) r.n)

theorem ready_aux {u w e d l a b j : ℕ}
    (z : Good H R.B R.F.c n u w e d) (hd : D.Large n u w l)
    (hn : n = s.P.length R.wt) (hp : R.Pending e₀ L s)
    (hc : CubeFree (colour R.word R.color s.P.base (s.P.length R.wt)) u)
    (ht : Padded s.P R.wt (v.book.D d) (pad d))
    (hf : Few v.book m e s.P R.wt (pad d))
    (hy : (s.label R.wt).Tiny R.word R.color j l) (hj : j ≤ lg n/D.A)
    (hr : (z.plan hd a b k C).LocalChecks v m
      ((s.label R.wt).sites R.word R.color) u D.V) :
    BandPlan.Ready R (z.plan hd a b k C) v m ((s.label R.wt).sites R.word R.color) s
      u D.V D.C (u^3) u :=
  ⟨⟨hn,Address.actual hp.reached,ht,hf,fun y hh => Many.SmallFree.mono (hy y hh) hj⟩,
    hd.grid hd.pos le_rfl z.budget le_rfl,hc,hr⟩

namespace Static
variable {W : Setup R.F}
    (h : Static W v m τ (s.label R.wt) R.word R.color)
include h

theorem few (hp : R.Pending e₀ L s) :
    Few v.book m (seedExact τ (idx (s.label R.wt).n)) s.P R.wt
      (uAt (s.label R.wt).n*lg (s.label R.wt).n) := by
  have hl := h.scales.light
  exact Address.Sparse.few h.sparse hp (Address.actual hp.reached)
    (Nat.mul_pos hl.pos (hl.pos.trans_le (digits hl)))

theorem ready (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (t : W.Moment H (s.label R.wt).n J)
    (hd : D.Large (s.label R.wt).n (uAt (s.label R.wt).n)
      (wAt (s.label R.wt).n) (W.lower (s.label R.wt).n))
    (ha : W.peakSize (s.label R.wt).n ≤ lg (s.label R.wt).n/D.A)
    (hr : ((t.good J t.fresh t.before).plan hd (Time.back (idx (s.label R.wt).n-2))
      (idx (s.label R.wt).n-2) W.k W.C).LocalChecks v m
        ((s.label R.wt).sites R.word R.color) (uAt (s.label R.wt).n) D.V) :
    BandPlan.Ready R ((t.good J t.fresh t.before).plan hd
      (Time.back (idx (s.label R.wt).n-2)) (idx (s.label R.wt).n-2) W.k W.C)
      v m ((s.label R.wt).sites R.word R.color) s
      (uAt (s.label R.wt).n) D.V D.C ((uAt (s.label R.wt).n)^3) (uAt (s.label R.wt).n) := by
  have z := t.good J t.fresh t.before
  have hx := Address.actual hp.reached
  have hy := padded_of_firm h.firm
  have ht := stronger hg hp hz (z.hidden.trans z.exact_le) z.enough z.sparse
    (z.small hd) hd.pos (digits hd) (h.firm.node hx) (h.few hp) (Time.exacted J)
  exact ready_aux z hd rfl hp (padded_cube hy h.start h.scales.cubes)
    (hy.node hx) ht h.brief ha hr

end Static
end
end Erdos1183.Tree.Compare.Clock.Setup

