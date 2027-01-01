import Erdos1183.TreeClockMoment

/-! Word-level entry to the finite transfer. The candidate need
only supply tests on legal, cheap addresses that pass the finite
catalogue. All moment costs and exponent ranges have fixed formulas. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Terminal Terminal.Run Growth Growth.Design Word Remote
open Erdos1183.Tree.Dyadic Incoming Filter
open scoped Classical BigOperators
noncomputable section

variable {β κ Ω ι : Type} {H B n m L N J : ℕ}
    {F : Profile B} {A : Setup F} {v : Kit H} {C : Catalogue β κ Ω ι}
    {e₀ : ℕ → ℕ} {ω : Ω} {w : ℕ → Bool} {b : Bool} {f : ℕ → ℕ → ℝ} {rate : ℝ}
    {r : Address}

structure Packet (t : A.Moment H r.n J) (v : Kit H) (m : ℕ)
    (w : ℕ → Bool) (b : Bool) : Prop where
  active : t.active.checked v m r w b
  stop : t.stop.checked v m r w b
  extra : t.stop.plan.Extra v m (r.sites w b)
  grid : ∀ i ≥ t.stop.l, t.stop.recipe.GridTests i t.stop.K t.stop.A.V
    (v.book.W m t.stop.e) (r.sites w b)
  far : ∀ j, lg r.n/F.stop ≤ j → j*F.c ≤ lg r.n →
    ShortClaims v (r.sites w b) (r.n-1) B m t.stop.e t.stop.a t.stop.b t.stop.k t.stop.recipe.F
      j t.stop.plan.loss t.stop.C

structure Tested (A : Setup F) (v : Kit H) (m : ℕ) (C : Catalogue β κ Ω ι)
    (e₀ : ℕ → ℕ) (N L : ℕ) (ω : Ω) (w : ℕ → Bool) (f : ℕ → ℕ → ℝ) : Prop where
  enough : A.rate ≤ L
  top : idx (N+1) < m
  roof : N < v.book.D (m-1)
  tests : ∀ r b, Address.Eligible F e₀ N L w b f r → C.Passes ω r →
    ∃ J, ∃ t : A.Moment H r.n J, Packet (r := r) t v m w b

theorem Tested.program (h : A.Tested v m C e₀ N L ω w f) (hr : (2:ℝ)^L ≤ rate) :
    Program v m A.heavy.Q F C e₀ N L ω w f rate := by
  have hh : (A.rate:ℝ) ≤ rate := le_trans
    (by exact_mod_cast h.enough.trans (Nat.lt_two_pow_self.le : L ≤ 2^L)) hr
  constructor
  · intro r b he hp
    obtain ⟨J,t,ht⟩ := h.tests r b he hp
    exact ⟨t.active,ht.active,A.cut,(t.charge hh).1⟩
  intro r b he hp j hj hu
  obtain ⟨J,t,ht⟩ := h.tests r b he hp
  have hn : r.n ≤ N+1 := (Nat.le_add_left _ _).trans (he.inside _ he.start)
  have hm : idx r.n < m := (lg_mono (lg_mono hn)).trans_lt h.top
  refine ⟨t.stop,ht.stop,rfl,t.pay,t.horizon v hm,ht.extra,ht.grid,?_,ht.far j hj hu,
    (t.charge hh).2.1,(t.charge hh).2.2⟩
  intro x hx
  obtain ⟨u,hu,i,hi,rfl⟩ := Address.region_mem.mp (mem_filter.mp hx).1
  exact (Nat.le_of_lt_succ ((Nat.add_lt_add_left hi _).trans_le (he.inside _ hu))).trans_lt h.roof

theorem Tested.contract (h : A.Tested v m C e₀ N L ω w f) (hr : (2:ℝ)^L ≤ rate)
    {g : ℕ → ℕ → ℝ} (hg : ∀ x n, f x n ≤ g x n) :
    Contract F C e₀ N L ω w g 2 rate := ((h.program hr).majorant hg).contract

end
end Erdos1183.Tree.Compare.Clock.Setup
