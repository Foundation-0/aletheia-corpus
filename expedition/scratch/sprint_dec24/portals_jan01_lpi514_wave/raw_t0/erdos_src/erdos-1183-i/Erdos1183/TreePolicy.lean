import Erdos1183.TreeRoute

/-! A local move on each unpaid reachable stage. The actual successor
label retains its precise history even when multiple vertices have
the same active order and carry. -/

namespace Erdos1183.Tree.Board
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {α β κ Ω ι γ : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    [DecidableEq γ] {v : Stage α} {key : ℕ → γ}
    {K o k : ℕ} {T : Tile}

variable (R : Board α β κ Ω ι)

structure Move (v : Stage α) where
  live : R.Live v
  paid : ∀ label : ℕ → ℕ → Tile → R.Vertex,
    ((live.site.step (R.bad v) (R.F.cover v.P R.wt)).run label).Paid R.wt
      (Rate.error (v.P.length R.wt)) (R.rate+1) (R.cross v)

variable {R}

noncomputable def move (hv : R.Reached v) (s : R.Live v)
    (hs : R.C.Projects (v.P.length R.wt) key)
    (hK : K ≤ 2^s.site.q.a) (ht : (R.C.types (v.P.length R.wt)).card ≤ 2^s.site.q.a)
    (hl : ∀ j ∈ v.P.shifts R.wt, Many.Loads key (interval (v.P.base+j) (v.P.length R.wt)) K)
    (hh : s.site.High (R.bad v) (R.F.cover v.P R.wt) R.rate (R.cross v)) : R.Move v where
  live := s
  paid := by
    intro label
    have hp := hv.passed
    unfold Passed at hp
    have he : ¬ (R.C.system R.F).fails (v.fuel-1+1) (v.label R.wt) R.sample := by
      rwa [hv.successor]
    exact s.site.paid (Catalogue.projected s hv.separated hs v.old hK ht hl) he hh label

variable (R)

structure Policy where
  choose : ∀ v : R.Vertex, ¬R.Closed v.val → R.Move v.val

namespace Policy
variable {R} (p : R.Policy) (u : R.Vertex) (h : ¬R.Closed u.val)

noncomputable def step := (p.choose u h).live.site.step (R.bad u.val) (R.F.cover u.val.P R.wt)

theorem next (ht : T ∈ (p.step u h).grid.chosen o k) :
    R.Reached (u.val.child R.wt T) := by
  let s := (p.choose u h).live
  obtain ⟨hp,hb⟩ := s.site.chosen ht
  exact Reached.down u.property h s hp hb

noncomputable def label (o k : ℕ) (T : Tile) : R.Vertex :=
  if ht : T ∈ (p.step u h).grid.chosen o k then
    ⟨u.val.child R.wt T,p.next u h ht⟩ else u

theorem label_eq (ht : T ∈ (p.step u h).grid.chosen o k) :
    (p.label u h o k T).val = u.val.child R.wt T := by
  rw [label,dite_eq_left ht]

theorem fits : ((p.step u h).run (p.label u h)).Fits R.wt
    (fun v : R.Vertex => v.val.P) (fun v => R.Closed v.val) := by
  refine ⟨?_,?_⟩
  · intro o _ k _ T ht
    exact congrArg Stage.P (p.label_eq u h ht)
  · intro o _ k _ T ht hv
    have hl := (p.choose (p.label u h o k T) hv).live.light
    rw [p.label_eq u h ht] at hl
    exact mem_filter.mpr ⟨ht,hl⟩

noncomputable def graph : Network R.wt R.Vertex where
  state := fun v => v.val.P
  stop := fun v => R.Closed v.val
  r := fun v => Rate.error (v.val.P.length R.wt)
  low := fun _ => Rate.low _
  high := fun _ => Rate.high _
  sep := fun v => v.property.separated
  expand := fun u h => (p.step u h).run (p.label u h)
  fits := p.fits
  meets := fun u h => (p.step u h).meets _
  grows := by
    intro u h o _ k _ T ht
    change 4 * Rate.error _ ≤ Rate.error ((p.label u h o k T).val.P.length R.wt)
    rw [p.label_eq u h ht]
    exact (p.step u h).grows ht R.pos

theorem paid :
    p.graph.Paid R.fee (R.rate+1) (fun v => R.cross v.val) :=
  ⟨fun _ h => h,fun u hu => (p.choose u hu).paid _⟩

end Policy
end Erdos1183.Tree.Board

