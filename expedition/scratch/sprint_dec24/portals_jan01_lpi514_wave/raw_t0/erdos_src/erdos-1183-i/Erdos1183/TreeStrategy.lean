import Erdos1183.TreeStep
import Erdos1183.TreeWord

/-! Local construction of the expansion graph. It suffices that
every selected tile admits a successor satisfying the state invariant.
No graph choices are assumed to be independent. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α V : Type*} [PartialOrder α] [DecidableEq α] {wt : α → ℕ}

/-- A state can contain extra labels for admissible names and remaining
depths. The graph selects one admissible successor per selected tile. -/
structure Strategy (wt : α → ℕ) (V : Type*) where
  state : V → Node α
  sep : ∀ v, (state v).Separated
  stop : V → Prop
  step : ∀ v, ¬stop v → Step (state v) wt
  next : ∀ v hv, ∀ o ∈ (step v hv).grid.origins, ∀ k ∈ range (step v hv).grid.R,
    ∀ T ∈ (step v hv).grid.chosen o k, ∃ w,
      state w = (state v).child wt T ∧ (¬stop w → (step v hv).cover o k T)

namespace Strategy
variable (S : Strategy wt V) {o k : ℕ} {T : Tile} {v : V}

noncomputable def label (v : V) (hv : ¬S.stop v) (o k : ℕ) (T : Tile) : V :=
  if h : o ∈ (S.step v hv).grid.origins ∧ k ∈ range (S.step v hv).grid.R ∧
    T ∈ (S.step v hv).grid.chosen o k then
    (S.next v hv o h.1 k h.2.1 T h.2.2).choose else v

theorem label_spec (hv : ¬S.stop v) (ho : o ∈ (S.step v hv).grid.origins)
    (hk : k ∈ range (S.step v hv).grid.R) (ht : T ∈ (S.step v hv).grid.chosen o k) :
    S.state (S.label v hv o k T) = (S.state v).child wt T ∧
    (¬S.stop (S.label v hv o k T) → (S.step v hv).cover o k T) := by
  rw [label,dite_eq_left ⟨ho,hk,ht⟩]
  exact (S.next v hv o ho k hk T ht).choose_spec

theorem fits (v : V) (hv : ¬S.stop v) :
    ((S.step v hv).run (S.label v hv)).Fits wt S.state S.stop :=
  ⟨fun _ ho _ hk _ ht => (S.label_spec hv ho hk ht).1,
   fun _ ho _ hk _ ht h => mem_filter.mpr ⟨ht,(S.label_spec hv ho hk ht).2 h⟩⟩

noncomputable def graph (hwt : ∀ x, 0 < wt x) : Network wt V where
  state := S.state
  stop := S.stop
  r := fun v => Rate.error ((S.state v).length wt)
  low := fun _ => Rate.low _
  high := fun _ => Rate.high _
  sep := S.sep
  expand := fun v hv => (S.step v hv).run (S.label v hv)
  fits := S.fits
  meets := fun v hv => (S.step v hv).meets _
  grows := by
    intro v hv o ho k hk T ht
    change 4 * Rate.error _ ≤ Rate.error ((S.state (S.label v hv o k T)).length wt)
    rw [(S.label_spec hv ho hk ht).1]
    exact (S.step v hv).grows ht hwt

variable [Fintype α] {f : ℕ → ℝ} {K : ℝ} {cross : V → ℝ}

structure Paid (f : ℕ → ℝ) (K : ℝ) (cross : V → ℝ) : Prop where
  terminal : ∀ v, S.stop v →
    ((S.state v).score : ℝ) ≤ cross v +
      K * (((S.state v).length wt : ℝ) + (S.state v).cost wt f)
  branch : ∀ v hv, ((S.step v hv).run (S.label v hv)).Paid
    wt (Rate.error ((S.state v).length wt)) K (cross v)

variable {S}
theorem Paid.transfer (h : S.Paid f K cross) (hwt : ∀ x, 0 < wt x) :
    (S.graph hwt).Paid f K cross :=
  ⟨h.terminal,h.branch⟩

end Strategy

section Finite

variable {κ : Type*} [Fintype κ] [Fintype α] {A : Node α → κ → Prop} {N : ℕ}

def States (A : Node α → κ → Prop) := {z : Node α × κ // A z.1 z.2}

/-- Bounded base and a finite set of labels suffice for the required
finiteness. There is no enumeration of all posets or feasible words. -/
@[instance_reducible] noncomputable def statesFinite (hb : ∀ P a, A P a → P.base ≤ N) :
    Fintype (States A) := by
  let F : States A → Fin (N+1) × Finset α × Finset α × κ := fun z =>
    (⟨z.val.1.base,Nat.lt_succ_iff.mpr (hb _ _ z.property)⟩,
     z.val.1.carry,z.val.1.active,z.val.2)
  refine Fintype.ofInjective F ?_
  rintro ⟨⟨⟨b,X,Y⟩,a⟩,h⟩ ⟨⟨⟨b',X',Y'⟩,a'⟩,h'⟩ he
  simp only [F,Prod.mk.injEq,Fin.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  rfl

end Finite
end Erdos1183.Tree

