import Erdos1183.TreeProjection
import Erdos1183.TreeStrategy

/-! The actual product recursion with a record of all earlier nodes.
A reachable stage is restricted to successful addresses below
nonterminal ancestors. The finite history permits path-dependent
choices of crossing charges. -/

namespace Erdos1183.Tree

open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

structure Stage (α : Type*) where
  P : Node α
  old : Finset ℕ
  history : Finset (Node α)
  fuel : ℕ
  deriving DecidableEq

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]

namespace Stage

def start (α : Type) [Fintype α] (x N : ℕ) : Stage α :=
  ⟨Node.root α x,∅,∅,N+1⟩

noncomputable def child (v : Stage α) (wt : α → ℕ) (T : Tile) : Stage α :=
  ⟨v.P.child wt T,v.P.shifts wt,insert v.P v.history,v.fuel-1⟩

noncomputable def label (v : Stage α) (wt : α → ℕ) := address v.P wt v.old

theorem label_child (v : Stage α) (wt : α → ℕ) (T : Tile) :
    (v.child wt T).label wt = spawn v.P wt T := rfl

theorem label_start (wt : α → ℕ) (x N : ℕ) :
    (start α x N).label wt = Address.root x (weight wt univ+1) := root_eq _ _

end Stage

structure Board (α β κ Ω ι : Type) [PartialOrder α] [DecidableEq α] [Fintype α] where
  B : ℕ
  F : Profile B
  C : Catalogue β κ Ω ι
  N : ℕ
  offset : ℕ
  wt : α → ℕ
  word : ℕ → Bool
  color : Bool
  sample : Ω
  fee : ℕ → ℝ
  rate : ℝ
  cross : Stage α → ℝ
  pos : ∀ x, 0 < wt x
  fits : (Node.root α offset).Feasible wt word color N
  root_ok : ¬ (C.system F).fails (N+1) (Address.root offset (weight wt univ+1)) sample

namespace Board

variable (R : Board α β κ Ω ι)

def origin := Stage.start α R.offset R.N

def Closed (v : Stage α) : Prop :=
  (v.P.score:ℝ) ≤ R.cross v + (R.rate+1) *
    ((v.P.length R.wt:ℝ) + v.P.cost R.wt R.fee)

def Passed (v : Stage α) : Prop :=
  ¬ (R.C.system R.F).fails v.fuel (v.label R.wt) R.sample

abbrev Live (v : Stage α) := R.F.Live v.P R.wt R.word R.color R.N

def bad (v : Stage α) (_ : ℕ) (T : Tile) :=
  (R.C.system R.F).fails (v.fuel-1) (spawn v.P R.wt T) R.sample

inductive Reached : Stage α → Prop
  | start : Reached R.origin
  | down {v : Stage α} (hv : Reached v) (hc : ¬R.Closed v)
      (s : R.Live v) {o k : ℕ} {T : Tile} (ht : T ∈ s.site.proposed.chosen o k)
      (hp : ¬R.bad v o T) : Reached (v.child R.wt T)

variable {R} {v : Stage α}

namespace Reached
variable (hv : R.Reached v)
include hv

theorem passed : R.Passed v := by
  cases hv with
  | start =>
    unfold Passed
    rw [origin,Stage.label_start]
    exact R.root_ok
  | down _ _ _ _ hp => exact hp

theorem separated : v.P.Separated := by
  induction hv with
  | start => exact Node.root_separated _ _
  | down _ _ s ht _ ih => exact ih.child (s.site.q.fine.initial_spec ht).2.1 R.wt

theorem feasible : v.P.Feasible R.wt R.word R.color R.N := by
  cases hv with
  | start => exact R.fits
  | down h _ s ht _ =>
    exact s.feasible.child h.separated (s.site.q.fine.initial_spec ht).2.1

theorem length : v.P.length R.wt ≤ v.fuel := by
  induction hv with
  | start =>
    have := R.fits.fits
    change weight R.wt (Node.root α R.offset).active+1 ≤ R.N+1
    omega
  | @down u _ _ s _ _ T ht _ ih =>
    have hh : (u.P.child R.wt T).length R.wt < u.P.length R.wt :=
      (mem_sizes.mp (Address.size s ht u.old)).1
    change (u.P.child R.wt T).length R.wt ≤ u.fuel-1
    omega

theorem successor : v.fuel-1+1 = v.fuel := by
  have hh := hv.length
  unfold Node.length at hh
  omega

theorem count : v.P.copies ^ R.F.c ≤ v.P.length R.wt := by
  cases hv with
  | start =>
    have he : (Node.root α R.offset).copies = 1 := by simp [Node.copies,Node.root,Node.traces_nil]
    rw [origin,Stage.start]
    simp only [he,one_pow]
    exact Nat.succ_pos _
  | down h _ s ht _ => exact s.count ht h.separated

theorem few : v.P.copies ≤ v.P.length R.wt :=
  (Nat.le_self_pow R.F.positive.2.2.1.ne' _).trans hv.count

theorem population : v = R.origin ∨ v.P.length R.wt ≤ (v.P.active.card+1)^12 := by
  cases hv with
  | start => exact Or.inl rfl
  | @down u _ _ s _ _ T ht _ =>
    right
    refine (s.site.proposed_length ht).2.trans ?_
    refine le_trans ?_ (Nat.pow_le_pow_left (s.site.proposed_size ht) 12)
    rw [volume,← pow_mul]
    exact two_mono (by omega)

end Reached
end Board
end Erdos1183.Tree

