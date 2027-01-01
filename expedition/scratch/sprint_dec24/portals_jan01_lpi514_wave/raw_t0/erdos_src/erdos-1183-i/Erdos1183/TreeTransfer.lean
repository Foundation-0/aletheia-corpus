import Erdos1183.TreePolicy
import Erdos1183.TerminalRunPiece

/-! Deterministic consequences supplied to the terminal and run
arguments at reached stages. The predecessor's shift list is
included literally and never reconstructed from a cost bound. -/

namespace Erdos1183.Tree
open Finset Address Erdos1183.Tree.Dyadic Terminal
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {P : Node α} {wt : α → ℕ} {T : Tile}
    {R : Board α β κ Ω ι} {v : Stage α} {x N o k : ℕ} {w : ℕ → Bool} {b : Bool}

namespace Node

theorem Separated.old_subset (hp : P.Separated) (wt : α → ℕ) (T : Tile) :
    P.shifts wt ⊆ (P.child wt T).shifts wt := by
  intro z hz
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hz
  have hh : V ∪ ∅ ∈ traces (P.carry ∪ extend (T.fixedPart ↥P.active)) :=
    (hp.fixed T).trace_pair hv (trace_empty _)
  rw [union_empty] at hh
  exact mem_image_of_mem (weight wt) hh

theorem Feasible.all_shifts (h : P.Feasible wt w b N) (hx : x ∈ P.shifts wt)
    (I : Finset ↥P.active) (hi : IsIdeal I) :
    P.base+x+weight (P.subwt wt) I ∈ colour w b (P.base+x) (P.length wt) := by
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hx
  have he := (h V hv _ (extend_ideal hi)).2
  have hwt : weight wt (extend I) = weight (P.subwt wt) I := extend_weight wt _
  rw [start,hwt] at he
  have hu := weight_mono wt (extend_sub I)
  rw [hwt] at hu
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hu),rfl⟩,he⟩

theorem Feasible.shift_length (h : P.Feasible wt w b N) (hx : x ∈ P.shifts wt) :
    P.base+x+P.length wt ≤ N+1 := by
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hx
  have hh := (h V hv _ (trace_full _)).1
  unfold start at hh
  unfold length
  omega

end Node

namespace Board
namespace Reached
variable (hv : R.Reached v)
include hv

theorem old_subset : v.old ⊆ v.P.shifts R.wt := by
  cases hv with
  | start => exact empty_subset _
  | down h _ _ _ _ => exact h.separated.old_subset R.wt _

theorem origin_or_parent :
    v = R.origin ∨ ∃ u, R.Reached u ∧ ¬R.Closed u ∧
      v.old = u.P.shifts R.wt ∧ u.P ∈ v.history ∧
      v.P.length R.wt < u.P.length R.wt ∧
      u.P.length R.wt ≤ v.P.length R.wt ^ R.F.c := by
  cases hv with
  | start => exact Or.inl rfl
  | @down u h hu s _ _ T ht _ =>
    have hh := mem_sizes.mp (Address.size s ht u.old)
    exact Or.inr ⟨u,h,hu,rfl,mem_insert_self _ _,hh.1,hh.2.2⟩

theorem old_cap (L U : ℕ → ℕ)
    (hs : ∀ u, R.Reached u → ¬R.Closed u → (u.P.shifts R.wt).card ≤ L (u.P.length R.wt))
    (h : ∀ m n, 0 < m → m < n → n ≤ m^R.F.c → L n ≤ U m) :
    v.old.card ≤ U (v.P.length R.wt) := by
  rcases hv.origin_or_parent with e|⟨u,hu,hc,he,_,hl,hh⟩
  · rw [e]
    exact Nat.zero_le _
  rw [he]
  exact (hs u hu hc).trans (h _ _ (Nat.succ_pos _) hl hh)

theorem primitive (x : β) (hx : x ∈ R.C.tests (v.label R.wt)) :
    R.sample ∉ R.C.event x := fun he => hv.passed (.inl ⟨x,hx,he⟩)

theorem historical (hx : x ∈ v.old) (I : Finset ↥v.P.active) (hi : IsIdeal I) :
    v.P.base+x+weight (v.P.subwt R.wt) I ∈
      colour R.word R.color (v.P.base+x) (v.P.length R.wt) :=
  hv.feasible.all_shifts (hv.old_subset hx) I hi

theorem blocked (s : R.Live v) (o k : ℕ) :
    Run.Blocked ↥v.P.active
      ((s.site.step (R.bad v) (R.F.cover v.P R.wt)).covered o k) s.site.win.hcut := by
  intro T ht X hx ha
  obtain ⟨ht,hl⟩ := mem_filter.mp ht
  exact s.no_large hv.separated (s.site.chosen ht).1 hl hx ha

end Reached
end Board
end Erdos1183.Tree


