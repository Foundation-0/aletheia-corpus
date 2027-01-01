import Erdos1183.TreeCarry

/-! Reached vertices where a move is still required. The gate gives
all large-window tests, the projection hypothesis handles the branch
menu, and the two remaining estimates are assigned to high ideals and
heavy incoming posets respectively. -/

namespace Erdos1183.Tree
open Finset Defect Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ}
    {N n x B L : ℕ} {F : Profile B} {e₀ : ℕ → ℕ}
    {w : ℕ → Bool} {b : Bool} {f : ℕ → ℕ → ℝ} {K : ℝ}
    {R : Board α β κ Ω ι} {v : Stage α}

def Catalogue.Projection (C : Catalogue β κ Ω ι) (F : Profile B) (N L : ℕ) :=
  ∀ n, L ≤ n → n ≤ N+1 →
  ∃ (γ : Type) (i : DecidableEq γ) (key : ℕ → γ) (K : ℕ),
    letI : DecidableEq γ := i
    C.Projects n key ∧ K ≤ 2^units (Nat.log 2 n) F.c ∧
    (C.types n).card ≤ 2^units (Nat.log 2 n) F.c ∧
    ∀ x, x+n ≤ N+1 → Many.Loads key (interval x n) K

namespace Board

structure Gate (R : Board α β κ Ω ι) (e₀ : ℕ → ℕ) (L : ℕ) (f : ℕ → ℕ → ℝ) : Prop where
  raised : R.F.floor (exponent R.B) ≤ L
  nonneg : ∀ x n, 0 ≤ f x n
  price : R.fee = bill R.N f
  large : (2:ℝ)^L ≤ R.rate
  nn : ∀ v, 0 ≤ R.cross v
  covers : R.F.Covers e₀ R.N L R.word f

structure Pending (R : Board α β κ Ω ι) (e₀ : ℕ → ℕ) (L : ℕ) (v : Stage α) : Prop where
  reached : R.Reached v
  unpaid : ¬R.Closed v
  big : L ≤ v.P.length R.wt
  large : R.F.Large (v.P.length R.wt)
  healthy : v.P.score ≤ v.P.length R.wt ^ exponent R.B
  tested : ∀ x ∈ v.P.shifts R.wt, let S := colour R.word R.color (v.P.base+x) (v.P.length R.wt)
    R.F.Native e₀ (v.P.length R.wt) S ∧ R.F.Tests (v.P.length R.wt) S

theorem Gate.pending (h : R.Gate e₀ L f) (hv : R.Reached v) (hu : ¬R.Closed v) :
    R.Pending e₀ L v := by
  rcases Node.close_or R.pos hv.few hv.feasible h.nonneg h.covers h.large with hc|⟨hl,hs,ht⟩
  · apply False.elim ∘ hu
    unfold Closed
    rw [h.price]
    exact hc.trans (le_add_of_nonneg_left (h.nn v))
  exact ⟨hv,hu,hl,(Profile.above (h.raised.trans hl)).1,hs,ht⟩

namespace Pending
variable (h : R.Pending e₀ L v)
include h

theorem base :
    let S := colour R.word R.color v.P.base (v.P.length R.wt)
    R.F.Native e₀ (v.P.length R.wt) S ∧ R.F.Tests (v.P.length R.wt) S := by
  simpa only [Nat.add_zero] using h.tested _ (v.P.shift_zero R.wt)

theorem live (hl : R.F.Light v.P R.wt) : Nonempty (R.Live v) := by
  obtain ⟨⟨g,hg,_⟩,ht⟩ := h.base
  exact ⟨⟨h.large,hl,h.reached.feasible,R.pos,g,hg,ht⟩⟩

theorem move (hs : R.C.Projection R.F R.N L)
    (hl : R.F.Light v.P R.wt)
    (hh : ∀ s : R.Live v, s.site.High (R.bad v) (R.F.cover v.P R.wt)
      R.rate (R.cross v)) : Nonempty (R.Move v) := by
  obtain ⟨s⟩ := h.live hl
  have hn : v.P.length R.wt ≤ R.N+1 := by
    have hh := h.reached.feasible.shift_length (v.P.shift_zero R.wt)
    omega
  obtain ⟨γ,i,key,K,hp,hk,ht,hx⟩ := hs _ h.big hn
  let _ : DecidableEq γ := i
  exact ⟨Board.move h.reached s hp hk ht
    (fun j hj => hx _ (h.reached.feasible.shift_length hj)) (hh s)⟩

theorem heavy (hl : ¬R.F.Light v.P R.wt) :
    v.P.length R.wt ≤ (v.P.active.card+1)^12 := by
  rcases h.reached.population with e|hp
  · exfalso
    apply hl
    rw [e]
    unfold Profile.Light
    have he : (Node.root α R.offset).copies = 1 := by
      simp [Node.copies,Node.root,Node.traces_nil]
    rw [origin,Stage.start]
    simp only [he]
    exact Nat.pow_pos (by decide)
  · exact hp

end Pending

def High (R : Board α β κ Ω ι) (e₀ : ℕ → ℕ) (L : ℕ) :=
  ∀ v, R.Pending e₀ L v → ∀ s : R.Live v,
    s.site.High (R.bad v) (R.F.cover v.P R.wt) R.rate (R.cross v)

def Stop (R : Board α β κ Ω ι) (e₀ : ℕ → ℕ) (L : ℕ) :=
  ∀ v, R.Pending e₀ L v → ¬R.F.Light v.P R.wt → R.Closed v

noncomputable def Gate.policy (h : R.Gate e₀ L f) (hs : R.C.Projection R.F R.N L)
    (hh : R.High e₀ L) (ht : R.Stop e₀ L) : R.Policy where
  choose := fun u hu =>
    let p := h.pending u.property hu
    Classical.choice (p.move hs (Classical.byContradiction fun hl => hu (ht u.val p hl)) (hh u.val p))

end Board
end Erdos1183.Tree


