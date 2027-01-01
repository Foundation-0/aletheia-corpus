import Erdos1183.TreeAddress

/-! Child-address membership and exact projected-key sets. The
projection is selected at the parent length after fixing the phase. -/

namespace Erdos1183.Tree.Address
open Finset Terminal Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {α γ : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableEq γ] {P : Node α} {wt : α → ℕ} {old : Finset ℕ}
    {w : ℕ → Bool} {color : Bool} {B N o k : ℕ} {F : Profile B} {T : Tile}

noncomputable def spawn (P : Node α) (wt : α → ℕ) (T : Tile) :=
  address (P.child wt T) wt (P.shifts wt)

def translated (P : Node α) (key : ℕ → γ) (j z : ℕ) := key (P.base + j + z)

theorem region_project (hp : P.Separated) (hc : T.Clean ↥P.active) (key : ℕ → γ) :
    ((spawn P wt T).region.image key) =
      project (P.shifts wt) (translated P key) (fun T => T.foot (P.subwt wt)) T := by
  ext z
  rw [spawn,region_eq]
  simp only [project,mem_biUnion,Node.shifts,mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨V,hv,r,hr,rfl⟩ := (hp.foot_child hc wt).mp ht
    exact ⟨_,⟨V,hv,rfl⟩,r,hr,rfl⟩
  · rintro ⟨_,⟨V,hv,rfl⟩,r,hr,rfl⟩
    exact ⟨_,(hp.foot_child hc wt).mpr ⟨V,hv,r,hr,rfl⟩,rfl⟩

theorem child_shift (hp : P.Separated) (wt : α → ℕ) (old : Finset ℕ) :
    (P.child wt T).shifts wt ⊆ (address P wt old).offsets := by
  intro x hx
  exact offset_mem.mpr (hp.shift_inherited wt hx)

omit [Fintype α] in
theorem child_start (P : Node α) (wt : α → ℕ) (T : Tile) :
    ∃ x < P.length wt, P.base+x = (P.child wt T).base := by
  refine ⟨_,?_,rfl⟩
  have h := weight_mono (P.subwt wt) (subset_univ (required ↥P.active T.b))
  rw [P.subwt_full] at h
  exact Nat.lt_succ_of_le h

variable (h : F.Live P wt w color N)
include h

theorem valid (old : Finset ℕ) : Valid F (address P wt old) := by
  refine ⟨h.large,(P.shift_card wt).trans (h.site.carry.trans ?_)⟩
  exact power_low (Nat.zero_lt_succ _) (h.site.q.short.trans
    (show h.site.q.a ≤ Nat.log 2 (P.length wt) by have := h.site.q.scales.powers;omega))

theorem size (ht : T ∈ h.site.proposed.chosen o k) (old : Finset ℕ) :
    (P.child wt T).length wt ∈ sizes F (address P wt old) := by
  rw [mem_sizes]
  change (P.child wt T).length wt < P.length wt ∧ 0 < (P.child wt T).length wt ∧
    P.length wt ≤ (P.child wt T).length wt ^ F.c
  obtain ⟨lo,hi⟩ := h.site.proposed_length ht
  have hn := h.site.q.scales.powers.2.2.2
  have hp := h.site.q.scales.fine_fit.pos
  have hu : cap F (P.length wt) ≤ (P.child wt T).length wt :=
    (two_mono (show h.site.q.a ≤ 9*h.site.q.a by omega)).trans lo
  refine ⟨hi.trans_lt ?_,Nat.zero_lt_succ _,
    (cap_big _ _).le.trans (Nat.pow_le_pow_left hu _)⟩
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 100*h.site.q.a < Nat.log 2 (P.length wt) by omega)).trans_le
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))

theorem child (hp : P.Separated) (ht : T ∈ h.site.proposed.chosen o k)
    (old : Finset ℕ) :
    spawn P wt T ∈ children F (address P wt old) := by
  refine mem_children.mpr ⟨valid h old,_,size h ht old,?_⟩
  obtain ⟨x,hx,he⟩ := child_start P wt T
  have hs : (P.child wt T).shifts wt ∈ choices F (address P wt old) ((P.child wt T).length wt) :=
    mem_choices.mpr ⟨child_shift hp _ _,((P.child wt T).shift_card wt).trans
      (small_card (h.count ht hp))⟩
  refine mem_image.mpr ⟨(x,(P.child wt T).shifts wt),mem_product.mpr ⟨mem_range.mpr hx,hs⟩,?_⟩
  simp only [address,spawn,he]

end Erdos1183.Tree.Address

