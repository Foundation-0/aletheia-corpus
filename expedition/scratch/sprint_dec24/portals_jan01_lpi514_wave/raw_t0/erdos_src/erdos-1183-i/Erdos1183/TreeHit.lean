import Erdos1183.TreeTile
import Erdos1183.TerminalHull
import Mathlib.Data.Nat.Find

/-! On each increasing path, a tile contributing at a specified rank either
contains its first hitting time or carries a short witness reaching near it. -/

namespace Erdos1183.Tree

open Finset Terminal
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α]
variable {p : ℕ → Finset α} {wt : α → ℕ} {z t A : ℕ} {T : Tile}

structure ClockPath (p : ℕ → Finset α) : Prop where
  inc : Monotone p
  inside : ∀ t, t ≤ Fintype.card α → p t ∈ box (required α t) (possible α t)

theorem PathLaw.clockPath {Ω : Type*} {s : Finset Ω} {f : Ω → ℕ → Finset α}
    (h : PathLaw (required α) (possible α) (Fintype.card α) s f) {ω : Ω} (hω : ω ∈ s) :
    ClockPath (f ω) := ⟨h.increasing ω hω,h.inside ω hω⟩

theorem last_lt (x : α) : last x < Fintype.card α := by
  rw [← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _,fun h => mem_avoid.mp (h (mem_univ x)) le_rfl⟩

theorem ClockPath.full (h : ClockPath p) : p (Fintype.card α) = univ := by
  apply eq_univ_of_forall
  intro x
  exact (mem_box.mp (h.inside _ le_rfl)).2.1 (mem_required.mpr (last_lt x))

structure Hit (wt : α → ℕ) (p : ℕ → Finset α) (z t : ℕ) : Prop extends ClockPath p where
  time : t ≤ Fintype.card α
  reached : z ≤ weight wt (p t)
  before : ∀ s < t, weight wt (p s) < z

theorem ClockPath.hit (h : ClockPath p) (hz : z ≤ weight wt univ) :
    ∃ t, Hit wt p z t := by
  have hex : ∃ t, z ≤ weight wt (p t) := ⟨Fintype.card α,h.full.symm ▸ hz⟩
  exact ⟨Nat.find hex,h,Nat.find_min' hex (by rwa [h.full]),Nat.find_spec hex,
    fun _ hs => lt_of_not_ge (Nat.find_min hex hs)⟩

variable [DecidableEq α]

namespace Tile

noncomputable def picked (T : Tile) (p : ℕ → Finset α) := p T.b ∩ T.fixedPart α

def Pays (T : Tile) (wt : α → ℕ) (p : ℕ → Finset α) (z : ℕ) : Prop :=
  weight wt (T.low (T.picked p)) ≤ z ∧ z ≤ weight wt (T.high (T.picked p))

theorem picked_trace (h : T.Whole α) (hp : ClockPath p) :
    T.picked p ∈ traces (T.fixedPart α) :=
  trace_of_ideal _ (mem_box.mp (hp.inside _ (T.ordered.trans h))).1

theorem picked_low (h : T.Whole α) (hp : ClockPath p) :
    T.low (T.picked p) ⊆ p T.b :=
  union_subset (mem_box.mp (hp.inside _ (T.ordered.trans h))).2.1 inter_subset_left

theorem early (hh : Hit wt p z t) (he : T.c < t) (hz : T.Pays wt p z) :
    ∃ x ∈ T.moving α, t ≤ last x + 1 := by
  have hw : T.Whole α := he.le.trans hh.time
  have hn : ¬ T.high (T.picked p) ⊆ p (t-1) := by
    intro hs
    exact (hh.before (t-1) (by omega)).not_ge (hz.2.trans (weight_mono wt hs))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  obtain hm|hm := mem_union.mp hx
  · have h1 := T.ordered
    exact (hx' (hh.inc (show T.b ≤ t-1 by omega) (picked_low hw hh.toClockPath hm))).elim
  refine ⟨x,hm,?_⟩
  have ha := hh.inside (t-1) ((Nat.sub_le _ _).trans hh.time)
  have h2 : ¬ last x < t-1 :=
    fun h => hx' ((mem_box.mp ha).2.1 (mem_required.mpr h))
  omega

theorem late (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hw : T.Whole α) (he : t+2*A+1 < T.b) (hz : T.Pays wt p z) :
    ∃ x ∈ T.moving α, first x ≤ t+2*A+1 := by
  let j := t+2*A+1
  have hj : j ≤ T.b := he.le
  have hj' : j ≤ Fintype.card α := hj.trans (T.ordered.trans hw)
  have hl := ha.wider hh.time (hh.inside t hh.time) (show t+2*A+1 ≤ j from le_rfl)
    hj' (hh.inside j hj')
  obtain ⟨x,hx⟩ := sdiff_nonempty_of_card_lt_card hl
  have hpos := weight_strict wt hwt (hh.inc (show t ≤ j by unfold j; omega))
    ⟨x,mem_sdiff.mp hx⟩
  have hn : ¬ p j ⊆ T.low (T.picked p) :=
    fun hs => hpos.not_ge ((weight_mono wt hs).trans (hz.1.trans hh.reached))
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
  have h1 := mem_possible.mp ((mem_box.mp (hh.inside _ hj')).2.2 hy)
  have h2 : y ∉ required α T.b := fun e => hy' (mem_union_left _ e)
  have h3 : y ∉ T.fixedPart α :=
    fun e => hy' (mem_union_right _ (mem_inter.mpr ⟨hh.inc hj hy,e⟩))
  have h4 : y ∈ T.window α :=
    mem_sdiff.mpr ⟨mem_possible.mpr (h1.trans (hj.trans T.ordered)),h2⟩
  exact ⟨y,mem_sdiff.mpr ⟨h4,h3⟩,h1⟩


/-- A paid tile is close to the hit, even if it misses the hit itself. -/
theorem near (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hw : T.Whole α) (hz : T.Pays wt p z) :
    t < T.c + T.D ∧ T.b < t + 2*A+1 + T.D := by
  have hd := T.pos
  constructor
  · by_cases he : T.c < t
    · obtain ⟨x,hx,hx'⟩ := early hh he hz
      obtain ⟨hf,hl,hs⟩ := mem_moving.mp hx
      unfold span at hs
      omega
    · omega
  · by_cases he : t+2*A+1 < T.b
    · obtain ⟨x,hx,hx'⟩ := late hh ha hwt hw he hz
      obtain ⟨hf,hl,hs⟩ := mem_moving.mp hx
      unfold span at hs
      omega
    · omega

/-- Tiles that do not have the hit unusually close to either external boundary. -/
def Far (T : Tile) (t A d : ℕ) : Prop :=
  (T.c < t → T.c+d ≤ t) ∧ (t < T.b → t+2*A+1+d < T.b)

end Tile

/-- All long optional intervals meeting the short window about t. -/
noncomputable def active (α : Type*) [PartialOrder α] [Fintype α] (t A D : ℕ) :=
  univ.filter fun x : α => D ≤ span x ∧ first x ≤ t+2*A+1 ∧ t ≤ last x+1

omit [DecidableEq α] in
@[simp] theorem mem_active {x : α} {D : ℕ} :
    x ∈ active α t A D ↔ D ≤ span x ∧ first x ≤ t+2*A+1 ∧ t ≤ last x+1 := by
  simp [active]

omit [DecidableEq α] in
theorem active_mono (α : Type*) [PartialOrder α] [Fintype α] (t A : ℕ)
    {D : ℕ → ℕ} (hd : Antitone D) : Monotone (fun i => active α t A (D i)) := by
  intro i j hij x hx
  obtain ⟨hs,hf,hl⟩ := mem_active.mp hx
  exact mem_active.mpr ⟨(hd hij).trans hs,hf,hl⟩

namespace Tile

theorem Clean.contains_active (hc : T.Clean α) (hh : Hit wt p z t) (ha : Cap α A)
    (hwt : ∀ x, 0 < wt x) (hw : T.Whole α) (hz : T.Pays wt p z)
    (hD : 2*A+1 ≤ T.D) : active α t A T.D ⊆ T.fixedPart α := by
  obtain ⟨he,hl⟩ := near hh ha hwt hw hz
  have ho := T.ordered
  intro x hx
  obtain ⟨hs,hf,hl'⟩ := mem_active.mp hx
  obtain ⟨hf'',hl''⟩ := hc x hs (by omega) (by omega)
  exact mem_fixedPart.mpr (by omega)

theorem Clean.witness (hc : T.Clean α) (hh : Hit wt p z t) (ha : Cap α A)
    (hwt : ∀ x, 0 < wt x) (hw : T.Whole α) (hz : T.Pays wt p z)
    (hD : 2*A+1 ≤ T.D) (hm : ¬ T.Contains t) {d : ℕ} (hfar : T.Far t A d) :
    ∃ x ∈ active α t A d, Apart (active α t A T.D) {x} := by
  have hwit : ∃ x ∈ T.moving α, x ∈ active α t A d := by
    by_cases he : T.c < t
    · obtain ⟨x,hx,hx'⟩ := early hh he hz
      obtain ⟨hf,_,_⟩ := mem_moving.mp hx
      have := hfar.1 he
      exact ⟨x,hx,mem_active.mpr (by unfold span; omega)⟩
    · have hb : t < T.b := lt_of_not_ge (fun h => hm ⟨h,le_of_not_gt he⟩)
      have := hfar.2 hb
      obtain ⟨x,hx,hx'⟩ := late hh ha hwt hw (by omega) hz
      obtain ⟨_,hl,_⟩ := mem_moving.mp hx
      exact ⟨x,hx,mem_active.mpr (by unfold span; omega)⟩
  obtain ⟨x,hx,hx'⟩ := hwit
  refine ⟨x,hx',?_⟩
  intro a b h1 h2
  obtain rfl := mem_singleton.mp h2
  exact hc.apart (hc.contains_active hh ha hwt hw hz hD h1) hx

end Tile
end Erdos1183.Tree

