import Erdos1183.TerminalGrid
import Erdos1183.TerminalSwitch

/-! A single choice of bottom exposes a full equal-weight row and
the row after a loose giant changes status. It treats predecessors,
successors and incomparable items uniformly. -/

namespace Erdos1183.Terminal.Giant

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {G I J : Finset α} {x z : α} {wt : α → ℕ} {e : ℕ}

noncomputable def pivot (G : Finset α) (x : α) :=
  predSet G ∪ ((predSet {x}).filter fun y => ∀ g ∈ G, ¬g ≤ y)

noncomputable def under (G : Finset α) (x : α) :=
  (predSet G).filter fun y => x ≤ y

noncomputable def over (G : Finset α) (x : α) :=
  insert x ((predSet {x}).filter fun y => ∃ g ∈ G, g ≤ y)

@[simp] theorem mem_pivot : z ∈ pivot G x ↔ z ∈ predSet G ∨ (z < x ∧ ∀ g ∈ G, ¬g ≤ z) := by
  rw [pivot,mem_union,mem_filter]
  simp only [mem_predSet,mem_singleton,exists_eq_left]

omit [DecidableEq α] in
@[simp] theorem mem_under : z ∈ under G x ↔ z ∈ predSet G ∧ x ≤ z := mem_filter

@[simp] theorem mem_over : z ∈ over G x ↔ z = x ∨ (z < x ∧ ∃ g ∈ G, g ≤ z) := by
  simp [over]

theorem pivot_cube (hg : Flat wt e G) (x : α) : Cube wt e (pivot G x) G := by
  refine ⟨?_,disjoint_left.mpr ?_,?_,hg.equal⟩
  · intro y z hxy hz
    apply mem_pivot.mpr
    rcases mem_pivot.mp hz with h | ⟨h,hn⟩
    · exact Or.inl (hg.pred_cube.bottom hxy h)
    · exact Or.inr ⟨hxy.trans_lt h,fun _ hm hh => hn _ hm (hh.trans hxy)⟩
  · intro y hy hm
    rcases mem_pivot.mp hy with h | ⟨_,h⟩
    · exact disjoint_left.mp hg.pred_cube.disj h hm
    · exact h y hm le_rfl
  · exact fun _ _ hl hm => mem_pivot.mpr (Or.inl (hg.pred_cube.base hl hm))

theorem under_move (hg : Flat wt e G) (hx : x ∈ pivot G x) :
    before x (pivot G x) ⊆ pivot G x ∧
      pivot G x \ before x (pivot G x) = under G x ∧ x ∈ under G x := by
  have hdis : x ∈ predSet G := (mem_pivot.mp hx).resolve_right (fun h => h.1.false)
  refine ⟨?_,?_,mem_under.mpr ⟨hdis,le_rfl⟩⟩
  · intro z hz
    rcases mem_before.mp hz with h | h
    · exact h.1
    · exact (pivot_cube hg x).bottom h.le hx
  ext z
  rw [mem_sdiff,mem_before,mem_under,mem_pivot]
  constructor
  · rintro ⟨hm,hn⟩
    have hle := Classical.byContradiction (fun h => hn (Or.inl ⟨hm,h⟩))
    exact ⟨hm.resolve_right (fun h => hn (Or.inr h.1)),hle⟩
  · rintro ⟨hm,hle⟩
    exact ⟨Or.inl hm,fun h => h.elim (fun e => e.2 hle) (fun e => e.not_ge hle)⟩

theorem over_move (hg : Flat wt e G) (hx : x ∉ pivot G x) :
    pivot G x ⊆ insert x (before x (pivot G x)) ∧
      insert x (before x (pivot G x)) \ pivot G x = over G x ∧ x ∈ over G x := by
  refine ⟨?_,?_,mem_over.mpr (Or.inl rfl)⟩
  · intro z hz
    exact mem_insert_of_mem (mem_before.mpr
      (Or.inl ⟨hz,fun h => hx ((pivot_cube hg x).bottom h hz)⟩))
  ext z
  rw [mem_sdiff,mem_insert,mem_before,mem_over]
  constructor
  · rintro ⟨h,hn⟩
    rcases h with rfl | h | h
    · exact Or.inl rfl
    · exact (hn h.1).elim
    right
    refine ⟨h,?_⟩
    by_contra! hf
    exact hn (mem_pivot.mpr (Or.inr ⟨h,hf⟩))
  · rintro (rfl | ⟨h,g,hg',hgx⟩)
    · exact ⟨Or.inl rfl,hx⟩
    exact ⟨Or.inr (Or.inr h),fun hm =>
      disjoint_left.mp (pivot_cube hg x).disj ((pivot_cube hg x).bottom hgx hm) hg'⟩

omit [DecidableEq α] in
theorem under_neighbors (hg : Flat wt e G) (hz : z ∈ under G x) :
    neighbors G z ⊆ neighbors G x := by
  obtain ⟨hp,hxz⟩ := mem_under.mp hz
  obtain ⟨g,hm,hg'⟩ := mem_predSet.mp hp
  intro y hy
  obtain ⟨hy,hc⟩ := mem_neighbors.mp hy
  refine mem_neighbors.mpr ⟨hy,?_⟩
  rcases hc with h | h
  · exact ((h.trans_lt hg').ne (hg.anti hy hm (h.trans hg'.le))).elim
  · exact Or.inr (hxz.trans h)

theorem over_neighbors (hg : Flat wt e G) (hz : z ∈ over G x) :
    neighbors G z ⊆ neighbors G x := by
  rcases mem_over.mp hz with rfl | ⟨hz,g,hm,hg'⟩
  · exact Subset.rfl
  intro y hy
  obtain ⟨hy,hc⟩ := mem_neighbors.mp hy
  refine mem_neighbors.mpr ⟨hy,Or.inl ?_⟩
  rcases hc with h | h
  · exact h.trans hz.le
  · have he := hg.anti hm hy (hg'.trans h)
    exact he ▸ hg'.trans hz.le

end Erdos1183.Terminal.Giant
