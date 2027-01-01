import Erdos1183.TerminalMovers
import Erdos1183.TreeLift

/-! A common fixed bottom exposes every product of two mutually
incomparable order-convex blocks. No element comparability inside
either block is discarded. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {F Y X Z G : Finset α} {wt : α → ℕ} {e a : ℕ} {S : Finset ℕ}

def ConvexPart (F : Finset α) : Prop :=
  ∀ ⦃x y z⦄, x ∈ F → z ∈ F → x ≤ y → y ≤ z → y ∈ F

omit [Fintype α] in
theorem ConvexPart.join (hf : ConvexPart F) (hy : ConvexPart Y) (ha : Apart F Y) :
    ConvexPart (F ∪ Y) := by
  intro x y z hx hz hxy hyz
  rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hz with h2 | h2
  · exact mem_union_left _ (hf h1 h2 hxy hyz)
  · exact (ha h1 h2 (Or.inl (hxy.trans hyz))).elim
  · exact (ha h2 h1 (Or.inr (hxy.trans hyz))).elim
  · exact mem_union_right _ (hy h1 h2 hxy hyz)

omit [DecidableEq α] [Fintype α] in
theorem Anti.convex (ha : Anti G) : ConvexPart G := by
  intro x y z hx hz hxy hyz
  have he := ha hx hz (hxy.trans hyz)
  have h : x=y := le_antisymm hxy (hyz.trans he.ge)
  exact h ▸ hx

noncomputable def fixedBottom (F : Finset α) := predSet F \ F

theorem ConvexPart.fixed (hf : ConvexPart F) : IsIdeal (fixedBottom F) := by
  intro x y hxy hy
  obtain ⟨h,hno⟩ := mem_sdiff.mp hy
  obtain ⟨z,hz,hyz⟩ := mem_predSet.mp h
  exact mem_sdiff.mpr ⟨mem_predSet.mpr ⟨z,hz,hxy.trans_lt hyz⟩,
    fun hx => hno (hf hx hz hxy hyz.le)⟩

theorem ConvexPart.trace_ideal (hf : ConvexPart F) (hx : X ∈ Tree.traces F) :
    IsIdeal (fixedBottom F ∪ X) := by
  intro x y hxy hy
  rcases mem_union.mp hy with h | h
  · exact mem_union_left _ (hf.fixed hxy h)
  have hh := Tree.mem_traces.mp hx
  by_cases hm : x ∈ F
  · exact mem_union_right _ (hh.2 hm h hxy)
  have hlt := lt_of_le_of_ne hxy (fun he => hm (he.symm ▸ hh.1 h))
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_predSet.mpr ⟨y,hh.1 h,hlt⟩,hm⟩)

omit [Fintype α] [DecidableEq α] in
theorem Apart.tree (h : Apart F Y) : Tree.Apart F Y := by
  intro x y hx hy
  exact ⟨fun hxy => h hx hy (Or.inl hxy),fun hyx => h hx hy (Or.inr hyx)⟩

theorem ConvexPart.product_support (hf : ConvexPart F) (hy : ConvexPart Y)
    (ha : Apart F Y) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hz : Z ∈ Tree.traces Y) (hx : X ∈ Tree.traces F) :
    (a+weight wt (fixedBottom (F ∪ Y)))+weight wt Z+weight wt X ∈ S := by
  have hpair := ha.tree.trace_pair hx hz
  have hd : Disjoint (fixedBottom (F ∪ Y)) (X ∪ Z) :=
    sdiff_disjoint.mono_right (Tree.mem_traces.mp hpair).1
  have hxz : Disjoint X Z :=
    ha.disj.mono (Tree.mem_traces.mp hx).1 (Tree.mem_traces.mp hz).1
  have h := hs _ ((hf.join hy ha).trace_ideal hpair)
  rw [weight,sum_union hd,sum_union hxz] at h
  unfold weight
  rw [Nat.add_right_comm,Nat.add_assoc,Nat.add_assoc]
  exact h

theorem ConvexPart.row_support (hf : ConvexPart F) (hy : ConvexPart Y)
    (ha : Apart F Y) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hz : Z ∈ Tree.traces Y)
    (hr : row b e n ⊆ idealWeights (fun x : ↥F => wt x.1)) :
    row ((a+weight wt (fixedBottom (F ∪ Y)))+weight wt Z+b) e n ⊆ S := by
  intro z h
  obtain ⟨j,hj,rfl⟩ := mem_row.mp h
  obtain ⟨I,hi,hI⟩ := mem_idealWeights.mp (hr (mem_row.mpr ⟨j,hj,rfl⟩))
  have hh := hf.product_support hy ha hs hz (Tree.extend_ideal hi)
  rw [Tree.extend_weight,hI] at hh
  rwa [Nat.add_assoc _ b]

theorem Flat.variable_cube (hg : Flat wt e G) (hy : ConvexPart Y) (ha : Apart G Y)
    (hz : Z ∈ Tree.traces Y) :
    Cube wt e (fixedBottom (G ∪ Y) ∪ Z) G := by
  have hh : Anti G := hg.anti
  have hb := hh.convex.join hy ha
  have hsub := (Tree.mem_traces.mp hz).1
  have ht : Z ∈ Tree.traces (G ∪ Y) := by
    simpa using ha.tree.trace_pair (Tree.trace_empty G) hz
  refine ⟨hb.trace_ideal ht,?_,?_,hg.equal⟩
  · exact disjoint_union_left.mpr
      ⟨sdiff_disjoint.mono_right subset_union_left,ha.disj.symm.mono_left hsub⟩
  intro x y hxy hym
  have hx : x ∉ G ∪ Y := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hxy.ne (hg.anti h hym hxy.le)
    · exact ha hym h (Or.inr hxy.le)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_predSet.mpr ⟨y,mem_union_left _ hym,hxy⟩,hx⟩)

end Erdos1183.Terminal
