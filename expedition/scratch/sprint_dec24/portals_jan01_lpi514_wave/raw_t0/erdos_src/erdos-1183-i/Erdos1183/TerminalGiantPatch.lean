import Erdos1183.TerminalGiantRef
import Erdos1183.TerminalGiantPair
import Erdos1183.TerminalFrame
import Erdos1183.TerminalPeaksLift

/-! Actual product anchors with the mandatory lower ideal inserted.
The offsets from these anchors lie between the required and possible
statuses of the piece, even at intermediate ranks of either cube. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {u v t e a : ℕ} {B F Y D Z : Finset α}
variable {I H : Finset ↥F} {wt : α → ℕ}

def lift (D : Finset α) {F : Finset α} (I : Finset ↥F) (Z : Finset α) :=
  D ∪ (Tree.extend I ∪ Z)

structure Patch (V : Window α) (u v : ℕ) (F Y D : Finset α) : Prop where
  ideal : IsIdeal D
  apart : Apart F Y
  disj : Disjoint D (F ∪ Y)
  support : ∀ {I : Finset ↥F} {Z}, IsIdeal I → Z ∈ Tree.traces Y → IsIdeal (lift D I Z)
  inside : ∀ (I : Finset ↥F) {Z}, Z ∈ Tree.traces Y → V.Between u v (lift D I Z)

omit [Fintype α] in
theorem ideal_join {A B : Finset α} (ha : IsIdeal A) (hb : IsIdeal B) :
    IsIdeal (A ∪ B) := by
  intro x y hxy hy
  exact mem_union.mpr ((mem_union.mp hy).imp (ha hxy) (hb hxy))

theorem patch_of_parts (hb : V.Between u v B) (hi : IsIdeal B) (hdis : Disjoint B (F ∪ Y))
    (hm : ∀ x ∈ F ∪ Y, V.lo x ≤ v) (hf : ConvexPart F) (hy : ConvexPart Y) (ha : Apart F Y) :
    Patch V u v F Y (B ∪ fixedBottom (F ∪ Y)) := by
  have h := hf.join hy ha
  refine ⟨ideal_join hi h.fixed,ha,disjoint_union_left.mpr ⟨hdis,sdiff_disjoint⟩,?_,?_⟩
  · intro I Z hi' hz
    rw [lift,union_assoc]
    exact ideal_join hi (h.trace_ideal (ha.tree.trace_pair (Tree.extend_ideal hi') hz))
  · intro I Z hz
    constructor
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact hb.may x hx
        · obtain ⟨y,hy,hxy⟩ := mem_predSet.mp (mem_sdiff.mp hx).1
          exact (V.left hxy.le).trans (hm y hy)
      · exact hm x (union_subset_union (Tree.extend_sub I) (Tree.mem_traces.mp hz).1 hx)
    · intro x hx
      exact hb.must x fun h => hx (mem_union_left _ (mem_union_left _ h))

namespace Patch

variable (hh : Patch V u v F Y D)
include hh

theorem weight (wt : α → ℕ) (I : Finset ↥F) (hz : Z ∈ Tree.traces Y) :
    Erdos1183.weight wt (lift D I Z) = Erdos1183.weight wt D +
      Erdos1183.weight (inducedWeight wt F) I + Erdos1183.weight wt Z := by
  have hsub := Tree.extend_sub I
  have hZ := (Tree.mem_traces.mp hz).1
  have hd := hh.disj.mono_right (union_subset_union hsub hZ)
  have he := hh.apart.disj.mono hsub hZ
  rw [lift,weight_union wt hd,weight_union wt he,Tree.extend_weight,← Nat.add_assoc]
  rfl

theorem peaks (hp : Peaks (inducedWeight wt F) e I H) (hz : Z ∈ Tree.traces Y) :
    Peaks wt e (lift D I Z) (Tree.extend H) := by
  refine ⟨hh.support hp.ideal hz,
    (Tree.extend_mono hp.sub).trans (subset_union_left.trans subset_union_right),?_,?_⟩
  · intro x hx
    obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
    exact hp.equal _ hX
  · intro x y hx hy hxy
    obtain ⟨x,hX,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp hy with hy | hy
    · exact (disjoint_left.mp hh.disj (hh.ideal hxy hy) (mem_union_left _ x.property)).elim
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨y,hY,rfl⟩ := mem_image.mp hy
      exact congrArg Subtype.val (hp.maximal hX hY hxy)
    · exact (hh.apart x.property ((Tree.mem_traces.mp hz).1 hy) (Or.inl hxy)).elim

end Patch

open Run
variable {β : Type*} [PartialOrder β] [Fintype β] [DecidableEq β]
variable {J : Tree.Extension α}

noncomputable def anchor (J : Tree.Extension α) (β : Type*) [PartialOrder β] [Fintype β] [DecidableEq β]
    (u v : ℕ) :=
  liftBlock (Tree.required α (u-1)) β ∪
    fixedBottom (largeBlock α β u v ∪ liftBlock (light J u v) β)

theorem clock_patch (J : Tree.Extension α) (hu : u ≤ v) (hv : v ≤ Fintype.card α) :
    Patch (clock α β) u v (largeBlock α β u v) (liftBlock (light J u v) β) (anchor J β u v) := by
  have hs : largeBlock α β u v ∪ liftBlock (light J u v) β ⊆
      (zone α u v).disjSum (univ : Finset β) := by
    refine union_subset (disjSum_mono ?_ Subset.rfl)
      (disjSum_mono (light_sub hv) (empty_subset _))
    intro x hx
    obtain ⟨h1,h2⟩ := mem_body.mp hx
    exact mem_zone.mpr ⟨h1.trans hu,hu.trans h2⟩
  refine patch_of_parts ?_ (disj_ideal (Tree.required_ideal α (u-1))
    (fun _ _ _ h => (notMem_empty _ h).elim)) ?_ ?_ (largeBlock_convex _ _ _ _)
    (disj_convex (light_convex J hu hv)
      (fun _ _ _ h _ _ _ => (notMem_empty _ h).elim)) (disj_apart (light_apart J u v) _)
  · constructor
    · rintro (x|x) hx
      · exact Tree.mem_possible.mp (Tree.required_possible α ((Nat.sub_le _ 1).trans hu)
          (inl_mem_disjSum.mp hx))
      · exact Nat.zero_le _
    · rintro (x|x) hx
      · have h : ¬Tree.last x < u-1 :=
          fun hh => hx (inl_mem_disjSum.mpr (Tree.mem_required.mpr hh))
        change u ≤ Tree.last x + 1
        omega
      · exact hu.trans hv
  · refine disjoint_left.mpr ?_
    rintro (x|x) hx hy
    · exact (mem_sdiff.mp (inl_mem_disjSum.mp (hs hy))).2 (inl_mem_disjSum.mp hx)
    · exact notMem_empty _ (inr_mem_disjSum.mp hx)
  · rintro (x|x) hx
    · exact (mem_zone.mp (inl_mem_disjSum.mp (hs hx))).1
    · exact Nat.zero_le _

end Erdos1183.Terminal.Giant
