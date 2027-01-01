import Erdos1183.TerminalPopular
import Erdos1183.TerminalOverlapScale

/-! Simultaneous projected incoming sums in one band. The fixed
local antichain is disjoint from every incoming item, so only one
ordinary shattering bound on the latter is needed. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical
noncomputable section

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {e T g h p q P top : ℕ} {G : Finset α}

def mass (cw : β → ℕ) (T : ℕ) (I : Finset β) :=
  weight cw (Tree.heavy cw T ∩ I)

omit [PartialOrder β] in
theorem mass_range (I : Finset β) (hq : Fintype.card β ≤ q) :
    mass cw T I ≤ weight cw I ∧ weight cw I ≤ mass cw T I + q*T := by
  have hm : weight cw (I \ Tree.heavy cw T) ≤ q*T := by
    refine cap_weight ?_ ((card_le_univ _).trans hq)
    intro x hx
    exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have := split_weight cw I (Tree.heavy cw T)
  unfold mass
  omega

theorem mass_count (hg : Fintype.card β ≤ 2^g)
    (hG : Flat wt e G) (hc : h ≤ G.card)
    (hl : Legal (combined wt cw) T h p e) :
    ((ideals β).image (mass cw T)).card ≤ 2^((g+1)*p) := by
  have he : (ideals β).image (mass cw T) =
      (traces (ideals β) (Tree.heavy cw T)).image (weight cw) := by
    rw [traces,image_image]
    rfl
  rw [he]
  refine card_image_le.trans (trace_count hg ?_)
  intro W hw hs
  have ha : Anti W := fun _ _ => shatter_anti (fun _ hi => mem_ideals.mp hi) hs
  let V := (∅ : Finset α).disjSum W
  have hv : V.card = W.card := by simp [V]
  have hh : h ≤ (liftBlock G β).card := by simpa [liftBlock] using hc
  rw [← hv]
  refine hl.opposition _ (lift_flat hG cw) _ Subset.rfl hh V ?_ ?_ ?_
  · rintro (x|x) hx
    · exact (notMem_empty _ (inl_mem_disjSum.mp hx)).elim
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hw (inr_mem_disjSum.mp hx))).2⟩
  · rintro (x|x) (y|y) hx hy hxy
    · exact (notMem_empty _ (inl_mem_disjSum.mp hx)).elim
    · exact (notMem_empty _ (inl_mem_disjSum.mp hx)).elim
    · exact (notMem_empty _ (inl_mem_disjSum.mp hy)).elim
    · exact congrArg Sum.inr
        (ha (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy) (Sum.inr_le_inr_iff.mp hxy))
  · rintro (x|x) (y|y) hx hy hxy
    · exact (notMem_empty _ (inl_mem_disjSum.mp hy)).elim
    · exact hxy.elim Sum.not_inl_le_inr Sum.not_inr_le_inl
    · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim
    · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim

def bucket (cw : β → ℕ) (T u : ℕ) := level (ideals β) (mass cw T) u

structure Twin (σ : Scope) (cw : β → ℕ) (P : ℕ) where
  lo : ℕ
  hi : ℕ
  first : Popular (ideals β) (mass cw σ.T) P lo
  second : Popular (ideals β) (mass cw σ.T) P hi
  apart : lo+σ.E < hi

theorem twin (hb : Suitable σ wt β)
    (hg : Fintype.card β ≤ 2^σ.g) (hp : 2*σ.q*2^((σ.g+1)*σ.p) ≤ P)
    (ht : σ.E+σ.E ≤ top) (hn : ¬Dominant cw top)
    (hG : Flat wt e G) (hc : σ.h ≤ G.card)
    (hl : Legal (combined wt cw) σ.T σ.h σ.p e) :
    Nonempty (Twin σ cw P) := by
  obtain ⟨x,y,ha,hh,hs⟩ := populous ht (fun I => mass_range I hb.ext) hb.ext
    (mass_count hg hG hc hl) hp hn
  exact ⟨x,y,ha,hh,hs⟩

end
end Erdos1183.Terminal.Giant
