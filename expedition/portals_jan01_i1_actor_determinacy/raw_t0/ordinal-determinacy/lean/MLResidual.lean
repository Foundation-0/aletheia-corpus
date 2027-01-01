import MLCapture
import MLCohen
import UniversalDet.ColumnProject
import UniversalDet.SuccessorQuotient

/-! Separate an arbitrary internal set of cell positions.
    The quotient retains the full matrix as a condition. -/
namespace UniversalDet.MitchellChoice.Cut
noncomputable section
open ZFSet Iteration Forcing Search.Code Search.Code.Collapse
variable {M I P H p q x y z : Z} {κ δ : Ord}

def cell (M I : Z) (δ : Ord) := prod I (rankIn M δ)

def residual (P C : Z) := P.sep fun p => ∀ t ∈ p, t ∉ C

theorem residual_mem {C : Z} (m : ModelsZF M) (hp : P ∈ M) (hc : C ∈ M) :
    residual P C ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∀ t ∈ v none, t ∉ v (some 0)) := by firstOrder
  exact e.sep m hp ![C] (by intro i; fin_cases i; exact hc)

abbrev Q (M : Z) (κ δ : Ord) := Columns.order M κ δ
abbrev rest (M I : Z) (κ δ : Ord) := residual (Q M κ δ) (cell M I δ)
abbrev remnant (M I : Z) (κ δ : Ord) (H : Z) :=
  Successor.tail (Q M κ δ) (reverse (Q M κ δ)) (rest M I κ δ) (reverse (rest M I κ δ)) H

variable (r : Columns.Ready M κ δ) (hi : I ∈ M)
include r

theorem at_cell (hp : p ∈ Q M κ δ) (a : pair x y ∈ p) :
    pair x y ∈ cell M I δ ↔ x ∈ I :=
  pair_mem_prod.trans (and_iff_left (pair_mem_prod.mp ((r.mem.mp hp).sub a)).2)

include hi

theorem base : Base M (rest M I κ δ) (reverse (rest M I κ δ)) :=
  ⟨r.model,reverse_order r.model (residual_mem r.model r.internal
    (r.model.product hi (r.model.rank_mem r.height)))⟩

theorem delete (hp : p ∈ Q M κ δ) : p \ cell M I δ ∈ rest M I κ δ := by
  obtain ⟨hm,u,⟨i,h,f,hf,a,b⟩,w⟩ := r.mem.mp hp
  exact mem_sep.mpr ⟨r.mem.mpr ⟨r.model.difference hm (r.model.product hi
    (r.model.rank_mem r.height)),
    fun {_ _ _} l j => u (mem_sdiff.mp l).1 (mem_sdiff.mp j).1,
    ⟨i,h,f,hf,a,fun _ ⟨y,k⟩ => b _ ⟨y,(mem_sdiff.mp k).1⟩⟩,
    fun _ l => w _ (mem_sdiff.mp l).1⟩,fun _ l => (mem_sdiff.mp l).2⟩

omit r hi in
theorem greatest (hq : q ∈ rest M I κ δ)
    (le : relates (reverse (Q M κ δ)) p q) : q ⊆ p \ cell M I δ :=
  fun _ t => mem_sdiff.mpr ⟨(reverse_mem.mp le).2.2 t,(mem_sep.mp hq).2 _ t⟩

theorem proj : Projection (Q M κ δ) (reverse (Q M κ δ))
    (rest M I κ δ) (reverse (rest M I κ δ)) := by
  refine ⟨sep_subset,fun _ a _ b e => reverse_mem.mpr
    ⟨sep_subset a,sep_subset b,(reverse_mem.mp e).2.2⟩,?_⟩
  intro p hp
  have h := delete r hi hp
  refine ⟨_,h,reverse_mem.mpr ⟨hp,sep_subset h,fun _ a => (mem_sdiff.mp a).1⟩,
    fun _ b t => reverse_mem.mpr ⟨h,b,greatest b t⟩,?_⟩
  intro q hq k
  have l := (reverse_mem.mp k).2.2
  have a := r.mem.mp (sep_subset hq)
  have b := r.mem.mp hp
  have both : p ∪ q ∈ Q M κ δ := by
    apply r.mem.mpr
    apply r.union b a
    intro x y z t u
    have v : x ∉ I := fun j => (mem_sep.mp hq).2 _ u ((at_cell r (sep_subset hq) u).mpr j)
    exact a.2.1 (l (mem_sdiff.mpr ⟨t,fun j => v ((at_cell r hp t).mp j)⟩)) u
  exact ⟨_,both,reverse_mem.mpr ⟨both,hp,fun _ j => mem_union.mpr (.inl j)⟩,
    reverse_mem.mpr ⟨both,sep_subset hq,fun _ j => mem_union.mpr (.inr j)⟩⟩

theorem in_remnant (h : Generic M (rest M I κ δ) (reverse (rest M I κ δ)) H) :
    p ∈ remnant M I κ δ H ↔ p ∈ Q M κ δ ∧ p \ cell M I δ ∈ H := by
  constructor
  · intro j
    obtain ⟨hp,q,hq,l⟩ := mem_sep.mp j
    have a := delete r hi hp
    exact ⟨hp,h.upward q hq _ a (l _ a (reverse_mem.mpr
      ⟨hp,sep_subset a,fun _ k => (mem_sdiff.mp k).1⟩))⟩
  rintro ⟨hp,k⟩
  exact mem_sep.mpr ⟨hp,_,k,fun _ a l => reverse_mem.mpr ⟨h.cond _ k,a,greatest a l⟩⟩

theorem factor {G : Z} (g : Generic M (Q M κ δ) (reverse (Q M κ δ)) G) :
    let H := G ∩ rest M I κ δ
    let T := remnant M I κ δ H
    Generic M (rest M I κ δ) (reverse (rest M I κ δ)) H ∧
    Generic (extension M H) T (Successor.induced (reverse (Q M κ δ)) T) G ∧
    extension M G = extension (extension M H) G := by
  have l := proj r hi
  have h := l.generic r.model.trans r.model.sep r.base.order (fun _ t => t) g
  exact ⟨h,Successor.tail_generic r.base (base r hi) l g h rfl,
    Successor.quotient_world r.base (base r hi) g h rfl⟩

#print axioms factor
end
end UniversalDet.MitchellChoice.Cut
