import Erdos1183.TerminalClearance
import Erdos1183.TerminalResidueBound

/-! Retain original ideals throughout the refinement. A changed-position
record is supported on items permanently fixed by the new anchors. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {d m T : ℕ} {F E : Finset (Finset α)}
variable {B U C V I J H X Y W D : Finset α} {x : α}

def clampIdeal (B U I : Finset α) : Finset α := B ∪ (I ∩ U)

omit [PartialOrder α] [Fintype α] in
theorem clamp_on (hx : x ∈ U \ B) : x ∈ clampIdeal B U I ↔ x ∈ I := by
  obtain ⟨hu,hb⟩ := mem_sdiff.mp hx
  simp [clampIdeal,hu,hb]

omit [PartialOrder α] [Fintype α] in
theorem clamp_trace (hy : Y ⊆ U \ B) : Y ∩ clampIdeal B U I = Y ∩ I := by
  ext x
  by_cases hx : x ∈ Y
  · simp only [mem_inter,clamp_on (hy hx)]
  · simp [hx]

theorem Valid.clamp (h : Valid B U) (hi : IsIdeal I) : clampIdeal B U I ∈ box B U :=
  mem_box.mpr ⟨h.lo.union (hi.inter h.hi),subset_union_left,union_subset h.sub inter_subset_right⟩

omit [Fintype α] in
theorem Peaks.clamp (hp : Peaks wt d I H) (h : Valid B U) (hs : H ⊆ U \ B) :
    Peaks wt d (clampIdeal B U I) H := by
  refine ⟨h.lo.union (hp.ideal.inter h.hi),?_,hp.equal,?_⟩
  · exact fun _ hx => (clamp_on (hs hx)).mpr (hp.sub hx)
  intro x y hx hy hxy
  rcases mem_union.mp hy with hy | hy
  · exact ((mem_sdiff.mp (hs hx)).2 (h.lo hxy hy)).elim
  exact hp.maximal hx (mem_inter.mp hy).1 hxy

def Targets (wt : α → ℕ) (d m : ℕ) (B U : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ I ∈ F, ∃ H, Peaks wt d I H ∧ H ⊆ U \ B ∧ m ≤ H.card

omit [Fintype α] in
theorem Targets.ideal (ht : Targets wt d m B U F) (hi : I ∈ F) : IsIdeal I := by
  obtain ⟨_,h,-,-⟩ := ht I hi
  exact h.ideal

omit [Fintype α] in
theorem Targets.sub (ht : Targets wt d m B U F) (hs : E ⊆ F) :
    Targets wt d m B U E := fun I hi => ht I (hs hi)

/-- Positions in the old moving region disagreeing with their new
forced values after W is made freely movable. -/
noncomputable def changes (B U W I : Finset α) : Finset α :=
  (U \ B).filter fun x =>
    (x ∈ I ∧ x ∉ ceilBox U W) ∨ (x ∉ I ∧ x ∈ floorBox B W)

@[simp] theorem mem_changes :
    x ∈ changes B U W I ↔ x ∈ U \ B ∧
      ((x ∈ I ∧ x ∉ ceilBox U W) ∨ (x ∉ I ∧ x ∈ floorBox B W)) := mem_filter

theorem Varies.after_free (h : Varies F (U \ B)) (hv : Valid (floorBox B W) (ceilBox U W))
    (hd : ∀ I ∈ F, changes B U W I = D) :
    Varies F (ceilBox U W \ floorBox B W) := by
  intro I hi J hj x hx hn
  have hs := h I hi J hj hx hn
  have he : changes B U W I = changes B U W J := (hd I hi).trans (hd J hj).symm
  have hU : x ∈ ceilBox U W := by
    by_contra hU
    have hI := (mem_changes (W := W)).mpr ⟨hs,Or.inl ⟨hx,hU⟩⟩
    rw [he] at hI
    rcases (mem_changes.mp hI).2 with h' | h'
    · exact hn h'.1
    exact hU (hv.sub h'.2)
  refine mem_sdiff.mpr ⟨hU,?_⟩
  intro hB
  have hJ := (mem_changes (W := W)).mpr ⟨hs,Or.inr ⟨hn,hB⟩⟩
  rw [← he] at hJ
  rcases (mem_changes.mp hJ).2 with h' | h'
  · exact h'.2 hU
  exact h'.1 hx

theorem changes_inside (hi : IsIdeal I) (hw : W ⊆ clampIdeal B U I) (hv : Valid B U) :
    changes B U W I ⊆ W.biUnion (above (clampIdeal B U I \ B)) := by
  intro x hx
  obtain ⟨hs,hx⟩ := mem_changes.mp hx
  have hl := (mem_box.mp (hv.clamp hi)).1
  rcases hx with ⟨hx,hx'⟩ | ⟨hx,hx'⟩
  · have hu : x ∈ upSet W := by
      by_contra h
      exact hx' (mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
    obtain ⟨y,hy,hyx⟩ := mem_upSet.mp hu
    exact mem_biUnion.mpr ⟨y,hy,mem_above.mpr
      ⟨mem_sdiff.mpr ⟨(clamp_on hs).mpr hx,(mem_sdiff.mp hs).2⟩,hyx⟩⟩
  · obtain ⟨y,hy,hxy⟩ := mem_predSet.mp ((mem_union.mp hx').resolve_left (mem_sdiff.mp hs).2)
    exact (hx ((clamp_on hs).mp (hl hxy.le (hw hy)))).elim

theorem changes_outside (hi : IsIdeal I) (hw : Disjoint W (clampIdeal B U I))
    (hv : Valid B U) :
    changes B U W I ⊆ W.biUnion (below (U \ clampIdeal B U I)) := by
  intro x hx
  obtain ⟨hs,hx⟩ := mem_changes.mp hx
  have hl := (mem_box.mp (hv.clamp hi)).1
  rcases hx with ⟨hx,hx'⟩ | ⟨hx,hx'⟩
  · have hu : x ∈ upSet W := by
      by_contra h
      exact hx' (mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
    obtain ⟨y,hy,hyx⟩ := mem_upSet.mp hu
    exact (disjoint_left.mp hw hy (hl hyx ((clamp_on hs).mpr hx))).elim
  · obtain ⟨y,hy,hxy⟩ := mem_predSet.mp ((mem_union.mp hx').resolve_left (mem_sdiff.mp hs).2)
    exact mem_biUnion.mpr ⟨y,hy,mem_below.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1,fun h => hx ((clamp_on hs).mp h)⟩,hxy.le⟩⟩


theorem Peaks.changes (h : Peaks wt d I W) :
    Terminal.changes B U W I ⊆ W := by
  intro x hx
  obtain ⟨hs,hx⟩ := mem_changes.mp hx
  rcases hx with ⟨hx,hx'⟩ | ⟨hx,hx'⟩
  · have hu : x ∈ upSet W := by
      by_contra h
      exact hx' (mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
    obtain ⟨y,hy,hyx⟩ := mem_upSet.mp hu
    exact h.maximal hy hx hyx ▸ hy
  · obtain ⟨y,hy,hxy⟩ := mem_predSet.mp ((mem_union.mp hx').resolve_left (mem_sdiff.mp hs).2)
    exact (hx (h.ideal hxy.le (h.sub hy))).elim

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem union_cost {β : Type*} [DecidableEq β] {F : Finset β} {L : α → Finset β}
    (hs : F ⊆ W.biUnion L) (ht : ∀ x ∈ W, (L x).card ≤ T) :
    F.card ≤ W.card*T := by
  calc
    F.card ≤ (W.biUnion L).card := card_le_card hs
    _ ≤ ∑ x ∈ W, (L x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ W, T := sum_le_sum ht
    _ = W.card*T := by rw [sum_const,Nat.nsmul_eq_mul]

variable {g s t : ℕ}

omit [PartialOrder α] in
theorem choose_record (F : Finset (Finset α)) (P : Finset α → Finset α → Prop)
    (hg : Fintype.card α ≤ 2^g) (hn : F.Nonempty)
    (hp : ∀ I ∈ F, ∃ W, W.card ≤ s ∧ P I W) :
    ∃ W E, E ⊆ F ∧ E.Nonempty ∧ (∀ I ∈ E, P I W) ∧
      F.card ≤ 2^((g+1)*s) * E.card := by
  let R := (univ : Finset (Finset α)).filter fun W => W.card ≤ s
  let L := fun W => F.filter (fun I => P I W)
  have hc : ∀ I ∈ F, ∃ W ∈ R, I ∈ L W := by
    intro I hi
    obtain ⟨W,hw,h⟩ := hp I hi
    exact ⟨W,mem_filter.mpr ⟨mem_univ _,hw⟩,mem_filter.mpr ⟨hi,h⟩⟩
  have hr : R.card ≤ 2^((g+1)*s) := small_records hg (fun _ h => (mem_filter.mp h).2)
  obtain ⟨W,_,hn',hm⟩ := large_branch F R L hn hc
  exact ⟨W,L W,filter_subset _ _,hn',fun _ h => (mem_filter.mp h).2,
    hm.trans (Nat.mul_le_mul_right _ hr)⟩

theorem choose_changes (F : Finset (Finset α)) (B U : Finset α)
    (P : Finset α → Finset α → Prop)
    (hg : Fintype.card α ≤ 2^g) (hn : F.Nonempty)
    (hp : ∀ I ∈ F, ∃ W, W.card ≤ s ∧ (changes B U W I).card ≤ t ∧ P I W) :
    ∃ W D E, E ⊆ F ∧ E.Nonempty ∧ (∀ I ∈ E, P I W) ∧
      (∀ I ∈ E, changes B U W I = D) ∧ F.card ≤ 2^((g+1)*(s+t)) * E.card := by
  obtain ⟨W,F',hf,hn',hp',hm⟩ := choose_record F
    (fun I W => (changes B U W I).card ≤ t ∧ P I W) hg hn hp
  obtain ⟨D,E,he,hn'',hd,hm'⟩ := choose_record F' (fun I D => changes B U W I = D) hg hn'
    (s := t) (fun I hi => ⟨_,(hp' I hi).1,rfl⟩)
  refine ⟨W,D,E,he.trans hf,hn'',fun I hi => (hp' I (he hi)).2,hd,?_⟩
  rw [Nat.mul_add,Nat.pow_add,Nat.mul_assoc]
  exact hm.trans (Nat.mul_le_mul_left _ hm')

end Erdos1183.Terminal
