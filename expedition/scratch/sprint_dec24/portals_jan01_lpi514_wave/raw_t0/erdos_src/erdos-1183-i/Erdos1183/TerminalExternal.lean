import Erdos1183.TerminalGiantTrail
import Erdos1183.TerminalOverlapScale

/-! RUN with the designated maxima entirely in an independent
incoming family. Every local ideal at the chosen clock label is
retained. No small-copy assumption is used. -/

namespace Erdos1183.Terminal.Run
open Finset
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {J : Tree.Extension α}
variable {u v H M L h p g q s d a : ℕ} {S : Finset ℕ}
variable {W : Finset (Finset β)} {E : Finset (Finset α)}
variable {I : Finset α} {K G : Finset β}

def bundle (E : Finset (Finset α)) (W : Finset (Finset β)) :=
  (E ×ˢ W).image fun z => z.1.disjSum z.2

omit [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β] in
theorem bundle_card (E : Finset (Finset α)) (W : Finset (Finset β)) :
    (bundle E W).card = W.card * E.card := by
  have hi : Function.Injective (fun z : Finset α × Finset β => z.1.disjSum z.2) :=
    fun _ _ h => Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2
  rw [bundle,card_image_of_injective _ hi,card_product,Nat.mul_comm]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem right_peaks (hi : IsIdeal I) (hp : Peaks cw d K G) (wt : α → ℕ) :
    Peaks (combined wt cw) d (I.disjSum K) ((∅ : Finset α).disjSum G) := by
  refine ⟨disj_ideal hi hp.ideal,disjSum_mono (empty_subset _) hp.sub,?_,?_⟩
  · rintro (x|x) hx
    · exact (notMem_empty _ (inl_mem_disjSum.mp hx)).elim
    · exact hp.equal x (inr_mem_disjSum.mp hx)
  · rintro (x|x) (y|y) hx hy hxy
    · exact (notMem_empty _ (inl_mem_disjSum.mp hx)).elim
    · exact (notMem_empty _ (inl_mem_disjSum.mp hx)).elim
    · exact (Sum.not_inr_le_inl hxy).elim
    · exact congrArg Sum.inr (hp.maximal
        (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hy) (Sum.inr_le_inr_iff.mp hxy))

noncomputable def allAt (J : Tree.Extension α) (wt : α → ℕ) (H M s : ℕ) :=
  (ideals α).filter fun I => index J wt H M I.card = s

@[simp] theorem mem_allAt :
    I ∈ allAt J wt H M s ↔ IsIdeal I ∧ index J wt H M I.card = s := by
  simp [allAt]

structure Batch (J : Tree.Extension α) (wt : α → ℕ) (H M s u v : ℕ) : Prop
    extends Giant.Band J wt H M s u v where
  nonempty : (allAt J wt H M s).Nonempty
  within : ∀ I ∈ allAt J wt H M s, u ≤ I.card ∧ I.card ≤ v

theorem batch (hn : (allAt J wt H M s).Nonempty) :
    ∃ u v, Batch J wt H M s u v := by
  obtain ⟨I,hi,hlo⟩ := exists_min_image _ Finset.card hn
  obtain ⟨K,hk,hhi⟩ := exists_max_image _ Finset.card hn
  have he := (mem_allAt.mp hi).2
  have hf := (mem_allAt.mp hk).2
  exact ⟨I.card,K.card,⟨⟨hlo _ hk,card_le_univ K,he.trans hf.symm⟩,hf⟩,hn,
    fun _ h => ⟨hlo _ h,hhi _ h⟩⟩

theorem Batch.varies (hb : Batch J wt H M s u v) (hW : W ⊆ ideals β) :
    Varies (bundle (allAt J wt H M s) W)
      ((largeBlock α β u v ∪ liftBlock (rim J u v) β) ∪ liftBlock (light J u v) β) := by
  have hsub : bundle (allAt J wt H M s) W ⊆ withCarry (allAt J wt H M s) β :=
    image_mono _ (product_subset_product Subset.rfl hW)
  have hv := withCarry_varies (β := β) (Run.varies J (E := allAt J wt H M s)
    (fun I hi => ⟨(mem_allAt.mp hi).1,hb.within I hi⟩))
  exact fun I hi K hk => hv I (hsub hi) K (hsub hk)

theorem Batch.peaks (_hb : Batch J wt H M s u v) (hh : 0 < h)
    (hW : ∀ K ∈ W, High cw L h K) :
    HasPeaks (combined wt cw) (bundle (allAt J wt H M s) W)
      (largeBlock α β u v) (relevant cw univ L) h := by
  intro X hx
  obtain ⟨⟨I,K⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hk⟩ := mem_product.mp hz
  obtain ⟨d,hlo,hhi,G,hp,hc⟩ := hW K hk
  obtain ⟨x,hx⟩ := card_pos.mp (hh.trans_le hc)
  have hd : d ∈ relevant cw univ L := mem_filter.mpr
    ⟨mem_image.mpr ⟨x,mem_univ _,hp.equal _ hx⟩,hlo,hhi⟩
  exact ⟨d,hd,(∅ : Finset α).disjSum G,disjSum_mono (empty_subset _) (subset_univ _),
    right_peaks (mem_allAt.mp hi).1 hp wt,by simpa using hc⟩

theorem Batch.frame (hb : Batch J wt H M s u v) (hh : 0 < h) (hL : H < L)
    (hn : W.Nonempty) (hW : ∀ K ∈ W, High cw L h K)
    (hc : Tree.Cap α q) (hg : (2*q+1+Fintype.card β)*2 < 2^g) :
    Frame (combined wt cw) (bundle (allAt J wt H M s) W) (largeBlock α β u v)
      (liftBlock (rim J u v) β) (liftBlock (light J u v) β)
      (relevant cw univ L) H L h g := by
  have hsub : W ⊆ ideals β := by
    intro K hk
    obtain ⟨_,_,_,_,hp,_⟩ := hW K hk
    exact mem_ideals.mpr hp.ideal
  have h1 := hb.ordered
  have h2 := hb.bound
  have hc' : (body α u v).card ≤ 2*q+1 :=
    (card_le_card (body_sub h1 le_rfl)).trans (zone_card hc h2)
  refine ⟨?_,hb.varies hsub,hb.peaks hh hW,hL,fun _ hm => (mem_filter.mp hm).2,?_,?_,?_,?_,
    largeBlock_convex _ _ _ _,?_,disj_apart (light_apart J u v) _,?_⟩
  · obtain ⟨I,hi⟩ := hb.nonempty
    obtain ⟨K,hk⟩ := hn
    exact ⟨I.disjSum K,mem_image.mpr ⟨(I,K),mem_product.mpr ⟨hi,hk⟩,rfl⟩⟩
  · rintro (x|x) hx
    · exact hb.toStable.rim_light (inl_mem_disjSum.mp hx)
    · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim
  · rw [largeBlock,card_disjSum,card_univ]
    omega
  · rw [liftBlock,card_disjSum,card_empty]
    have := rim_card hc J h1 h2
    omega
  · refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ]
    omega
  · exact disj_convex (light_convex J h1 h2)
      (fun _ _ _ hm _ _ _ => (notMem_empty _ hm).elim)
  · refine disjoint_left.mpr ?_
    rintro (x|x) hx hy
    · exact disjoint_left.mp (rim_disjoint J u v)
        (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
    · exact notMem_empty _ (inr_mem_disjSum.mp hy)

theorem Batch.overlap (hb : Batch J wt H M s u v) (hp : Peaks cw d K G) (hr : h ≤ G.card)
    (hs : ∀ I, IsIdeal I → a + weight (combined wt cw) I ∈ S) :
    ∃ b, AllStarts S (combined wt cw) (liftBlock (light J u v) β) ⟨b,d,h⟩ := by
  have hi : IsIdeal (∅ : Finset α) := fun _ _ _ hx => (notMem_empty _ hx).elim
  refine flat_starts (right_peaks hi hp wt).flat (by simpa using hr) ?_ ?_ hs
  · exact disj_convex (light_convex J hb.ordered hb.bound)
      (fun _ _ _ hm _ _ _ => (notMem_empty _ hm).elim)
  · exact disj_apart (fun _ _ hx _ _ => (notMem_empty _ hx).elim) _

end Erdos1183.Terminal.Run
