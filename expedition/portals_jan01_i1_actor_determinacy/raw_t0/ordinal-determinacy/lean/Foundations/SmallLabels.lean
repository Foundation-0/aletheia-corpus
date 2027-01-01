import Foundations.OrdinalFloor

/-! At a height below δ and with codomain below δ, all visible probes
are in one member of the cut. If a larger ordinal were below the
common image bound their labels would enumerate δ. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
open GHCode Preserve

theorem labels (m : ModelsZFC M) (sc : SupercompactIn M δ) (lt : κ < δ)
    (hk : κ.toZFSet ∈ M) (hy : Y ∈ rankIn M δ) :
    ∃ B ∈ rankIn M δ, ∀ f : Probe M Y κ, f.Visible M → label f ∈ B := by
  have d := Magidor.cut m.1 sc
  obtain ⟨B,hb,sp⟩ := make_space d (Magidor.ranked hk lt) hy
  refine ⟨B,hb,?_⟩
  intro f hf
  have hs : f.support ∈ rankIn M δ := rankIn_iff.mpr ⟨f.inside,f.small.trans lt⟩
  have fn := f.fn
  rw [Cross.same d hs] at fn
  let p : Probe (rankIn M δ) Y κ := ⟨_,_,hs,f.small,fn⟩
  have hp : p.Visible (rankIn M δ) :=
    Foundations.Agreement.closed _ (d.product (countable_in d hs) hy) _ hf fn.1
  exact visible (f := p) d hb sp hp

theorem small_image (b : Board M Y κ M) (sc : SupercompactIn M δ) (lt : κ < δ)
    (hk : κ.toZFSet ∈ M) (hy : Y ∈ rankIn M δ) (r : RepresentsAll b.tower)
    (fix : Fixed b.tower Y) (k : b.tower.Index) :
    (b.tower.images k).map Y ∈ δ.toZFSet := by
  let i := b.tower.images k
  have o := maps_ordinal i.elem b.ground.trans i.trans b.bound b.ordinal
  rw [← o.toZFSet_rank_eq,Ordinal.toZFSet_mem_toZFSet_iff]
  by_contra! le
  have hd := sc.2.1.1
  obtain ⟨B,hb,v⟩ := labels b.model sc lt hk hy
  obtain ⟨H,hh,c⟩ := Persist.catalog_exists b hk r hd
  let L := filterPairs (prod B δ.toZFSet) fun z a => pair a z ∈ H
  have hl : L ∈ M := b.ground.filter (b.ground.product (low hb) hd) _
    (fun _ : Fin 1 => H) (fun _ => hh) (.link none (some none) (some (some (some 0))))
      (fun _ _ _ _ _ _ => Form.sat_link b.ground.trans _ _ _ _ _ hh)
  have q : Limit.Packing.Lists M B δ.toZFSet := by
    refine ⟨_,hl,?_,?_⟩
    · intro z a x p u
      obtain ⟨_,_,rfl,f,hf,rfl,t⟩ := (c _ _).mp (pair_filterPairs.mp p).2
      obtain ⟨_,_,rfl,g,hg,eq,w⟩ := (c _ _).mp (pair_filterPairs.mp u).2
      obtain ⟨e,l⟩ := pair_inj.mp eq
      have j := (b.rep_iff hf).mp t k
      have a' := (b.rep_iff hg).mp w k
      rw [← e,← l] at a'
      exact isFunc_unique (b.lifted hf k) j a'
    · intro a w
      obtain ⟨α,u,rfl⟩ := Ordinal.mem_toZFSet_iff.mp w
      have ub (j) : α.toZFSet ∈ (b.tower.images j).map Y := by
        rw [fix j k,← o.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (u.trans_le le)
      obtain ⟨f,hf,_,z⟩ := Persist.Catalog.covers b hk r hd c u ub
      have a := v f hf
      exact ⟨_,a,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,w⟩,z⟩⟩
  have ne : B.Nonempty := by
    obtain ⟨_,z,_⟩ := q.choose_spec.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr sc.1)
    exact ⟨_,z⟩
  obtain ⟨β,u,F,hf,f⟩ := small_onto b.model sc hb ne
  have p : Limit.Packing.Lists M β.toZFSet B := ⟨_,hf,isFunc_unique f.1,f.2⟩
  have hβ := b.ground.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr u)
  exact (p.chain q b.ground hβ (low hb) hd).contra b.ground sc.2.1 u

end
end UniversalDet.Foundations.Sealing
