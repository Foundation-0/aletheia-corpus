import Foundations.Band

/-! The untouched columns count each earlier bounded set in their
own extension. All enumeration graphs belong to the stated world. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration Limit.Packing
variable {M V G X : Z} {α β δ : Ord}

def column (W b G : Z) := (prod omegaZ b).sep fun z =>
  ∃ i ∈ omegaZ, ∃ y ∈ b, z = pair i y ∧ ∃ a ∈ W, a = pair i b ∧ ∃ p ∈ G, pair a y ∈ p

theorem column_mem (m : ModelsZF M) {b : Z} (hb : b ∈ M) (hg : G ∈ M) :
    column M b G ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 3) → Z) =>
    ∃ i ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair i y ∧
      ∃ a ∈ W, a = pair i (v (some 1)) ∧ ∃ p ∈ v (some 2), pair a y ∈ p) := by firstOrder
  exact c.sep m (m.product m.omega_mem hb) ![omegaZ,b,G]
    (by intro i; fin_cases i; exact m.omega_mem; exact hb; exact hg)

theorem read_column (m : ModelsZF M) {b i y : Z} (hb : b ∈ M) :
    pair i y ∈ column M b G ↔ i ∈ omegaZ ∧ y ∈ b ∧ ∃ p ∈ G, pair (pair i b) y ∈ p := by
  constructor
  · intro h
    obtain ⟨a,ha,u,hu,e,_,_,rfl,k⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨ha,hu,k⟩
  exact fun ⟨hi,hy,h⟩ => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hy⟩,i,hi,y,hy,rfl,_,
    m.ordered (m.trans _ m.omega_mem hi) hb,rfl,h⟩

theorem column_lists (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (lo : α ≤ β) (hi : β < δ)
    (gen : RevGen M (band α δ) G) : Lists (extension M G) omegaZ β.toZFSet := by
  have hb := low m hd hi
  have hq := band_mem m hd (low m hd (lo.trans_lt hi))
  have base := revBase m hq
  have v := base.zf gen
  have bv := base.ground gen hb
  refine ⟨_,column_mem v bv (base.generic_mem gen),?_,?_⟩
  · intro i x y hx hy
    obtain ⟨_,_,p,hp,e⟩ := (read_column v bv).mp hx
    obtain ⟨_,_,q,hq',f⟩ := (read_column v bv).mp hy
    obtain ⟨r,hr,u,w⟩ := together gen hp hq'
    exact (levy_mem.mp (mem_sep.mp (gen.cond _ hr)).1).2.1 (u e) (w f)
  intro y hy
  let D := (band α δ).sep fun p => ∃ i ∈ omegaZ, ∃ a ∈ M,
    a = pair i β.toZFSet ∧ pair a y ∈ p
  have hm : D ∈ M := by
    have c : Expressible (fun W (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ a ∈ W, a = pair i (v (some 1)) ∧ pair a (v (some 2)) ∈ v none) := by
      firstOrder
    exact c.sep m hq ![omegaZ,β.toZFSet,y]
      (by intro j; fin_cases j; exact m.omega_mem; exact hb; exact m.trans _ hb hy)
  have hits : ∃ p ∈ G, p ∈ D := by
    apply revMeet m hq gen hm sep_subset
    intro p hp
    obtain ⟨n,f⟩ := fresh_row (gen.cond _ hp) lo hi
    exact ⟨_,mem_sep.mpr ⟨f y hy,_,natZ_in_omega n,_,m.ordered (natZ_mem m n) hb,
      rfl,mem_insert _ _⟩,fun _ k => mem_insert_iff.mpr (.inr k)⟩
  obtain ⟨p,hp,k⟩ := hits
  obtain ⟨i,hi',_,_,rfl,h⟩ := (mem_sep.mp k).2
  exact ⟨i,hi',(read_column v bv).mpr ⟨hi',hy,p,hp,h⟩⟩

theorem count_old (m : ModelsZFC M) (large : ExtendibleIn M δ ∨ SupercompactIn M δ)
    (lt : α < δ) (v : ModelsZF V) (sub : M ⊆ V) (gen : RevGen V (band α δ) G)
    (hx : X ∈ M) (small : X.rank < δ) :
    Lists (extension V G) omegaZ X := by
  obtain ⟨β,l,f,hf,fn,c⟩ := large.elim
    (fun h => Bounds.small_rank m h small) (fun h => Magidor.small_rank m h small)
  have hd := sub (cardinal_of_either large).2.1
  have a := revBase v (band_mem v hd (low v hd lt))
  have w := a.zf gen
  have inside : M ⊆ extension V G := fun _ h => a.ground gen (sub h)
  have e : Lists (extension V G) β.toZFSet (rankIn M X.rank) :=
    ⟨f,inside hf,isFunc_unique fn,c⟩
  have l' := max_lt lt l
  have u := column_lists v hd (le_max_left α β) l' gen
  have r := e.adjust (Limit.Packing.sub (le_max_right α β))
    (show X ⊆ rankIn M X.rank from fun _ h => rankIn_iff.mpr ⟨m.1.trans _ hx h,rank_lt_of_mem h⟩)
  exact u.chain r w w.omega_mem (a.ground gen (low v hd l')) (inside hx)

theorem earlier_small (large : ExtendibleIn M δ ∨ SupercompactIn M δ) (m : ModelsZF M)
    (lt : α < δ) : (levy α).rank < δ := by
  have lim := (cardinal_of_either large).2.limit m (cardinal_of_either large).1.le
  have k := (Ordinal.rank_toZFSet α).trans_lt lt
  have r := rank_prod_lt lim (rank_prod_lt lim
    ((Ordinal.rank_toZFSet _).trans_lt (cardinal_of_either large).1) k) k
  exact (rank_mono (show levy α ⊆ (ambient α.toZFSet).powerset from sep_subset)).trans_lt
    ((rank_powerset _).trans_lt (lim.succ_lt r))

end
end UniversalDet.Foundations
