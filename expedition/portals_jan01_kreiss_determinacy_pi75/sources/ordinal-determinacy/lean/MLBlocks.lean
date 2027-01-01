import MLBits

/-! Density of initial binary segments and arbitrary extensions
    of such segments in the quotient by the other positions. -/
namespace UniversalDet.MitchellChoice.Cut
noncomputable section
open ZFSet Iteration Forcing Search.Code Search.Code.Collapse Tri TA
variable {M H I J X Y p q x y z i : Z} {κ δ : Ord}

abbrev hole (M : Z) (κ δ : Ord) := cell M (cells κ.toZFSet) δ
abbrev R (M : Z) (κ δ : Ord) := rest M (cells κ.toZFSet) κ δ
abbrev T (M : Z) (κ δ : Ord) (H : Z) := remnant M (cells κ.toZFSet) κ δ H

variable (r : Columns.Ready M κ δ)
include r

theorem entry (hp : p ∈ Q M κ δ) (b : pair (location i) z ∈ p) :
    i ∈ κ.toZFSet ∧ (z = ∅ ∨ z = one) := by
  obtain ⟨a,l,d,_,u,_,e,v⟩ := (r.mem.mp hp).2.2.2 _ b
  obtain ⟨e',rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e'
  exact ⟨l,binary v⟩

theorem bound (hp : p ∈ Q M κ δ) :
    ∃ I ∈ κ.toZFSet, ∀ i z, pair (location i) z ∈ p → i ∈ I := by
  obtain ⟨α,lt,f,hf,u,c⟩ := (r.mem.mp hp).2.2.1
  let K := κ.toZFSet
  let L := α.toZFSet
  have hl := r.model.trans _ r.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have zero : ∅ ∈ K := by simpa [K] using
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans r.infinite)
  let F := filterPairs (prod L K) fun j i =>
    (∃ t ∈ M, t = location i ∧ pair j t ∈ f) ∨
    (i = ∅ ∧ ¬ ∃ a ∈ K, ∃ t ∈ M, t = location a ∧ pair j t ∈ f)
  have code : Definable (α := Fin 4) (fun W v j i =>
      (∃ t ∈ W, t = pair i (v 0) ∧ pair j t ∈ v 1) ∨
      (i = v 2 ∧ ¬ ∃ a ∈ v 3, ∃ t ∈ W, t = pair a (v 0) ∧ pair j t ∈ v 1)) := by
    intro α f j i
    firstOrder
  have hF : F ∈ M := internal_pairs r.model (r.model.product hl r.row) (@code)
    (v := ![one,f,∅,K]) (by intro j; fin_cases j; exact unit_mem r.model; exact hf
                            exact r.model.empty; exact r.row)
  have e : IsFunc L K F := by
    refine ⟨by unfold F filterPairs; exact sep_subset,?_⟩
    intro j hj
    by_cases w : ∃ a ∈ K, ∃ t ∈ M, t = location a ∧ pair j t ∈ f
    · obtain ⟨i,h,t,a,b,d⟩ := w
      refine ⟨i,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hj,h⟩,.inl ⟨t,a,b,d⟩⟩,?_⟩
      intro k hk
      rcases (pair_filterPairs.mp hk).2 with ⟨t',_,b',d'⟩|⟨_,fail⟩
      · exact (pair_inj.mp (b'.symm.trans ((u d' d).trans b))).1
      exact (fail ⟨i,h,t,a,b,d⟩).elim
    refine ⟨∅,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hj,zero⟩,.inr ⟨rfl,w⟩⟩,?_⟩
    intro k hk
    obtain ⟨a,d|d⟩ := pair_filterPairs.mp hk
    · exact (w ⟨k,(pair_mem_prod.mp a).2,d⟩).elim
    exact d.1
  obtain ⟨β,hβ,major⟩ := r.regular α lt F hF e
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (r.limit.succ_lt hβ),?_⟩
  intro i z k
  obtain ⟨j,hj,l⟩ := c _ ⟨_,k⟩
  have hi := (entry r hp k).1
  have a := major j hj i (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hj,hi⟩,
    .inl ⟨_,loc_mem r.model (r.model.trans _ r.row hi),rfl,l⟩⟩)
  obtain ⟨γ,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ_of_le
    (Ordinal.toZFSet_subset_toZFSet_iff.mp a))

theorem finish (hp : p ∈ Q M κ δ) :
    ∃ I X, pair I X ∈ nodes M κ.toZFSet ∧ p ∩ hole M κ δ ⊆ block I X := by
  obtain ⟨I,a,b⟩ := bound r hp
  let X := I.sep fun i => ∃ t ∈ M, t = location i ∧ pair t one ∈ p
  have code : Expressible (fun W (v : Option (Fin 2) → Z) =>
      ∃ t ∈ W, t = pair (v none) (v (some 0)) ∧ pair t (v (some 0)) ∈ v (some 1)) := by
    firstOrder
  have hx : X ∈ M := code.sep r.model (r.model.trans _ r.row a) ![one,p]
    (by intro i; fin_cases i; exact unit_mem r.model; exact (r.mem.mp hp).1)
  refine ⟨I,X,(node (isOrdinal_toZFSet κ)).mpr ⟨a,hx,sep_subset⟩,?_⟩
  intro t ht
  obtain ⟨v,w⟩ := mem_inter.mp ht
  obtain ⟨x,u,z,_,rfl⟩ := mem_prod.mp w
  obtain ⟨i,k,j,l,rfl⟩ := mem_prod.mp u
  obtain rfl := mem_singleton.mp l
  have d := b _ _ v
  refine in_block.mpr ⟨i,d,rfl,?_⟩
  rcases (entry r hp v).2 with e|e
  · have n : i ∉ X := by
      intro hi
      obtain ⟨_,_,rfl,h⟩ := (mem_sep.mp hi).2
      exact one_ne (((r.mem.mp hp).2.1 h v).trans e)
    rw [bit,ite_eq_right n,e]
  have yes : i ∈ X := mem_sep.mpr ⟨d,_,loc_mem r.model (r.model.trans _ r.row k),rfl,e ▸ v⟩
  rw [bit,ite_eq_left yes,e]

theorem block_sub (a : pair I X ∈ nodes M κ.toZFSet) :
    block I X ⊆ hole M κ δ := by
  obtain ⟨i,h,_⟩ := (node (isOrdinal_toZFSet κ)).mp a
  intro t k
  obtain ⟨j,l,rfl⟩ := block_form k
  exact (at_cell r (block_condition r i h) k).mpr
    (pos_iff.mpr ((isOrdinal_toZFSet κ).mem_trans l i))

theorem combine (hp : p ∈ Q M κ δ) (a : pair I X ∈ nodes M κ.toZFSet)
    (cover : p ∩ hole M κ δ ⊆ block I X) :
    p ∪ block I X ∈ Q M κ δ ∧ (p ∪ block I X) \ hole M κ δ = p \ hole M κ δ := by
  have sub := block_sub r a
  obtain ⟨i,h,_⟩ := (node (isOrdinal_toZFSet κ)).mp a
  constructor
  · apply r.mem.mpr
    apply r.union (r.mem.mp hp) (r.mem.mp (block_condition r i h))
    intro x y z u v
    have hx := (at_cell r (block_condition r i h) v).mp (sub v)
    exact block_uv (cover (mem_inter.mpr ⟨u,(at_cell r hp u).mpr hx⟩)) v
  ext t
  rw [mem_sdiff,mem_sdiff,mem_union]
  exact ⟨fun ⟨b,c⟩ => ⟨b.resolve_right (fun d => c (sub d)),c⟩,fun ⟨b,c⟩ => ⟨.inl b,c⟩⟩

#print axioms finish
#print axioms combine
end
end UniversalDet.MitchellChoice.Cut
