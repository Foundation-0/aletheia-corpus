import Cutoffs.Read

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

theorem member_larger (m : ModelsZF D) (card : CardinalIn D κ) (inf : Ordinal.omega0 ≤ κ)
    (h : y ∈ κ.toZFSet) : ∃ x ∈ κ.toZFSet, y ∈ x := by
  obtain ⟨η,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ((card.limit m inf).succ_lt l),
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ η)⟩

theorem cover_limit (m : ModelsZF D) (hi : I ∈ D) (oi : I.IsOrdinal)
    (hl : L ∈ D) (ol : L.IsOrdinal) (lim : ∀ y ∈ L, ∃ x ∈ L, y ∈ x)
    (u : IsMeasure D I U) {f : Z → Z} (hf : Fn D f) (s : ∀ i ∈ I, f i ⊆ L)
    (all : ∀ y ∈ L, AE U fun i => y ∈ f i)
    (small : ∀ x ∈ L, AE U fun i => ¬ Emb D I (f i ∩ x)) :
    Lists D (prod I I) L ∨ Lists D (prod (prod I I) I) L := by
  have old (i : Z) (a : i ∈ I) := hf.val (m.trans _ hi a)
  by_cases t : ∃ x ∈ L, ∀ i ∈ I, ∀ y ∈ f i, At D L (f i) I y → y ∈ x
  · obtain ⟨x,hx,b⟩ := t
    left
    apply read_rows m hl ol hi hi hf
    intro y hy
    obtain ⟨i,a,c,d⟩ := ((all _ hy).and u (small _ hx)).get u
    refine ⟨_,a,s _ a,(bounded_row m hl ol (old _ a) (s _ a) oi ?_).2 y c⟩
    rintro ⟨z,e,k⟩
    obtain ⟨G,hg,v,w⟩ := previous m hl ol (s _ a) k
    exact d ⟨G,hg,fun j hj => mem_inter.mpr ⟨(mem_inter.mp (v j hj)).1,
      (ol.mem hx).mem_trans (mem_inter.mp (v j hj)).2 (b _ a _ e k)⟩,w⟩
  right
  let p (j : Z) := ⋃₀ (L.sep (At D L (f j) I))
  have hg : pickGraph D L ∈ D := (pick m hl ol (A := L) (fun _ h => h)).member
  have hp : Fn D p := by
    unfold p At Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  have cof (y : Z) (a : y ∈ L) : ∃ j ∈ I, p j ∈ L ∧ y ∈ p j := by
    obtain ⟨x,hx,l⟩ := lim y a
    have bad : ¬ ∀ j ∈ I, ∀ z ∈ f j, At D L (f j) I z → z ∈ x :=
      fun e => t ⟨x,hx,e⟩
    push Not at bad
    obtain ⟨j,c,z,b,d,e⟩ := bad
    have hz := s _ c b
    have eq : p j = z := singleton_union hz (fun _ _ =>
      ⟨fun h => Listing.value_unique (pick m hl ol (s _ c)) h d,by rintro rfl; exact d⟩)
    exact ⟨j,c,eq.symm ▸ hz,eq.symm ▸ ((ol.mem hz).notMem_iff_subset (ol.mem hx)).mp e l⟩
  clear_value p
  let row (q : Z) := L.sep fun y => ∃ j ∈ I, ∃ i ∈ I, q = pair j i ∧ y ∈ f i ∧ y ∈ p j
  have code : Fn D row := by unfold row; model
  apply read_rows m hl ol (m.product hi hi) hi code
  intro y hy
  obtain ⟨j,a,hx,t⟩ := cof y hy
  obtain ⟨i,b,c,d⟩ := ((all _ hy).and u (small _ hx)).get u
  have eq : row (pair j i) = f i ∩ p j := by
    ext z
    unfold row
    rw [mem_sep,mem_inter]
    constructor
    · rintro ⟨_,r,_,k,_,e,v⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact v
    exact fun e => ⟨s _ b e.1,j,a,i,b,rfl,e⟩
  refine ⟨_,pair_mem_prod.mpr ⟨a,b⟩,sep_subset,?_⟩
  rw [eq]
  exact ⟨_,(short_fiber m (eq ▸ code.val (m.ordered (m.trans _ hi a) (m.trans _ hi b)))
    (pick m hl ol (fun _ h => s _ b (mem_inter.mp h).1)) oi d (mem_inter.mpr ⟨c,t⟩))⟩

theorem covercount (m : ModelsZF D) (card : CardinalIn D β) (inf : Ordinal.omega0 ≤ β)
    (n : Next D β ν) (u : IsMeasure D β.toZFSet U) {f : Z → Z}
    (hf : Fn D f) (s : ∀ i ∈ β.toZFSet, f i ⊆ ν.toZFSet)
    (all : ∀ y ∈ ν.toZFSet, AE U fun i => y ∈ f i)
    (small : ∀ x ∈ ν.toZFSet, AE U fun i => ∃ j ∈ β.toZFSet, Emb D (f i ∩ x) j) :
    False := by
  have h := card.1
  have d := m.product h h
  have l := Limit.Packing.square m h inf
  have sm (x : Z) (a : x ∈ ν.toZFSet) : AE U fun i => ¬ Emb D β.toZFSet (f i ∩ x) := by
    apply (small _ a).mono u
    intro i b v e
    obtain ⟨j,hj,f,hf,l,q⟩ := v
    obtain ⟨η,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    obtain ⟨g,hg,p,r⟩ := e
    have sub : Emb D β.toZFSet η.toZFSet := emb_of_fn m h (q := fun x => ev f (ev g x))
      (by model) (fun _ t => l _ (p _ t)) (fun _ t _ z eq => r _ t _ z (q _ (p _ t) _ (p _ z) eq))
    exact (sub.lists m h (m.trans _ h hj)).contra m card lt
  apply n.large
  rcases cover_limit m h (isOrdinal_toZFSet _) n.mem (isOrdinal_toZFSet _)
    (fun _ => member_larger m (n.initial m h) (inf.trans (n.above m h).le)) u hf s all
    sm with k|k
  · exact l.chain k m h d n.mem
  · have w := l.chain (Lists.square l m h d) m h d (m.product d d)
    have k' : Lists D (prod (prod β.toZFSet β.toZFSet) (prod β.toZFSet β.toZFSet)) ν.toZFSet := by
      obtain ⟨G,hg,r,c⟩ := k
      let read (p : Z) := ⋃₀ ν.toZFSet.sep fun y => ∃ i ∈ prod β.toZFSet β.toZFSet,
        ∃ j ∈ β.toZFSet, p = pair i (pair j j) ∧ pair (pair i j) y ∈ G
      have hn := n.mem
      apply lists_fn m (m.product d d) (f := read) (by unfold read; model)
      intro y a
      obtain ⟨p,t,b⟩ := c _ a
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp t
      refine ⟨_,pair_mem_prod.mpr ⟨hi,pair_mem_prod.mpr ⟨hj,hj⟩⟩,singleton_union a ?_⟩
      intro z _
      constructor
      · rintro ⟨x,_,y,_,e,v⟩
        obtain ⟨rfl,t⟩ := pair_inj.mp e
        obtain rfl := (pair_inj.mp t).1
        exact r v b
      rintro rfl
      exact ⟨_,hi,_,hj,rfl,b⟩
    exact w.chain k' m h (m.product d d) n.mem


end
end UniversalDet.Cutoffs
