import UniversalDet.SuccessorCount

/-!
# Reading off an internally coded descending sequence

Countable closure is not needed for this construction. Only DC in the
target of the embedding is used.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M N X Y B R O E : Z}

theorem reading (b : Base M B R) (dc : DC M) (he : E ∈ M) (h : ListDense B R E)
    (ne : B.Nonempty) :
    ∃ f : Play (Letter B), playZ f ∈ M ∧
      ∀ i, relates R (f (i+1)).val (f i).val ∧ pair (natZ i) (f (i+1)).val ∈ E := by
  obtain ⟨q,hq⟩ := ne
  let a : Letter (prod B omegaZ) := ⟨_,pair_mem_prod.mpr ⟨hq,natZ_in_omega 0⟩⟩
  obtain ⟨f,hf,h0,step⟩ := dc _ (b.model.product b.order.conditions b.model.omega_mem)
    _ (walk_mem b he) (walk_total h) a
  obtain ⟨p,n,mem,eq⟩ := walk_unpair b.model b.order.conditions f hf
  have first := (eq 0).symm.trans (congrArg Subtype.val h0)
  have h0' : (p 0).val = q ∧ n 0 = natZ 0 := pair_inj.mp first
  have iter (i) : Succ (n i) (n (i+1)) ∧ relates R (p (i+1)).val (p i).val ∧
      pair (n i) (p (i+1)).val ∈ E := by
    have k := step i
    simp only [walk,mem_sep] at k
    obtain ⟨_,x,_,y,_,e,_,_,_,_,_,_,_,_,hx,hy,l⟩ := k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rw [eq] at hx hy
    obtain ⟨rfl,rfl⟩ := pair_inj.mp hx
    obtain ⟨rfl,rfl⟩ := pair_inj.mp hy
    exact l
  have index (i) : natZ i = n i := by
    induction i with
    | zero => exact h0'.2.symm
    | succ i ih => exact (succ_iff i _).mp (by rw [ih]; exact (iter i).1)
  refine ⟨p,mem,fun i => ?_⟩
  rw [index i]
  exact (iter i).2

theorem cover_countable (b : Base M B R) (dc : DC M) (ho : O ∈ M)
    (hx : X ∈ CountableIn M Y) (ne : X.Nonempty) (nb : B.Nonempty)
    (add : ∀ q ∈ B, ∀ x ∈ X, ∃ r ∈ B, relates R r q ∧ pair r x ∈ O) :
    ∃ f : Play (Letter B), playZ f ∈ M ∧ (∀ i, relates R (f (i+1)).val (f i).val) ∧
      ∀ x ∈ X, ∃ i : ℕ, pair (f i).val x ∈ O := by
  obtain ⟨x,hx'⟩ := ne
  obtain ⟨w,hw,fn,surj⟩ := ((mem_sep.mp hx).2).resolve_left (fun e => e ⟨x,hx',rfl⟩)
  let E := (prod omegaZ B).sep fun z => ∃ n ∈ omegaZ, ∃ q ∈ B, z = pair n q ∧
    ∃ u ∈ X, pair n u ∈ w ∧ pair q u ∈ O
  have he : E ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 5) → Z) =>
        ∃ n ∈ v (some 0), ∃ q ∈ v (some 1), v none = pair n q ∧
          ∃ u ∈ v (some 2), pair n u ∈ v (some 3) ∧ pair q u ∈ v (some 4)) := by firstOrder
    exact code.sep b.model (b.model.product b.model.omega_mem b.order.conditions)
      ![omegaZ,B,X,w,O] (by
        intro i; fin_cases i
        · exact b.model.omega_mem
        · exact b.order.conditions
        · exact (countable_parts hx).1
        · exact hw
        · exact ho)
  have d : ListDense B R E := by
    intro n hn q hq
    obtain ⟨y,k,_⟩ := fn.2 _ hn
    have hy := (pair_mem_prod.mp (fn.1 k)).2
    obtain ⟨r,hr,l,t⟩ := add _ hq _ hy
    exact ⟨r,hr,l,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hn,hr⟩,_,hn,_,hr,rfl,y,hy,k,t⟩⟩
  obtain ⟨f,hf,h⟩ := reading b dc he d nb
  refine ⟨f,hf,fun i => (h i).1,?_⟩
  intro y hy
  obtain ⟨n,hn,k⟩ := surj _ hy
  obtain ⟨i,rfl⟩ := omegaZ_cases hn
  obtain ⟨u,_,q,_,e,z,_,l,t⟩ := (mem_sep.mp (h i).2).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨i+1,(fn.2 _ hn).unique l k ▸ t⟩

theorem seed_base (b : Base M B R) (j : Image M) (n : ModelsZF j.target)
    (hm : imageSupport j.map B ∈ j.target) :
    Base j.target (imageSupport j.map B) (induced (j.map R) (imageSupport j.map B)) := by
  have m := b.model
  refine ⟨n,hm,n.intersection (j.elem.maps b.order.order) (n.product hm hm),
    fun _ l => (mem_inter.mp l).2,?_,?_⟩
  · intro x hx
    obtain ⟨t,rfl⟩ := mem_range.mp hx
    exact imposed.mpr ⟨j.elem.entry m.trans j.trans b.order.order (b.reflexive t.property),hx,hx⟩
  intro x y z l k
  obtain ⟨u,hx,hy⟩ := imposed.mp l
  obtain ⟨v,_,hz⟩ := imposed.mp k
  have rel (s t : Letter B) :
      relates (j.map R) (j.map s.val) (j.map t.val) ↔ relates R s.val t.val := by
    have hs := b.point s.property
    have ht := b.point t.property
    unfold relates
    rw [← j.elem.ordered m.trans j.trans hs ht (m.ordered hs ht)]
    exact (j.elem.mem (m.ordered hs ht) b.order.order).symm
  obtain ⟨p,rfl⟩ := mem_range.mp hx
  obtain ⟨q,rfl⟩ := mem_range.mp hy
  obtain ⟨r,rfl⟩ := mem_range.mp hz
  exact imposed.mpr ⟨(rel p r).mpr (b.chain ((rel p q).mp u) ((rel q r).mp v)),hx,hz⟩

end
end UniversalDet.Successor
