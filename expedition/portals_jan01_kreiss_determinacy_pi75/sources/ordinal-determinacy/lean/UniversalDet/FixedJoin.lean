import UniversalDet.FixedRecord

/-!
# Synchronizing two records by a single descending sequence

A stronger condition keeps a previously met request. At each step we
meet the same request twice. The lower bound is taken in the full order
and need not itself lie in z.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

theorem join (b : Base D P R) (dc : DC D) (closed : LiteralClosed D P R)
    (hq : q ∈ P) (hv : V ∈ D) (hz : z ∈ CountableIn D X) (zq : q ∈ z)
    (he : E ∈ D) (hf : F ∈ D) (left : Local P R q V z E) (right : Local P R q V z F) :
    ∃ t ∈ P, relates R t q ∧ Covers P R V z E t ∧ Covers P R V z F t := by
  let A := cone P R q z
  have iz := (countable_parts hz).1
  have ia : A ∈ D := cone_in b hq iz
  have base := induced_base b ia sep_subset
  let O := (prod A z).sep fun d =>
    ∃ t ∈ A, ∃ a ∈ z, d = pair t a ∧ Hit P R V z E t a ∧ Hit P R V z F t a
  have ho : O ∈ D := by
    have code : Expressible (fun _ (v : Option (Fin 7) → Z) =>
        ∃ t ∈ v (some 0), ∃ a ∈ v (some 1), v none = pair t a ∧
          Hit (v (some 2)) (v (some 3)) (v (some 4)) (v (some 1)) (v (some 5)) t a ∧
          Hit (v (some 2)) (v (some 3)) (v (some 4)) (v (some 1)) (v (some 6)) t a) := by
      unfold Hit Offers Included relates
      firstOrder
    exact code.sep b.model (b.model.product ia iz) ![A,z,P,R,V,E,F] (by
      intro i; fin_cases i
      · exact ia
      · exact iz
      · exact b.order.conditions
      · exact b.order.order
      · exact hv
      · exact he
      · exact hf)
  have add (t) (ht : t ∈ A) (a) (ha : a ∈ z) :
      ∃ u ∈ A, relates (induced R A) u t ∧ pair u a ∈ O := by
    obtain ⟨r,hr,rt,h⟩ := left.step b ha ht
    obtain ⟨u,hu,ur,k⟩ := right.step b ha hr
    exact ⟨u,hu,imposed.mpr ⟨b.chain ur rt,hu,ht⟩,
      mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hu,ha⟩,_,hu,_,ha,rfl,h.mono b ur,k⟩⟩
  have ne : A.Nonempty := ⟨q,mem_sep.mpr ⟨hq,zq,b.reflexive hq⟩⟩
  obtain ⟨f,mf,desc,cov⟩ := cover_countable base dc ho hz ⟨_,zq⟩ ne add
  let l : Play (Letter P) := fun n => ⟨(f n).val,sep_subset (f n).property⟩
  obtain ⟨t,ht,bound⟩ := closed l mf (fun n => (imposed.mp (desc n)).1)
  have both (a) (ha : a ∈ z) : Hit P R V z E t a ∧ Hit P R V z F t a := by
    obtain ⟨i,hit⟩ := cov _ ha
    obtain ⟨_,_,_,_,e,left',right'⟩ := (mem_sep.mp hit).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨left'.mono b (bound i),right'.mono b (bound i)⟩
  exact ⟨t,ht,b.chain (bound 0) (mem_sep.mp (f 0).property).2.2,
    fun a ha => (both a ha).1,fun a ha => (both a ha).2⟩

end
end UniversalDet.Fixed
