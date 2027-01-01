import UniversalDet.IterationInterpret

/-! Internalizing the lifted elementary map using its evaluation graphs.
All coding is done in the final universe W. -/
namespace UniversalDet.Iteration
open ZFSet
noncomputable section

variable {F : UniformForcing} {M N V U G H W : Z} {j l : Z → Z}

theorem descend_graph (m : ModelsZF W) (hM : M ∈ W) (hN : N ∈ W)
    (hV : V ∈ W) (hU : U ∈ W) (hj : graphOn M j ∈ W)
    (h1 : graphOn M (val G) ∈ W) (h2 : graphOn N (val H) ∈ W)
    (src : Evaluates M V G) (e : Elementary (fun _ => False) V U l)
    (into : ∀ t ∈ M, j t ∈ N) (com : ∀ t ∈ M, l (val G t) = val H (j t)) :
    graphOn V l ∈ W := by
  let rel := fun x y : Z => ∃ t ∈ M, ∃ u ∈ N,
    pair t u ∈ graphOn M j ∧ pair t x ∈ graphOn M (val G) ∧ pair u y ∈ graphOn N (val H)
  have eq : graphOn V l = filterPairs (prod V U) rel := by
    ext r
    constructor
    · intro hr
      obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hr
      obtain ⟨t,ht,rfl⟩ := (src _).mp hx
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,e.maps hx⟩,t,ht,_,into t ht,
        pair_graphOn.mpr ⟨ht,rfl⟩,pair_graphOn.mpr ⟨ht,rfl⟩,
        pair_graphOn.mpr ⟨into t ht,com t ht⟩⟩
    · intro hr
      obtain ⟨hp,x,y,rfl,t,ht,u,_,htu,htx,huy⟩ := mem_sep.mp hr
      rw [(pair_graphOn.mp htu).2] at huy
      exact pair_graphOn.mpr ⟨(pair_mem_prod.mp hp).1,by
        rw [(pair_graphOn.mp htx).2,(pair_graphOn.mp huy).2,com _ ht]⟩
  rw [eq]
  let v : Fin 5 → Z := ![M,N,graphOn M j,graphOn M (val G),graphOn N (val H)]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact hM
    · exact hN
    · exact hj
    · exact h1
    · exact h2
  let k := fun i : Fin 5 => some (some (some i))
  have h : Expressible (fun _ (r : Option (Option (Option (Fin 5))) → Z) =>
      ∃ t ∈ r (k 0), ∃ u ∈ r (k 1), pair t u ∈ r (k 2) ∧
        pair t (r (some none)) ∈ r (k 3) ∧ pair u (r none) ∈ r (k 4)) := by firstOrder
  obtain ⟨p,hp⟩ := h
  have hprod := m.product hV hU
  apply m.filter hprod _ v hv p
  intro x hx y hy z hz
  apply hp W m.trans _ (bindVar y (bindVar x (bindVar z v)))
  rintro (_|_|_|i)
  · exact hy
  · exact hx
  · exact m.trans _ hprod hz
  · exact hv i

theorem LiftData.internal (d : LiftData F M N V U G H j)
    (m : ModelsZF W) (hm : M.IsTransitive) (hn : N.IsTransitive)
    (hv : V.IsTransitive) (hu : U.IsTransitive)
    (hM : M ∈ W) (hN : N ∈ W) (hV : V ∈ W) (hU : U ∈ W)
    (hj : graphOn M j ∈ W) (hg : G ∈ W) (hh : H ∈ W) :
    ∃ l : Z → Z, graphOn V l ∈ W ∧ Elementary (fun _ => False) V U l ∧
      ∀ t ∈ M, l (val G t) = val H (j t) := by
  obtain ⟨l,e,com⟩ := d.lifted
  have a := valuation_graph m hm hv hM hV hg (fun t ht => (d.source _).mpr ⟨t,ht,rfl⟩)
  have b := valuation_graph m hn hu hN hU hh (fun t ht => (d.target _).mpr ⟨t,ht,rfl⟩)
  exact ⟨l,descend_graph m hM hN hV hU hj a b d.source e d.elem.1 com,e,com⟩

end
end UniversalDet.Iteration
