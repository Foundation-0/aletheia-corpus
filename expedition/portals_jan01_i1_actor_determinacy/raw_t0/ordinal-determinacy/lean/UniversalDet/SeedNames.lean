import UniversalDet.SeedReflect

/-! Short sequences transfer by choosing names in the larger
extension. All choices are from one ordinal-covered set of names. -/
namespace UniversalDet.Seed
open ZFSet Iteration Forcing
noncomputable section
variable {M W V X F A B T I g f : Z}

theorem val_graph (m : ModelsZF W) (ha : A ∈ W) (hg : g ∈ W) : graphOn A (val g) ∈ W := by
  have h := m.rank_mem (m.rankOrdinal ha)
  apply m.restrictGraph (X := rankIn W A.rank) _ ha
    (fun _ k => rankIn_iff.mpr ⟨m.trans _ ha k,rank_lt_of_mem k⟩)
  apply valuation_graph m (rankIn_trans m.trans _) (rankIn_trans m.trans _) h h hg
  intro x hx
  obtain ⟨hw,lt⟩ := rankIn_iff.mp hx
  exact rankIn_iff.mpr ⟨val_mem m hg hw,(val_rank g x).trans_lt lt⟩

theorem name_space (m : ModelsZF M) (v : Evaluates M V g) (hx : X ∈ V) :
    ∃ A ∈ M, ∀ x ∈ X, ∃ z ∈ A, val g z = x := by
  obtain ⟨t,ht,rfl⟩ := (v _).mp hx
  refine ⟨_,m.rank_mem (m.rankOrdinal ht),?_⟩
  intro x hx
  obtain ⟨z,p,_,hp,rfl⟩ := mem_val.mp hx
  exact ⟨z,rankIn_iff.mpr ⟨fst_in m.trans (m.trans _ ht hp),first_lower hp⟩,rfl⟩

theorem covered_range (m : ModelsZF W) (ha : A ∈ W) (hx : X ∈ W)
    (ht : T ∈ W) (u : UniqueValues T) (c : Covered W A) (hits : ∀ x ∈ X, ∃ z ∈ A, pair z x ∈ T) :
    Covered W X := by
  obtain ⟨D,hD,o,f,hf,k,h⟩ := c
  refine ⟨D,hD,o,_,m.compose_mem hD ha hx hf ht,?_,?_⟩
  · intro i x y ex ey
    obtain ⟨_,_,a,_,ia,ax⟩ := pair_mem_compose.mp ex
    obtain ⟨_,_,b,_,ib,by'⟩ := pair_mem_compose.mp ey
    obtain rfl := k ia ib
    exact u ax by'
  · intro x hm
    obtain ⟨z,hz,e⟩ := hits x hm
    obtain ⟨i,hi,p⟩ := h z hz
    exact ⟨i,hi,pair_mem_compose.mpr ⟨hi,hm,z,hz,p,e⟩⟩

theorem covered_val (m : ModelsZF W) (ha : A ∈ W) (hx : X ∈ W) (hg : g ∈ W)
    (c : Covered W A) (hits : ∀ x ∈ X, ∃ z ∈ A, val g z = x) : Covered W X := by
  apply covered_range m ha hx (val_graph m ha hg) _ c
  · intro x h
    obtain ⟨z,hz,rfl⟩ := hits x h
    exact ⟨z,hz,pair_graphOn.mpr ⟨hz,rfl⟩⟩
  · exact fun {_ _ _} k l => (pair_graphOn.mp k).2.trans (pair_graphOn.mp l).2.symm

theorem select_names (m : ModelsZF W) (hi : I ∈ W) (hx : X ∈ W)
    (ha : A ∈ W) (hf : F ∈ W) (hg : g ∈ W) (func : IsFunc I X F) (c : Covered W A)
    (hits : ∀ x ∈ X, ∃ z ∈ A, val g z = x) :
    ∃ f ∈ W, IsFunc I A f ∧ F = compose I A X f (graphOn A (val g)) := by
  let G := graphOn A (val g)
  have hG : G ∈ W := val_graph m ha hg
  let R := (prod I A).sep fun t => ∃ i ∈ I, ∃ z ∈ A, t = pair i z ∧
    ∃ x ∈ X, pair i x ∈ F ∧ pair z x ∈ G
  have code : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ i ∈ v (some 0), ∃ z ∈ v (some 1), v none = pair i z ∧
        ∃ x ∈ v (some 2), pair i x ∈ v (some 3) ∧ pair z x ∈ v (some 4)) := by firstOrder
  have hr : R ∈ W := code.sep m (m.product hi ha) ![I,A,X,F,G]
    (by intro j; fin_cases j; exact hi; exact ha; exact hx; exact hf; exact hG)
  obtain ⟨f,hf,u,s,b,d⟩ := selector m hi ha hr c
  have ok : IsFunc I A f := by
    refine ⟨b,?_⟩
    intro i h
    obtain ⟨x,p,_⟩ := func.2 _ h
    have xX := (pair_mem_prod.mp (func.1 p)).2
    obtain ⟨z,hz,rfl⟩ := hits x xX
    obtain ⟨a,_,e⟩ := d i h ⟨z,hz,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,hz⟩,i,h,z,hz,rfl,
      _,xX,p,pair_graphOn.mpr ⟨hz,rfl⟩⟩⟩
    exact ⟨a,e,fun _ k => u k e⟩
  have read {i z : Z} (e : pair i z ∈ f) : pair i (val g z) ∈ F := by
    obtain ⟨a,_,b,_,eq,x,_,k,l⟩ := (mem_sep.mp (s e)).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rwa [← (pair_graphOn.mp l).2]
  refine ⟨f,hf,ok,?_⟩
  ext t
  constructor
  · intro e
    obtain ⟨i,h,x,k,rfl⟩ := mem_prod.mp (func.1 e)
    obtain ⟨z,p,_⟩ := ok.2 i h
    have hz := (pair_mem_prod.mp (ok.1 p)).2
    exact pair_mem_compose.mpr ⟨h,k,z,hz,p,pair_graphOn.mpr ⟨hz,isFunc_unique func e (read p)⟩⟩
  · intro e
    obtain ⟨i,_,x,_,rfl,z,_,p,q⟩ := mem_pairSep.mp e
    rw [(pair_graphOn.mp q).2]
    exact read p

end
end UniversalDet.Seed
