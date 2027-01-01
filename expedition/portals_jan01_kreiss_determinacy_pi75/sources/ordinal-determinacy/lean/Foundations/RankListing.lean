import Foundations.Regular

/-! Combine the smaller enumerations into a single ground-model graph
on δ. This is needed before a collapse generic can schedule proposals. -/
namespace UniversalDet.Foundations.Magidor
noncomputable section
open ZFSet Order Limit Limit.Hierarchy Limit.Packing Iteration Search.Code
variable {M H V : Z} {δ : Ord}

theorem list_union (m : ModelsZFC M) (card : CardinalIn M δ) (big : Ordinal.omega0 ≤ δ)
    (hv : V ∈ M) (hh : H ∈ M) (u : IsFunc δ.toZFSet V H)
    (small : ∀ i X, pair i X ∈ H → SmallDomain M δ X)
    (cover : ∀ x ∈ V, ∃ i X, pair i X ∈ H ∧ x ∈ X) :
    Packing.Lists M δ.toZFSet V := by
  have d := card.1
  let P := (prod δ.toZFSet (⋃₀ V)).powerset ∩ M
  have hp : P ∈ M := m.1.power _ (m.1.product d (m.1.union _ hv))
  obtain ⟨c,hc,cf,s⟩ := Omega.select m d (m.1.product d hp)
    (options_mem m.1 d d hp hh) (by
      intro i hi
      obtain ⟨t,e⟩ := options_total m.1 d hv hh u small i hi
      exact ⟨_,(pair_mem_prod.mp (options_subset e)).2,e⟩)
  have uniq : ∀ i a f, pair i (pair a f) ∈ c → UniqueValues f := by
    intro i a f e
    obtain ⟨_,_,_,k,_⟩ := option_data s e
    exact k
  apply ((packing m.1 card big).2).chain _ m.1 d (m.1.product d d) hv
  refine ⟨_,flattened_mem m.1 d d hv hc,flat_unique (isFunc_unique cf) uniq,?_⟩
  intro x hx
  obtain ⟨i,Y,e,hy⟩ := cover x hx
  have hi := (pair_mem_prod.mp (u.1 e)).1
  obtain ⟨t,ht,_⟩ := cf.2 _ hi
  obtain ⟨a,ha,f,hf,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (cf.1 ht)).2
  obtain ⟨Z',_,e',_,onto⟩ := option_data s ht
  obtain rfl := isFunc_unique u e e'
  obtain ⟨j,hj,g⟩ := onto x hy
  have low := (isOrdinal_toZFSet _).mem_trans hj ha
  have ij := pair_mem_prod.mpr ⟨hi,low⟩
  exact ⟨_,ij,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ij,hx⟩,
    i,m.1.trans _ d hi,j,m.1.trans _ d low,rfl,_,snd_in m.1.trans (m.1.trans _ hc ht),
    ht,a,m.1.trans _ d ha,f,m.1.trans _ hp hf,rfl,g⟩⟩

theorem list_rank (m : ModelsZFC M) (sc : SupercompactIn M δ) :
    Packing.Lists M δ.toZFSet (rankIn M δ) := by
  have hd := sc.2.1.1
  have hv := m.1.rank_mem hd
  have lim := sc.2.1.limit m.1 sc.1.le
  obtain ⟨H,hh,hist⟩ := entries m.1 hd
    (fun _ l => built m.1 (m.1.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)))
  let R := H ∩ prod δ.toZFSet (rankIn M δ)
  have hr : R ∈ M := m.1.intersection hh (m.1.product hd hv)
  have link (i : Ord) (l : i < δ) : pair i.toZFSet (rankIn M i) ∈ R :=
    mem_inter.mpr ⟨((hist _ l).2 _ (hist _ l).1).mpr rfl,
      pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr l,
        rankIn_iff.mpr ⟨(hist _ l).1,(rankIn_le _ _).trans_lt l⟩⟩⟩
  have u : IsFunc δ.toZFSet (rankIn M δ) R := by
    refine ⟨fun _ e => (mem_inter.mp e).2,?_⟩
    intro i hi
    obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    refine ⟨_,link α l,fun y hy => ?_⟩
    exact ((hist _ l).2 y (snd_in m.1.trans (m.1.trans _ hr hy))).mp (mem_inter.mp hy).1
  apply list_union m sc.2.1 sc.1.le hv hr u
  · intro i X e
    obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp (u.1 e)).1
    obtain rfl := isFunc_unique u e (link α l)
    obtain ⟨β,k,f,hf,g,c⟩ := small_rank m sc l
    exact ⟨_,k,_,hf,isFunc_unique g,c⟩
  intro x hx
  obtain ⟨xm,xr⟩ := rankIn_iff.mp hx
  exact ⟨_,_,link _ (lim.succ_lt xr),rankIn_iff.mpr ⟨xm,lt_succ _⟩⟩

theorem onto_subset (m : ModelsZFC M) (sc : SupercompactIn M δ)
    (hv : V ∈ M) (sub : V ⊆ rankIn M δ) (ne : V.Nonempty) :
    ∃ f ∈ M, Onto δ.toZFSet V f := by
  obtain ⟨_,hf,u,c⟩ := list_rank m sc
  exact UniversalDet.Columns.total m.1 sc.2.1.1 hv ne hf u (fun _ k => c _ (sub k))

end
end UniversalDet.Foundations.Magidor
