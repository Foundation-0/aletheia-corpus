import MLTri

/-! The full internal tree of binary words, its order, and the
    ground graph of the triangular permutation. -/
namespace UniversalDet.MitchellChoice.Tri
noncomputable section
open ZFSet Forcing Iteration TA Search.Code
variable {T : Rule} {M t K I J X Y X' Y' p q g L : Z}

def nodes (M K : Z) :=
  filterPairs (prod K (powers M K)) fun i x => ∀ z ∈ x, z ∈ i

def order (M K : Z) :=
  filterPairs (prod (nodes M K) (nodes M K)) fun p q =>
    ∃ i ∈ K, ∃ x ∈ M, ∃ j ∈ K, ∃ y ∈ M,
      p = pair i x ∧ q = pair j y ∧ (∀ z ∈ j, z ∈ i) ∧ Agree j x y

def action (T : Rule) (M K t : Z) :=
  filterPairs (prod (nodes M K) (nodes M K)) fun p q =>
    ∃ i ∈ K, ∃ x ∈ M, ∃ y ∈ M, p = pair i x ∧ q = pair i y ∧ Rel T M t i x y

theorem nodes_mem (m : ModelsZF M) (hk : K ∈ M) : nodes M K ∈ M := by
  have u : Definable (α := Fin 1) (fun _ _ i x => ∀ z ∈ x, z ∈ i) := by
    intro α f i x
    firstOrder
  exact internal_pairs m (m.product hk (m.power _ hk)) (@u) (v := ![K])
    (by intro i; fin_cases i; exact hk)

theorem order_mem (m : ModelsZF M) (hk : K ∈ M) : order M K ∈ M := by
  have u : Definable (α := Fin 1) (fun N v p q =>
      ∃ i ∈ v 0, ∃ x ∈ N, ∃ j ∈ v 0, ∃ y ∈ N,
      p = pair i x ∧ q = pair j y ∧ (∀ z ∈ j, z ∈ i) ∧ Agree j x y) := by
    intro α f i x
    unfold Agree
    firstOrder
  have h := nodes_mem m hk
  exact internal_pairs m (m.product h h) (@u) (v := ![K]) (by intro i; fin_cases i; exact hk)

theorem action_mem (m : ModelsZF M) (hk : K ∈ M) (ht : t ∈ M) (c : Coded T) :
    action T M K t ∈ M := by
  have u : Definable (α := Fin 2) (fun N v p q =>
      ∃ i ∈ v 0, ∃ x ∈ N, ∃ y ∈ N, p = pair i x ∧ q = pair i y ∧ Rel T N (v 1) i x y) := by
    intro α f i j
    apply Expressible.bounded
    apply Expressible.bound
    apply Expressible.bound
    apply Expressible.conj
    · apply Expressible.ordered
    apply Expressible.conj
    · apply Expressible.ordered
    apply rel_code c
  have h := nodes_mem m hk
  exact internal_pairs m (m.product h h) (@u) (v := ![K,t])
    (by intro i; fin_cases i; exact hk; exact ht)

theorem parts (p' : p ∈ nodes M K) : ∃ i x, p = pair i x := by
  unfold nodes filterPairs at p'
  obtain ⟨i,_,x,_,e⟩ := mem_prod.mp (mem_sep.mp p').1
  exact ⟨i,x,e⟩

theorem node (o : K.IsOrdinal) :
    pair I X ∈ nodes M K ↔ I ∈ K ∧ X ∈ M ∧ X ⊆ I := by
  rw [nodes,pair_filterPairs,pair_mem_prod,mem_powers]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2.1,fun _ hx => o.isTransitive _ h.1 (h.2.2 hx)⟩,h.2.2⟩⟩

theorem stepOrder (o : K.IsOrdinal) (p' : pair I X ∈ nodes M K)
    (q' : pair J Y ∈ nodes M K) :
    pair (pair I X) (pair J Y) ∈ order M K ↔ J ⊆ I ∧ Agree J X Y := by
  rw [order,pair_filterPairs,pair_mem_prod,and_iff_right ⟨p',q'⟩]
  constructor
  · rintro ⟨i,_,x,_,j,_,y,_,p,q,a,b⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact ⟨a,b⟩
  obtain ⟨hi,hx,_⟩ := (node o).mp p'
  obtain ⟨hj,hy,_⟩ := (node o).mp q'
  exact fun h => ⟨_,hi,_,hx,_,hj,_,hy,rfl,rfl,h.1,h.2⟩

theorem stepAction (o : K.IsOrdinal) (p' : pair I X ∈ nodes M K)
    (q' : pair J Y ∈ nodes M K) :
    pair (pair I X) (pair J Y) ∈ action T M K t ↔ I = J ∧ Rel T M t I X Y := by
  rw [action,pair_filterPairs,pair_mem_prod,and_iff_right ⟨p',q'⟩]
  constructor
  · rintro ⟨i,_,x,_,y,_,p,q,a⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact ⟨rfl,a⟩
  obtain ⟨hi,hx,_⟩ := (node o).mp p'
  obtain ⟨_,hy,_⟩ := (node o).mp q'
  rintro ⟨rfl,k⟩
  exact ⟨_,hi,_,hx,_,hy,rfl,rfl,k⟩

theorem ground (m : ModelsZF M) (hk : K ∈ M) (o : K.IsOrdinal) :
    GroundOrder M (nodes M K) (order M K) where
  conditions := nodes_mem m hk
  order := order_mem m hk
  domain := by unfold order filterPairs; exact fun _ h => (mem_sep.mp h).1
  refl := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := parts hx
    exact (stepOrder o hx hx).mpr ⟨fun _ h => h,fun _ _ => Iff.rfl⟩
  trans := by
    intro x y z h k
    obtain ⟨a,b⟩ := pair_mem_prod.mp (pair_filterPairs.mp h).1
    obtain ⟨_,c⟩ := pair_mem_prod.mp (pair_filterPairs.mp k).1
    obtain ⟨_,_,rfl⟩ := parts a
    obtain ⟨_,_,rfl⟩ := parts b
    obtain ⟨_,_,rfl⟩ := parts c
    obtain ⟨s,f⟩ := (stepOrder o a b).mp h
    obtain ⟨r,d⟩ := (stepOrder o b c).mp k
    exact (stepOrder o a c).mpr ⟨fun _ t => s (r t),fun i hi => (f i (r hi)).trans (d i hi)⟩

theorem swap (h : pair p q ∈ action T M K t) : pair q p ∈ action (back T) M K t := by
  obtain ⟨a,i,k,x,hx,y,hy,rfl,rfl,r⟩ := pair_filterPairs.mp h
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr (pair_mem_prod.mp a).symm,
    _,k,_,hy,_,hx,rfl,rfl,reverse r⟩

theorem fn (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M) (ht : t ∈ M)
    (c : Coded T) (u : LocalRule T M t K) :
    IsFunc (nodes M K) (nodes M K) (action T M K t) := by
  refine ⟨by unfold action filterPairs; exact sep_subset,?_⟩
  intro p hp
  obtain ⟨i,x,rfl⟩ := parts hp
  obtain ⟨hi,hx,_⟩ := (node o).mp hp
  obtain ⟨y,hy,sy,r⟩ := solve m ht (o.mem hi) (m.trans _ hk hi) (o.isTransitive _ hi) c u hx
  have k := (node o).mpr ⟨hi,hy,sy⟩
  refine ⟨_,(stepAction o hp k).mpr ⟨rfl,r⟩,?_⟩
  intro q hq
  have q' := (pair_mem_prod.mp (pair_filterPairs.mp hq).1).2
  obtain ⟨_,_,rfl⟩ := parts q'
  obtain ⟨rfl,v⟩ := (stepAction o hp q').mp hq
  obtain ⟨_,hz,sz⟩ := (node o).mp q'
  exact congrArg (pair _) (unique (o.mem hi) (o.isTransitive _ hi) u hx hz hy sz sy v r)

theorem automatic (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M) (ht : t ∈ M)
    (c : Coded T) (u : LocalRule T M t K)
    (fixed : ∀ p ∈ L, pair p p ∈ action T M K t) :
    Permutes (nodes M K) (order M K) L (action T M K t) := by
  have f := fn m o hk ht (coded_back c) (local_back u)
  refine ⟨fn m o hk ht c u,?_,?_,?_,fixed⟩
  · intro y hy
    obtain ⟨x,hx,e⟩ := (isFunc_iff.mp f).2.2 y hy
    exact ⟨x,hx,swap e⟩
  · intro x _ y _ z hz a b
    exact (f.2 _ hz).unique (swap a) (swap b)
  intro p hp q hq s hs v hv a b
  obtain ⟨i,x,rfl⟩ := parts hp
  obtain ⟨j,y,rfl⟩ := parts hq
  obtain ⟨_,w,rfl⟩ := parts hs
  obtain ⟨_,z,rfl⟩ := parts hv
  obtain ⟨rfl,r⟩ := (stepAction o hp hs).mp a
  obtain ⟨rfl,d⟩ := (stepAction o hq hv).mp b
  obtain ⟨_,hx,_⟩ := (node o).mp hp
  obtain ⟨hj,hy,_⟩ := (node o).mp hq
  obtain ⟨_,hw,_⟩ := (node o).mp hs
  obtain ⟨_,hz,_⟩ := (node o).mp hv
  rw [stepOrder o hp hq,stepOrder o hs hv]
  apply and_congr_right
  intro sub
  exact ⟨agree (o.mem hj) (o.isTransitive _ hj) u hx hy hw hz (restrict r sub) d,
    agree (o.mem hj) (o.isTransitive _ hj) (local_back u) hw hz hx hy
      (reverse (restrict r sub)) (reverse d)⟩

#print axioms action_mem
#print axioms automatic
end
end UniversalDet.MitchellChoice.Tri
