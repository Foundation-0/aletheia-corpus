import UniversalDet.IterationDecisions

/-! Reindexing the actual families of coordinate domains. Inactive
master entries are assigned the empty set in the prefix model. -/

namespace UniversalDet.Iteration
open ZFSet
noncomputable section
variable {W A B C R S G : Z} {κ τ : Ord}

theorem compose_function (hr : IsFunc A B R) (hs : IsFunc B C S) :
    IsFunc A C (compose A B C R S) := by
  constructor
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_pairSep.mp hz
    exact pair_mem_prod.mpr ⟨hx,hy⟩
  intro x hx
  obtain ⟨y,hy,_⟩ := hr.2 x hx
  have hyb := (pair_mem_prod.mp (hr.1 hy)).2
  obtain ⟨z,hz,_⟩ := hs.2 y hyb
  have hzc := (pair_mem_prod.mp (hs.1 hz)).2
  refine ⟨z,pair_mem_compose.mpr ⟨hx,hzc,y,hyb,hy,hz⟩,?_⟩
  intro t ht
  obtain ⟨_,_,b,_,hb,hbt⟩ := pair_mem_compose.mp ht
  exact isFunc_unique hs ((isFunc_unique hr hb hy) ▸ hbt) hz

def mask (A B R G : Z) :=
  filterPairs (prod A (insert (∅ : Z) B))
    (fun s t => (s ∈ G ∧ pair s t ∈ R) ∨ (s ∉ G ∧ t = ∅))

theorem mask_value {s t : Z} (funR : IsFunc A B R) (hs : s ∈ A) :
    pair s t ∈ mask A B R G ↔ (s ∈ G ∧ pair s t ∈ R) ∨ (s ∉ G ∧ t = ∅) := by
  rw [mask,pair_filterPairs]
  apply and_iff_right_of_imp
  intro h
  apply pair_mem_prod.mpr
  refine ⟨hs,mem_insert_iff.mpr ?_⟩
  exact (h.imp (fun hh => (pair_mem_prod.mp (funR.1 hh.2)).2) And.right).symm

theorem mask_function (funR : IsFunc A B R) :
    IsFunc A (insert (∅ : Z) B) (mask A B R G) := by
  constructor
  · unfold mask filterPairs
    exact sep_subset
  intro s hs
  by_cases hm : s ∈ G
  · obtain ⟨t,ht,hu⟩ := funR.2 s hs
    refine ⟨t,(mask_value funR hs).mpr (.inl ⟨hm,ht⟩),?_⟩
    intro y hy
    exact hu y (((mask_value funR hs).mp hy).resolve_right (fun hh => hh.1 hm)).2
  · refine ⟨∅,(mask_value funR hs).mpr (.inr ⟨hm,rfl⟩),?_⟩
    intro y hy
    exact (((mask_value funR hs).mp hy).resolve_left (fun hh => hm hh.1)).2

theorem insert_empty (m : ModelsZF W) (hb : B ∈ W) : insert (∅ : Z) B ∈ W := by
  rw [insert_eq]
  exact m.un (by simpa only [pair_eq_singleton] using m.pair _ m.empty _ m.empty) hb

theorem mask_mem (m : ModelsZF W) (ha : A ∈ W) (hb : B ∈ W)
    (hr : R ∈ W) (hg : G ∈ W) : mask A B R G ∈ W := by
  let v : Fin 3 → Z := ![G,R,∅]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact hg
    · exact hr
    · exact m.empty
  have h : Expressible (fun _ (r : Option (Option (Option (Fin 3))) → Z) =>
      (r (some none) ∈ r (some (some (some 0))) ∧
        pair (r (some none)) (r none) ∈ r (some (some (some 1)))) ∨
      (r (some none) ∉ r (some (some (some 0))) ∧ r none = r (some (some (some 2))))) := by
    firstOrder
  obtain ⟨p,hp⟩ := h
  have hprod := m.product ha (insert_empty m hb)
  apply m.filter hprod _ v hv p
  intro x hx y hy z hz
  apply hp W m.trans _ (bindVar y (bindVar x (bindVar z v)))
  rintro (_|_|_|i)
  · exact hy
  · exact hx
  · exact m.trans _ hprod hz
  · exact hv i

/-- An ordinal column covering the ground set in the intermediate model. -/
def Column (W : Z) (κ : Ord) (A : Z) : Prop :=
  ∃ α < κ, ∃ f ∈ W, IsFunc α.toZFSet A f ∧ Covers α.toZFSet A f

theorem indexed_mask (m : ModelsZF W) (hκ : κ.toZFSet ∈ W)
    (ha : A ∈ W) (hb : B ∈ W) (hr : R ∈ W) (hg : G ∈ W)
    (funR : IsFunc A B R) (col : Column W κ A)
    {family : Set (Set Z)}
    (members : ∀ x ∈ A, x ∈ G → ∀ y, pair x y ∈ R → (y : Set Z) ∈ family)
    (covers : ∀ s ∈ family, ∃ x ∈ A, x ∈ G ∧ ∃ y, pair x y ∈ R ∧ (y : Set Z) = s) :
    IndexedIn W κ family := by
  obtain ⟨α,hα,f,hf,hff,hcov⟩ := col
  have hαm := m.trans _ hκ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα)
  have hm := mask_mem m ha hb hr hg
  refine ⟨α,hα,_,insert_empty m hb,_,m.compose_mem hαm ha (insert_empty m hb) hf hm,
    compose_function hff (mask_function funR),?_,?_⟩
  · intro i y he
    obtain ⟨_,_,x,hx,_,hxy⟩ := pair_mem_compose.mp he
    rcases (mask_value funR hx).mp hxy with h|h
    · exact .inr (members x hx h.1 y h.2)
    · exact .inl h.2
  · intro s hs
    obtain ⟨x,hx,hxg,y,hxy,rfl⟩ := covers s hs
    obtain ⟨i,hi,hix⟩ := hcov x hx
    have hy := mem_insert_of_mem (∅ : Z) (pair_mem_prod.mp (funR.1 hxy)).2
    exact ⟨i,y,pair_mem_compose.mpr ⟨hi,hy,x,hx,hix,
      (mask_value funR hx).mpr (.inl ⟨hxg,hxy⟩)⟩,rfl⟩

namespace Frame
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D : Z}
    {C : Coding D T} {b c j : Ord} {g : Set P} {φ : P → P}
    {u : Set P → Set.Iio τ → P}

/-- Graph of the evaluation of the domain of each coordinate name.
The relation maps codes of grounded conditions to sets of argument
codes in the prefix extension. -/
structure Domains (C : Coding D T) (j : Ord) (g : Set P) (W : Z) where
  values : Z
  graph : Z
  poset : C.poset ∈ W
  has_values : values ∈ W
  has_graph : graph ∈ W
  function : IsFunc C.poset values graph
  matchesValue : ∀ p y, pair (C.code p) y ∈ graph → (y : Set Z) = domain (T.entries p j g)

/-- The interpreted list is itself in the prefix extension. -/
def ListIn (C : Coding D T) (W : Z) {τ : Ord} (v : Set.Iio τ → P) : Prop :=
  ∃ f ∈ W, IsFunc τ.toZFSet C.poset f ∧
    ∀ i : Set.Iio τ, pair i.val.toZFSet (C.code (v i)) ∈ f

omit [Preorder P] in
theorem list_indexed (m : ModelsZF W) (hκ : κ.toZFSet ∈ W)
    (a : Domains C j g W) (ht : τ < κ) (hu : ListIn C W (u g)) :
    IndexedIn W κ (Set.range fun i => domain (T.entries (u g i) j g)) := by
  obtain ⟨f,hf,funF,hits⟩ := hu
  have htW := m.trans _ hκ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ht)
  refine ⟨τ,ht,_,a.has_values,_,m.compose_mem htW a.poset a.has_values hf a.has_graph,
    compose_function funF a.function,?_,?_⟩
  · intro l X he
    obtain ⟨hl,_,p,_,hp,hx⟩ := pair_mem_compose.mp he
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hl
    let index : Set.Iio τ := ⟨i,hi⟩
    have heq := isFunc_unique funF hp (hits index)
    subst p
    exact Or.inr ⟨index,(a.matchesValue _ _ hx).symm⟩
  · rintro _ ⟨i,rfl⟩
    have hp := (pair_mem_prod.mp (funF.1 (hits i))).2
    obtain ⟨y,hy,_⟩ := a.function.2 _ hp
    have hyV := (pair_mem_prod.mp (a.function.1 hy)).2
    exact ⟨_,y,pair_mem_compose.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property,
      hyV,_,hp,hits i,hy⟩,a.matchesValue _ _ hy⟩

omit [Preorder P] in
theorem image_indexed (m : ModelsZF W) (hκ : κ.toZFSet ∈ W)
    (d : Domains C j g W) (tbl : MasterTable C b c φ)
    (base : tbl.base ∈ W) (table : tbl.table ∈ W)
    (col : Column W κ tbl.base) (gate : G ∈ W)
    (prior : ∀ s, C.code (T.proj b s) ∈ G ↔ T.proj b s ∈ g)
    (ran : ∀ z ∈ tbl.base, ∃ s : P, C.code (T.proj b s) = z) :
    IndexedIn W κ ((fun p => domain (T.entries p j g)) '' T.active b (imageGuards φ) g) := by
  have hrel := m.compose_mem base d.poset d.has_values table d.has_graph
  have hfn := compose_function tbl.graph d.function
  apply indexed_mask m hκ base d.has_values hrel gate hfn col
  · intro x hx hxg y hxy
    obtain ⟨s,rfl⟩ := ran _ hx
    obtain ⟨_,_,p,_,hp,hpy⟩ := pair_mem_compose.mp hxy
    have heq := isFunc_unique tbl.graph hp (tbl.covers s)
    subst p
    exact ⟨φ s,⟨s,rfl,(prior s).mp hxg⟩,(d.matchesValue _ _ hpy).symm⟩
  · rintro _ ⟨p,⟨s,he,hs⟩,rfl⟩
    change φ s = p at he
    subst p
    obtain ⟨hbase,hp⟩ := pair_mem_prod.mp (tbl.graph.1 (tbl.covers s))
    obtain ⟨y,hy,_⟩ := d.function.2 _ hp
    have hyV := (pair_mem_prod.mp (d.function.1 hy)).2
    exact ⟨_,hbase,(prior s).mpr hs,y,pair_mem_compose.mpr
      ⟨hbase,hyV,_,hp,tbl.covers s,hy⟩,d.matchesValue _ _ hy⟩

end Frame
end
end UniversalDet.Iteration
