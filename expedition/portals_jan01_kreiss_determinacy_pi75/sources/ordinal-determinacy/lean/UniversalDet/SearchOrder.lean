import UniversalDet.SearchListing

/-! The maximal ordinal portion already lists every member of the set. -/
namespace UniversalDet.Search.Code.Listing
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M X D G a f : Z}

theorem domain_ordinal (eq : ∀ i, i ∈ D ↔ ∃ x, Index M X G i x) :
    D.IsOrdinal := by
  apply ordinal_iff.mp
  intro i hi j hj
  obtain ⟨x,h⟩ := (eq _).mp hi
  refine ⟨(eq j).mpr ?_,fun _ hk => h.ordinal.mem_trans hk hj⟩
  obtain ⟨a,ha,g,hg,p,hi,_⟩ := h
  have ja := (ordinal_iff.mp p.1).mem_trans hj hi
  obtain ⟨y,hy,_⟩ := p.2.1.2 j ja
  exact ⟨y,a,ha,g,hg,p,ja,hy⟩

theorem max_portion (m : ModelsZF M) (hx : X ∈ M) (s : Selection M X) :
    ∃ D ∈ M, ∃ f ∈ M, Portion M X s.graph D f ∧
      ∀ i x, P₂ i x ∈ f ↔ Index M X s.graph i x := by
  obtain ⟨D,hd,eq⟩ := domain m hx s
  let f := (prod D X).sep (fun z => ∃ i ∈ D, ∃ x ∈ X, z = P₂ i x ∧ Index M X s.graph i x)
  have e : Expressible (fun W (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ x ∈ v (some 1), v none = P₂ i x ∧ Index W
        (v (some 1)) (v (some 2)) i x) := by
    unfold Index Portion OrdinalTest Unused
    firstOrder
  have hf : f ∈ M := e.sep m (m.product hd hx) ![D,X,s.graph]
    (by intro i; fin_cases i; exact hd; exact hx; exact s.member)
  have entry (i x : Z) : P₂ i x ∈ f ↔ Index M X s.graph i x := by
    constructor
    · intro h
      obtain ⟨j,_,y,_,e,p⟩ := (mem_sep.mp h).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact p
    · intro h
      have hi := (eq _).mpr ⟨x,h⟩
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,h.element⟩,i,hi,x,h.element,rfl,h⟩
  refine ⟨D,hd,f,hf,⟨ordinal_iff.mpr (domain_ordinal eq),⟨sep_subset,?_⟩,?_⟩,entry⟩
  · intro i hi
    obtain ⟨x,h⟩ := (eq _).mp hi
    exact ⟨x,(entry _ _).mpr h,fun y hy => value_unique s ((entry i y).mp hy) h⟩
  · intro i hi
    obtain ⟨x,h⟩ := (eq _).mp hi
    have hh := (entry i x).mpr h
    obtain ⟨a,ha,g,hg,p,hi',b⟩ := h
    obtain ⟨A,hA,u,hx,k⟩ := p.have hi' b
    refine ⟨A,hA,u.change ?_,x,hx,k,hh⟩
    intro j hj y _
    have ja := (ordinal_iff.mp p.1).mem_trans hj hi'
    rw [entry]
    constructor
    · exact fun h => ⟨a,ha,g,hg,p,ja,h⟩
    · intro h
      obtain ⟨z,hz,_⟩ := p.2.1.2 _ ja
      rw [value_unique s h ⟨a,ha,g,hg,p,ja,hz⟩]
      exact hz

theorem unused_internal (m : ModelsZF M) (hx : X ∈ M) (hd : D ∈ M) (hf : f ∈ M) :
    ∃ A ∈ M, Unused X D f A := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ i ∈ v (some 0), ¬ P₂ i (v none) ∈ v (some 1)) := by firstOrder
  have h := e.sep m hx ![D,f] (by intro i; fin_cases i; exact hd; exact hf)
  exact ⟨_,h,fun _ hz => sep_subset hz,fun z hz => by rw [mem_sep,and_iff_right hz]; rfl⟩

theorem extend {A x : Z} (p : Portion M X G D f) (ha : A ∈ M)
    (u : Unused X D f A) (h : x ∈ A) (e : P₂ A x ∈ G) :
    Portion M X G (insert D D) (insert (P₂ D x) f) := by
  have ord := ordinal_iff.mp p.1
  have hx := u.1 x h
  have old (i : Z) (hi : i ∈ D) (y : Z) :
      P₂ i y ∈ f ↔ P₂ i y ∈ insert (P₂ D x) f := by
    rw [mem_insert_iff,pair_inj]
    exact ⟨Or.inr,fun h => h.resolve_left (fun eq => ZFSet.mem_irrefl D (eq.1 ▸ hi))⟩
  refine ⟨ordinal_iff.mpr (isOrdinal_succ ord),⟨?_,?_⟩,?_⟩
  · intro z hz
    rcases mem_insert_iff.mp hz with rfl|k
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,hx⟩
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (p.2.1.1 k)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ hi,hy⟩
  · intro i hi
    rcases mem_insert_iff.mp hi with rfl|k
    · refine ⟨x,mem_insert _ _,fun y hy => ?_⟩
      rcases mem_insert_iff.mp hy with r|r
      · exact (pair_inj.mp r).2
      exact (ZFSet.mem_irrefl _ (pair_mem_prod.mp (p.2.1.1 r)).1).elim
    · obtain ⟨y,hy,uniq⟩ := p.2.1.2 i k
      exact ⟨y,(old _ k y).mp hy,fun z hz => uniq _ ((old _ k z).mpr hz)⟩
  · intro i hi
    rcases mem_insert_iff.mp hi with rfl|k
    · exact ⟨A,ha,u.change (fun j hj y _ => old j hj y),x,h,e,mem_insert _ _⟩
    obtain ⟨B,hB,v,y,hy,hg,r⟩ := p.2.2 i k
    exact ⟨B,hB,v.change (fun j hj z _ => old j (ord.mem_trans hj k) z),y,hy,hg,
      (old i k y).mp r⟩

/-- Actual well-ordering in the model, with an ordinal as domain. -/
theorem wellorder (m : ModelsZF M) (ac : ChoiceIn M) (hx : X ∈ M) :
    ∃ D ∈ M, D.IsOrdinal ∧ ∃ e : El D ≃ El X, letterZ e ∈ M := by
  obtain ⟨s⟩ := selection_exists m ac hx
  obtain ⟨D,hd,f,hf,p,eq⟩ := max_portion m hx s
  have onto (x : Z) (h : x ∈ X) : ∃ i ∈ D, P₂ i x ∈ f := by
    by_contra! no
    obtain ⟨A,ha,u⟩ := unused_internal m hx hd hf
    have ne : A.Nonempty := ⟨x,(u.2 _ h).mpr no⟩
    obtain ⟨y,hy,hg,_⟩ := s.picks A ha (fun {_} => u.1 _) ne
    have hi : Index M X s.graph D y :=
      ⟨_,m.adjoin hd hd,_,m.adjoin (m.ordered hd (m.trans _ ha hy)) hf,
        extend p ha u hy hg,mem_insert _ _,mem_insert _ _⟩
    exact ZFSet.mem_irrefl D (pair_mem_prod.mp (p.2.1.1 ((eq _ _).mpr hi))).1
  have hit (i : El D) : ∃ y : El X, P₂ i.val y.val ∈ f := by
    obtain ⟨y,hy,_⟩ := p.2.1.2 _ i.property
    exact ⟨⟨_,(pair_mem_prod.mp (p.2.1.1 hy)).2⟩,hy⟩
  let r (i : El D) := (hit i).choose
  have hr (i : El D) : P₂ i.val (r i).val ∈ f := (hit i).choose_spec
  have bij : Function.Bijective r := by
    constructor
    · intro i j h
      have b := hr i
      rw [h] at b
      exact Subtype.ext (index_unique s ((eq _ _).mp b) ((eq _ _).mp (hr j)))
    · intro y
      obtain ⟨i,hi,k⟩ := onto _ y.property
      exact ⟨⟨i,hi⟩,Subtype.ext ((p.2.1.2 _ hi).unique (hr ⟨i,hi⟩) k)⟩
  refine ⟨D,hd,ordinal_iff.mp p.1,Equiv.ofBijective r bij,?_⟩
  have graph : letterZ r = f := by
    ext z
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := mem_range.mp h
      exact hr i
    · intro h
      obtain ⟨i,hi,y,_,rfl⟩ := mem_prod.mp (p.2.1.1 h)
      exact (letterZ_at r ⟨i,hi⟩ _).mpr ((p.2.1.2 _ hi).unique (hr ⟨i,hi⟩) h)
  change letterZ r ∈ M
  rw [graph]
  exact hf

end
end UniversalDet.Search.Code.Listing
