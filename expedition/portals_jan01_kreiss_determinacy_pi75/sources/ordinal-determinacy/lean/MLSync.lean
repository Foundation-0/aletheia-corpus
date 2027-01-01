import MLGeneric

/-! A positive test table reads a new name from an initial segment.
    Its truth along a generic eventually coincides with the full verdict
    for each fixed index. The inverse acts on the second table. -/
namespace UniversalDet.MitchellChoice.Tri
noncomputable section
open ZFSet Forcing Iteration TA Search.Code
variable {M K I X Y g h L R s D i r : Z}

def cofinal (K : Z) := ∀ i ∈ K, ∃ J ∈ K, i ∈ J

theorem long (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (lim : cofinal K) (gen : TreeGen M K g) (hi : i ∈ K) :
    ∃ I X, pair I X ∈ g ∧ i ∈ I := by
  let B := (nodes M K).sep fun q => ∃ j ∈ K, ∃ y ∈ M, q = pair j y ∧ i ∈ j
  have code : Expressible (fun N (v : Option (Fin 2) → Z) =>
      ∃ j ∈ v (some 0), ∃ y ∈ N, v none = pair j y ∧ v (some 1) ∈ j) := by firstOrder
  have b : B ∈ M := code.sep m (nodes_mem m hk) ![K,i]
    (by intro a; fin_cases a; exact hk; exact m.trans _ hk hi)
  have den : Dense (fun q => q ∈ nodes M K) (relates (order M K)) B := by
    refine ⟨fun _ z => (mem_sep.mp z).1,?_,?_⟩
    · intro p hp
      obtain ⟨j,y,rfl⟩ := parts hp
      obtain ⟨hj,hy,u⟩ := (node o).mp hp
      rcases (o.mem hi).mem_or_subset (o.mem hj) with a|a
      · exact ⟨_,mem_sep.mpr ⟨hp,_,hj,_,hy,rfl,a⟩,(ground m hk o).refl _ hp⟩
      obtain ⟨k,hk',ik⟩ := lim _ hi
      have t : j ⊆ k := fun _ l => (o.mem hk').isTransitive _ ik (a l)
      have w := (node o).mpr ⟨hk',hy,fun _ l => t (u l)⟩
      exact ⟨_,mem_sep.mpr ⟨w,_,hk',_,hy,rfl,ik⟩,(stepOrder o w hp).mpr ⟨t,fun _ _ => Iff.rfl⟩⟩
    · intro q hq p hp le
      obtain ⟨u,j,_,y,_,rfl,ij⟩ := mem_sep.mp hq
      obtain ⟨k,x,rfl⟩ := parts hp
      have a := (node o).mp hp
      exact mem_sep.mpr ⟨hp,_,a.1,_,a.2.1,rfl,((stepOrder o hp u).mp le).1 ij⟩
  obtain ⟨_,p,q⟩ := gen.meet B b den
  obtain ⟨_,j,_,y,_,rfl,k⟩ := mem_sep.mp q
  exact ⟨j,y,p,k⟩

def seen (M L r i X : Z) :=
  ∃ j ∈ M, ∃ y ∈ M, ∃ p ∈ M, p = pair j y ∧ pair r p ∈ L ∧
    (∀ z ∈ j, z ∈ i) ∧ Agree j X y

theorem seen_agree (a : Agree i X Y) : seen M L r i X → seen M L r i Y := by
  rintro ⟨j,b,y,c,p,d,e,f,u,k⟩
  exact ⟨j,b,y,c,p,d,e,f,u,fun z hz => (a z (u z hz)).symm.trans (k z hz)⟩

theorem seen_iff (a : Agree i X Y) : seen M L r i X ↔ seen M L r i Y :=
  ⟨seen_agree a,seen_agree (fun z hz => (a z hz).symm)⟩

def key (s D L R : Z) := pair (pair s D) (pair L R)

def flipBit : Rule := fun M t i X Y =>
  ∃ a ∈ M, ∃ b ∈ M, ∃ s ∈ M, ∃ D ∈ M, ∃ L ∈ M, ∃ R ∈ M, ∃ r ∈ M,
    t = pair a b ∧ a = pair s D ∧ b = pair L R ∧ i ∉ s ∧ pair i r ∈ D ∧
    ¬ (seen M L r i X ↔ seen M R r i Y)

theorem flip_code : Coded flipBit := by
  intro α t i x y
  unfold flipBit seen Agree
  firstOrder

theorem flip_local : LocalRule flipBit M (key s D L R) K := by
  intro i _ x _ x' _ y _ y' _ u v
  unfold flipBit
  simp only [seen_iff u,seen_iff v]

theorem flip_iff (m : ModelsZF M) (hs : s ∈ M) (hd : D ∈ M)
    (hl : L ∈ M) (hr : R ∈ M) :
    flipBit M (key s D L R) i X Y ↔
      i ∉ s ∧ ∃ r ∈ M, pair i r ∈ D ∧ ¬ (seen M L r i X ↔ seen M R r i Y) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,r,b,k,u,v,n,p,a⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp v
    exact ⟨n,r,b,p,a⟩
  rintro ⟨n,r,b,p,a⟩
  exact ⟨_,m.ordered hs hd,_,m.ordered hl hr,s,hs,D,hd,L,hl,R,hr,r,b,rfl,rfl,rfl,n,p,a⟩

theorem stable (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (gen : TreeGen M K g) (hr : r ∈ K) (l : L ⊆ prod K (nodes M K)) :
    ∃ b ∈ K, ∀ i ∈ K, b ⊆ i → ∀ I X, pair I X ∈ g → i ∈ I →
      (seen M L r i X ↔ r ∈ read K g L) := by
  have e : ∃ b ∈ K, r ∈ read K g L → ∃ y, pair b y ∈ g ∧ pair r (pair b y) ∈ L := by
    by_cases h : r ∈ read K g L
    · obtain ⟨_,p,hp,z⟩ := mem_sep.mp h
      obtain ⟨b,y,rfl⟩ := parts (gen.cond _ hp)
      exact ⟨b,((node o).mp (gen.cond _ hp)).1,fun _ => ⟨y,hp,z⟩⟩
    exact ⟨r,hr,fun u => (h u).elim⟩
  obtain ⟨b,hb,q⟩ := e
  refine ⟨b,hb,?_⟩
  intro i hi t I X p k
  have u := gen.cond _ p
  have a := (o.mem ((node o).mp u).1).isTransitive _ k
  constructor
  · rintro ⟨j,_,y,_,_,_,rfl,z,s,w⟩
    have v := (pair_mem_prod.mp (l z)).2
    have below : j ⊆ I := fun x hx => a (s x hx)
    exact mem_sep.mpr ⟨hr,_,gen.upward _ p _ v ((stepOrder o u v).mpr ⟨below,w⟩),z⟩
  intro h
  obtain ⟨y,hy,z⟩ := q h
  have v := gen.cond _ hy
  refine ⟨b,m.trans _ hk hb,y,((node o).mp v).2.1,_,m.trans _ (nodes_mem m hk) v,rfl,z,
    fun _ h => t h,?_⟩
  intro j hj
  exact (read_word o gen p j (a (t hj))).symm.trans (read_word o gen hy j hj)

theorem combine (o : K.IsOrdinal) {a b : Z} (ha : a ∈ K) (hb : b ∈ K) :
    ∃ c ∈ K, a ⊆ c ∧ b ⊆ c := by
  rcases (o.mem ha).subset_total (o.mem hb) with p|p
  · exact ⟨_,hb,p,fun _ e => e⟩
  exact ⟨_,ha,fun _ e => e,p⟩

theorem synchronize (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (lim : cofinal K) (gen : TreeGen M K g) (hs : s ∈ K) (stem : pair s X ∈ g)
    (hd : D ∈ M) (fd : IsFunc K K D) (hl : L ∈ M) (hr : R ∈ M)
    (l : L ⊆ prod K (nodes M K)) (r' : R ⊆ prod K (nodes M K)) :
    ∃ h, TreeGen M K h ∧ extension M h = extension M g ∧ pair s X ∈ h ∧
      ∀ r ∈ K, ∃ b ∈ K, ∀ i ∈ K, b ⊆ i → pair i r ∈ D →
        (i ∈ word K g ↔ (i ∈ word K h ↔ (r ∈ read K g L ↔ r ∈ read K h R))) := by
  have w := m.trans _ hk hs
  have t : key s D L R ∈ M := m.ordered (m.ordered w hd) (m.ordered hl hr)
  have f : LocalRule flipBit M (key s D L R) K := flip_local
  obtain ⟨h,hg,e,a,_⟩ := move_image m o hk t flip_code f gen
  have z : ∀ i ∈ s, ∀ x ∈ M, ∀ y ∈ M, ¬ flipBit M (key s D L R) i x y := by
    intro i u x _ y _ b
    exact ((flip_iff m w hd hl hr).mp b).1 u
  refine ⟨h,hg,e,through_stem o gen stem z a m hk t flip_code f,?_⟩
  intro r hit
  obtain ⟨b,bk,bv⟩ := stable m o hk gen hit l
  obtain ⟨c,ck,cv⟩ := stable m o hk hg hit r'
  obtain ⟨u,hu,bu,cu⟩ := combine o bk ck
  obtain ⟨v,hv,uv,sv⟩ := combine o hu hs
  refine ⟨_,hv,?_⟩
  intro i hi vi p
  obtain ⟨I,Y,q,ij⟩ := long m o hk lim gen hi
  obtain ⟨y,hy,j⟩ := a _ q
  obtain ⟨J,Z₀,rfl⟩ := parts (hg.cond _ hy)
  obtain ⟨rfl,k⟩ := (stepAction o (gen.cond _ q) (hg.cond _ hy)).mp j
  have x := bv i hi (fun _ z => vi (uv (bu z))) _ _ q ij
  have y := cv i hi (fun _ z => vi (uv (cu z))) _ _ hy ij
  have n : i ∉ s := fun e => mem_irrefl i (vi (sv e))
  have b : flipBit M (key s D L R) i Y Z₀ ↔ ¬ (r ∈ read K g L ↔ r ∈ read K h R) := by
    rw [flip_iff m w hd hl hr,and_iff_right n,← x,← y]
    constructor
    · rintro ⟨r₁,_,h₁,d⟩
      obtain rfl := (fd.2 _ hi).unique h₁ p
      exact d
    exact fun d => ⟨_,m.trans _ hk hit,p,d⟩
  rw [read_word o gen q i ij,read_word o hg hy i ij,k i ij,b,not_not]
  tauto

#print axioms synchronize
end
end UniversalDet.MitchellChoice.Tri
