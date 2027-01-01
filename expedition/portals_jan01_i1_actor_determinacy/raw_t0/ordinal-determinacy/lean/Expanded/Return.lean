import MLMain

/-! Reconstruction at a successor stage, keeping the original prefix. -/
namespace UniversalDet.Expanded.Return
noncomputable section
open ZFSet Forcing Search.Code Search.Code.Collapse Iteration Iteration.Frame Order
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G K Y L U : Z}
    {C : Coding D T} {b δ : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P} {v : PrefixWorld C b g} {p q : P}

theorem meet_residual (A : T.Presentation) (d : ModelsZF D)
    (hb : b < T.endPt) (hg : g ∈ T.worlds)
    (pre : Generic D (a.earlier b) (prefixOrd a b) v.generic.G)
    (hu : U ∈ D) (dense : Dense (fun p => p ∈ C.poset) (relates a.relation) U)
    (hp : p ∈ T.quotient b g) :
    ∃ q ∈ T.quotient b g, q ≤ p ∧ C.code q ∈ U := by
  let F := (a.earlier b).sep fun s => ∃ y ∈ U, relates a.relation y (C.code p) ∧
    pair s y ∈ cone a b
  have f : F ∈ D := by
    have e : Expressible (fun _ (u : Option (Fin 4) → Z) =>
      ∃ y ∈ u (some 0), pair y (u (some 1)) ∈ u (some 2) ∧
        pair (u none) y ∈ u (some 3)) := by firstOrder
    exact e.sep d (a.earlier_mem d hb) ![U,C.code p,a.relation,cone a b] (by
      intro j; fin_cases j
      · exact hu
      · exact d.trans _ C.known (a.contains _)
      · exact (a.groundOrder d).order
      · exact cone_mem d a hb)
  obtain ⟨s,hs,ds⟩ := (prefixBase d a hb).meet pre f (by
    intro x hx
    obtain ⟨s,rfl⟩ := C.range _ (v.generic.sub hx)
    obtain ⟨fix,sg⟩ := (v.generic.gate s).mp hx
    obtain ⟨r,rp,rs⟩ := residual_merge A d a hb hg hp sg fix
    obtain ⟨y,hy,yr⟩ := dense.2.1 _ (a.contains r)
    obtain ⟨q,rfl⟩ := C.range _ (dense.1 _ hy)
    have qr := (a.relates_code _ _).mp yr
    have i := (a.earlier_iff hb _).mpr (proj_proj A le_rfl hb.le q)
    refine ⟨_,mem_sep.mpr ⟨i,_,hy,(a.relates_code _ _).mpr (qr.trans rp),
      (cone_iff A a hb i).mpr le_rfl⟩,?_⟩
    apply (prefixOrd_iff i (pre.cond _ hx)).mpr
    have k := proj_monotone A hb.le (qr.trans rs)
    rw [fix] at k
    exact (a.relates_code _ _).mpr k)
  obtain ⟨_,y,hy,yp,z⟩ := mem_sep.mp ds
  obtain ⟨q,rfl⟩ := C.range _ (dense.1 _ hy)
  exact ⟨q,(residual_iff A a hb hg v _).mp (mem_sep.mpr ⟨a.contains _,s,hs,z⟩),
    (a.relates_code _ _).mp yp,hy⟩

theorem join_row (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (endPt : b + 1 = T.endPt) (hg : g ∈ T.worlds)
    (hp : p ∈ T.quotient b g) (hq : q ∈ T.quotient b g)
    (incl : T.entries q b g ⊆ T.entries p b g) :
    ∃ t ∈ T.quotient b g, t ≤ p ∧ t ≤ q ∧ T.entries t b g = T.entries p b g := by
  have l := (readLabel A d a hb p).join d (readLabel A d a hb q)
  have e : eval (T.read p b ∪ T.read q b) g (T.value b g) = T.entries p b g := by
    unfold entries at *
    rw [eval_join,Set.union_eq_self_of_subset_right incl]
  obtain ⟨s,hs,sp,sq⟩ := (A.filter _ hg).meet (show T.proj b p ∈ g from hp)
    (show T.proj b q ∈ g from hq)
  obtain ⟨t,ht,tp,k,u⟩ := patch_extend A d tokens hb hg hs sp l Set.subset_union_left
    (e.symm ▸ (show T.ok b g (T.entries p b g) from A.readLegal p _ hb g hg hp))
  have tq := u q sq Set.subset_union_right
  rw [endPt,A.last] at tq
  exact ⟨t,ht,tp,tq,k.trans e⟩

def back (a : Alphabet C) (v : PrefixWorld C b g) (K L : Z) :=
  readBack C.poset (residual a b v.generic.G) L K

theorem read_iff (A : T.Presentation) (hb : b < T.endPt) (hg : g ∈ T.worlds)
    (k : RepresentsRow a v δ K) (l : Generic v.row.W (alphabetAt v δ) (reverse (alphabetAt v δ)) L) :
    C.code p ∈ back a v K L ↔
      p ∈ T.quotient b g ∧ ∃ Y ∈ L, graphOf Y = T.entries p b g := by
  rw [back,readBack,mem_sep,mem_inter,and_iff_right (a.contains _),residual_iff A a hb hg v]
  exact and_congr_right fun t => exists_congr fun y =>
    and_congr_right fun hy => k.read _ t y (l.cond _ hy)

theorem mono_row (A : T.Presentation) (hb : b < T.endPt) (hg : g ∈ T.worlds)
    (hp : p ∈ T.quotient b g) (pq : p ≤ q) :
    q ∈ T.quotient b g ∧ T.entries q b g ⊆ T.entries p b g :=
  ⟨(A.filter _ hg).up (show T.proj b p ∈ g from hp) (proj_monotone A hb.le pq),
   (concrete_order A le_rfl p q).mp (by rwa [A.last]) b hb g hg hp⟩

theorem back_laws (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (endPt : b + 1 = T.endPt)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (hg : g ∈ T.worlds)
    (h : ColumnAt (worlds.atCut b hb g hg) δ)
    (k : RepresentsRow a (worlds.atCut b hb g hg) δ K)
    (l : Generic (worlds.atCut b hb g hg).row.W (alphabetAt (worlds.atCut b hb g hg) δ)
      (reverse (alphabetAt (worlds.atCut b hb g hg) δ)) L) :
    let v := worlds.atCut b hb g hg
    let H := back a v K L
    GenericOver a D H ∧ H ∩ a.earlier b = v.generic.G ∧
      projectFilter H (alphabetAt v δ) K = L := by
  intro v H
  have pre := prefixGeneric w hb hg
  have mem := residual_iff A a hb hg v
  have read := fun p => read_iff (p := p) A hb hg k l
  have cond : H ⊆ C.poset := by
    unfold H back readBack
    intro x z
    exact (mem_inter.mp (mem_sep.mp z).1).1
  have empty (p) (fix : T.proj b p = p) (Y : Z) : T.entries p b g ⊆ graphOf Y := by
    rintro _ ⟨t,_,_,b',_⟩
    have f := tail p b b le_rfl hb
    rw [fix] at f
    rw [f] at b'
    exact False.elim b'
  have low : v.generic.G ⊆ H := by
    intro x j
    obtain ⟨p,rfl⟩ := C.range _ (v.generic.sub j)
    obtain ⟨fix,z⟩ := (v.generic.gate p).mp j
    have hp : p ∈ T.quotient b g := by change T.proj b p ∈ g; rwa [fix]
    obtain ⟨Y,u,e⟩ := k.total p hp
    obtain ⟨Z₀,z₀⟩ := l.nonempty
    exact (read p).mpr ⟨hp,Y,l.upward _ z₀ _ u
      (reverse_mem.mpr ⟨l.cond _ z₀,u,h.subset u (e ▸ empty p fix Z₀)⟩),e⟩
  obtain ⟨x,xh⟩ := pre.nonempty
  obtain ⟨q₀,rfl⟩ := C.range _ (v.generic.sub xh)
  have anyRow (Y) (hy : Y ∈ alphabetAt v δ) :
      ∃ p ∈ T.quotient b g, graphOf Y = T.entries p b g := by
    obtain ⟨fix,z⟩ := (v.generic.gate q₀).mp xh
    have hp : q₀ ∈ T.quotient b g := by change T.proj b q₀ ∈ g; rwa [fix]
    obtain ⟨p,u,_,e⟩ := request_row A d w tokens hb hg h hp hy (empty q₀ fix Y)
    exact ⟨p,u,e⟩
  refine ⟨⟨⟨_,low xh⟩,fun _ t => cond t,?_,?_,?_⟩,?_,?_⟩
  · intro x hx y hy xy
    obtain ⟨p,rfl⟩ := C.range _ (cond hx)
    obtain ⟨q,rfl⟩ := C.range _ hy
    obtain ⟨hp,Y,t,e⟩ := (read p).mp hx
    obtain ⟨hq,s⟩ := mono_row A hb hg hp ((a.relates_code _ _).mp xy)
    obtain ⟨B,b',f⟩ := k.total _ hq
    have inc : B ⊆ Y := h.subset b' (by rwa [e,f])
    exact (read q).mpr ⟨hq,B,l.upward _ t _ b'
      (reverse_mem.mpr ⟨l.cond _ t,b',inc⟩),f⟩
  · intro x hx y hy
    obtain ⟨p,rfl⟩ := C.range _ (cond hx)
    obtain ⟨q,rfl⟩ := C.range _ (cond hy)
    obtain ⟨hp,X,t,e⟩ := (read p).mp hx
    obtain ⟨hq,Y,u,f⟩ := (read q).mp hy
    obtain ⟨Z₀,z,zx,zy⟩ := l.directed _ t _ u
    obtain ⟨r,hr,rp,g'⟩ := request_row A d w tokens hb hg h hp (l.cond _ z)
      (by rw [← e]; exact fun _ j => (reverse_mem.mp zx).2.2 j)
    have i : T.entries q b g ⊆ T.entries r b g := by
      rw [← f,← g']
      exact fun _ j => (reverse_mem.mp zy).2.2 j
    obtain ⟨s,hs,sr,sq,k'⟩ := join_row A d tokens hb endPt hg hr hq i
    exact ⟨_,(read s).mpr ⟨hs,_,z,g'.trans k'.symm⟩,
      (a.relates_code _ _).mpr (sr.trans rp),(a.relates_code _ _).mpr sq⟩
  · intro U hu dense
    let F := (alphabetAt v δ).sep fun y => ∃ x ∈ U, x ∈ residual a b v.generic.G ∧
      pair x y ∈ K
    have f : F ∈ v.row.W := by
      have e : Expressible (fun _ (u : Option (Fin 3) → Z) =>
        ∃ x ∈ u (some 0), x ∈ u (some 1) ∧ pair x (u none) ∈ u (some 2)) := by firstOrder
      exact e.sep v.row.model h.ground.internal ![U,residual a b v.generic.G,K] (by
        intro j; fin_cases j
        · exact v.extendsGround hu
        · exact residual_mem d a hb v
        · exact k.internal)
    obtain ⟨Y,y,dy⟩ := h.ground.base.meet l f (by
      intro X t
      obtain ⟨p,hp,e⟩ := anyRow X (l.cond _ t)
      obtain ⟨q,hq,u,z⟩ := meet_residual A d hb hg pre hu dense hp
      obtain ⟨Y,b',f⟩ := k.total _ hq
      have inc : X ⊆ Y := h.subset (l.cond _ t) (by
        rw [e,f]
        exact (mono_row A hb hg hq u).2)
      exact ⟨Y,mem_sep.mpr ⟨b',_,z,(mem _).mpr hq,(k.read _ hq _ b').mpr f⟩,
        reverse_mem.mpr ⟨b',l.cond _ t,inc⟩⟩)
    obtain ⟨x,hx,q,z⟩ := (mem_sep.mp dy).2
    refine ⟨x,?_,hx⟩
    unfold H back readBack
    exact mem_sep.mpr ⟨mem_inter.mpr ⟨dense.1 _ hx,q⟩,_,y,z⟩
  · ext x
    rw [mem_inter]
    constructor
    · rintro ⟨u,r⟩
      obtain ⟨p,rfl⟩ := C.range _ (cond u)
      have e := (a.earlier_iff hb _).mp r
      have f : T.proj b p ∈ g := ((read p).mp u).1
      exact (v.generic.gate _).mpr ⟨e,e ▸ f⟩
    exact fun z => ⟨low z,pre.cond _ z⟩
  ext X
  constructor
  · intro j
    obtain ⟨u,x,hx,Y,f,t,i⟩ := mem_sep.mp j
    obtain ⟨p,rfl⟩ := C.range _ (cond hx)
    obtain ⟨hp,Z₀,z,e⟩ := (read p).mp hx
    have eq := (k.read _ hp _ f).mp t
    exact l.upward _ z _ u (reverse_mem.mpr ⟨l.cond _ z,u,fun _ x =>
      h.subset f (by rw [eq,e]) (i _ x)⟩)
  intro j
  obtain ⟨p,hp,e⟩ := anyRow X (l.cond _ j)
  exact mem_sep.mpr ⟨l.cond _ j,_,(read p).mpr ⟨hp,_,j,e⟩,_,l.cond _ j,
    (k.read _ hp _ (l.cond _ j)).mpr e,fun _ x => x⟩

end
end UniversalDet.Expanded.Return
