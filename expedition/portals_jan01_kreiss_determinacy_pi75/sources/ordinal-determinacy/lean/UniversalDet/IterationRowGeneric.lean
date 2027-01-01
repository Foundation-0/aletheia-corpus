import UniversalDet.IterationRowRelation

/-! The image of the full filter on the evaluated row generates
a column generic over the prefix model. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing Search.Code Search.Code.Collapse
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E Y K G W B : Z}
    {C : Coding D T} {b δ : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P} {v : PrefixWorld C b g} {p q : P}

theorem request_row (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (hg : g ∈ T.worlds)
    (h : ColumnAt (worlds.atCut b hb g hg) δ) (hp : p ∈ T.quotient b g)
    (hy : Y ∈ alphabetAt (worlds.atCut b hb g hg) δ)
    (incl : T.entries p b g ⊆ graphOf Y) :
    ∃ t ∈ T.quotient b g, t ≤ p ∧ graphOf Y = T.entries t b g := by
  obtain ⟨z,hz,e⟩ := (w.evaluated _ hb _ hg _).mp (h.ground.mem.mp hy).1
  have valid := h.toRow hy
  have ok := valid.2.1
  rw [← e] at ok
  have askEq := (ask_eval d w tokens hb hg hz ok).trans (congrArg graphOf e)
  let l := (readLabel A d a hb p).join d (askLabel d tokens hb hz)
  have eq : eval (T.read p b ∪ ask tokens b z) g (T.value b g) = graphOf Y := by
    unfold entries at incl
    rw [eval_join,askEq,Set.union_eq_self_of_subset_left incl]
  obtain ⟨t,ht,tp,te,_⟩ := patch_extend A d tokens hb hg
    (show T.proj b p ∈ g from hp) le_rfl l Set.subset_union_left (by rwa [eq])
  exact ⟨t,ht,tp,(te.trans eq).symm⟩

def projectFilter (G B K : Z) :=
  B.sep fun y => ∃ p ∈ G, ∃ r ∈ B, pair p r ∈ K ∧ ∀ x ∈ y, x ∈ r

theorem projectFilter_mem (m : ModelsZF W) (hg : G ∈ W) (hb : B ∈ W)
    (hk : K ∈ W) : projectFilter G B K ∈ W := by
  have h : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ p ∈ v (some 0), ∃ r ∈ v (some 1), pair p r ∈ v (some 2) ∧
        ∀ x ∈ v none, x ∈ r) := by firstOrder
  exact h.sep m hb ![G,B,K] (by intro i; fin_cases i; exact hg; exact hb; exact hk)

theorem residual_member (A : T.Presentation) (hb : b < T.endPt) (hg : g ∈ T.worlds)
    (hp : p ∈ g) : p ∈ T.quotient b g :=
  (A.filter _ hg).up hp (A.proj_le hb.le p)

theorem projectFilter_iff (A : T.Presentation) (hb : b < T.endPt)
    (gen : GenericOver a D G) (hg : g ∈ T.worlds) (link : g = Alphabet.fromWorld (C := C) G)
    (h : ColumnAt v δ) (k : RepresentsRow a v δ K) :
    Y ∈ projectFilter G (alphabetAt v δ) K ↔
      Y ∈ alphabetAt v δ ∧ ∃ p ∈ g, graphOf Y ⊆ T.entries p b g := by
  subst g
  constructor
  · intro hy
    obtain ⟨y,r,hr,x,hx,e,sub⟩ := mem_sep.mp hy
    obtain ⟨p,rfl⟩ := C.range _ (gen.cond _ hr)
    have hp : p ∈ Alphabet.fromWorld (C := C) G := hr
    refine ⟨y,p,hp,?_⟩
    rw [← (k.read p (residual_member A hb hg hp) x hx).mp e]
    exact fun _ z => sub _ z
  · rintro ⟨hy,p,hp,sub⟩
    have pq := residual_member A hb hg hp
    obtain ⟨r,hr,e⟩ := k.total _ pq
    rw [← e] at sub
    exact mem_sep.mpr ⟨hy,_,hp,r,hr,(k.read _ pq r hr).mpr e,fun _ z => h.subset hy sub z⟩

theorem row_meet (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (h : ColumnAt (worlds.atCut b hb _ hg) δ)
    (k : RepresentsRow a (worlds.atCut b hb _ hg) δ K) :
    let v := worlds.atCut b hb _ hg
    let B := alphabetAt v δ
    ∀ F ∈ v.row.W, Dense (fun y => y ∈ B) (relates (reverse B)) F →
      ∃ y ∈ projectFilter G B K, y ∈ F := by
  intro v B F hf dense
  have e : Expressible (fun _ (u : Option (Fin 2) → Z) =>
      ∃ y ∈ u (some 0), pair (u none) y ∈ u (some 1)) := by firstOrder
  have hm := e.sep v.row.model (residual_mem d a hb v) ![F,K]
    (by intro i; fin_cases i; exact hf; exact k.internal)
  have r := residual_base d a hb v
  have g := factor A d w hb gen hg
  have mem := residual_iff A a hb hg v
  obtain ⟨p,hp,hit⟩ := r.meet g hm (by
    intro x hx
    obtain ⟨p,rfl⟩ := C.range _ (gen.cond _ hx)
    have pq := (mem p).mp (g.cond _ hx)
    obtain ⟨y,hy,eq⟩ := k.total _ pq
    obtain ⟨z,hz,l⟩ := dense.2.1 _ hy
    have sub : y ⊆ z := (reverse_mem.mp l).2.2
    have inc : T.entries p b (Alphabet.fromWorld (C := C) G) ⊆ graphOf z := by
      rw [← eq]
      exact fun _ r => sub r
    obtain ⟨t,tq,tp,e⟩ := request_row A d w tokens hb hg h pq (dense.1 _ hz) inc
    exact ⟨_,mem_sep.mpr ⟨(mem _).mpr tq,z,hz,(k.read _ tq _ (dense.1 _ hz)).mpr e⟩,
      (restrictedOrder_iff a).mpr ⟨(a.relates_code _ _).mpr tp,(mem _).mpr tq,(mem _).mpr pq⟩⟩)
  obtain ⟨y,hy,k⟩ := (mem_sep.mp hit).2
  exact ⟨y,mem_sep.mpr ⟨dense.1 _ hy,p,hp,y,dense.1 _ hy,k,fun _ z => z⟩,hy⟩

theorem column_generic (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (h : ColumnAt (worlds.atCut b hb _ hg) δ)
    (k : RepresentsRow a (worlds.atCut b hb _ hg) δ K) :
    let v := worlds.atCut b hb _ hg
    let B := alphabetAt v δ
    Generic v.row.W B (reverse B) (projectFilter G B K) := by
  intro v B
  have mem := fun Y => projectFilter_iff (Y := Y) A hb gen hg rfl h k
  constructor
  · obtain ⟨z,hz⟩ := gen.nonempty
    obtain ⟨p,rfl⟩ := C.range _ (gen.cond _ hz)
    have hp : p ∈ Alphabet.fromWorld (C := C) G := hz
    obtain ⟨y,hy,e⟩ := k.total p (residual_member A hb hg hp)
    exact ⟨y,(mem y).mpr ⟨hy,p,hp,e.subset⟩⟩
  · exact fun _ u => (mem_sep.mp u).1
  · intro x hx y hy l
    obtain ⟨_,p,hp,sub⟩ := (mem x).mp hx
    exact (mem y).mpr ⟨hy,p,hp,fun _ r => sub ((reverse_mem.mp l).2.2 r)⟩
  · intro x hx y hy
    obtain ⟨hx',p,hp,px⟩ := (mem x).mp hx
    obtain ⟨hy',q,hq,qy⟩ := (mem y).mp hy
    obtain ⟨t,ht,tp,tq⟩ := (A.filter _ hg).meet hp hq
    obtain ⟨r,hr,e⟩ := k.total t (residual_member A hb hg ht)
    have subx := (px.trans (entries_mono A hb hg ht tp)).trans e.symm.subset
    have suby := (qy.trans (entries_mono A hb hg ht tq)).trans e.symm.subset
    exact ⟨r,(mem r).mpr ⟨hr,t,ht,e.subset⟩,reverse_mem.mpr ⟨hr,hx',h.subset hx' subx⟩,
      reverse_mem.mpr ⟨hr,hy',h.subset hy' suby⟩⟩
  · exact row_meet A d w tokens hb gen hg h k

end
end UniversalDet.Iteration.Frame
