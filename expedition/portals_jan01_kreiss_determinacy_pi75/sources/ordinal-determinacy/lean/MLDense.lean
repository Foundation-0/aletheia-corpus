import MLEnter

/-! Density, genericity, and involutivity at an arbitrary stage under
    the induction hypotheses strictly before the stage. -/
namespace UniversalDet.MitchellChoice.Relabel.Link
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Stages
variable {D A p q r s t g E : Z} {a k : Ord} {L : Z → Z}
variable (c : Link D A a k L)
include c

theorem find (hs : s ∈ P D k) :
    ∃ t ∈ P D k, Matches D a k L s t ∧ pair (part a s) (part a t) ∈ A := by
  obtain ⟨g,h,m⟩ := c.pre.through c.run.count (c.toPre hs)
  have e := c.orig.twice _ h
  rw [← e] at m
  obtain ⟨_,r,hr,f⟩ := mem_sep.mp m
  obtain ⟨t,ht,n,v⟩ := c.has _ hs _ ((c.orig.generic _ h).cond _ hr)
  exact ⟨t,ht,n,v.symm ▸ f⟩

theorem refine_match (hs : s ∈ P D k) (m : Matches D a k L s t)
    (e : pair (part a s) (part a t) ∈ A) (pt : relates (R D k) p t) :
    ∃ q ∈ P D k, pair p q ∈ L k.toZFSet ∧ relates (R D k) q s := by
  have hp := c.base.left pt
  obtain ⟨g,h,b⟩ := c.pre.through c.run.count (c.toPre hp)
  have u := c.orig.generic _ h
  have z : part a s ∈ Iteration.pull (P D a) A g :=
    mem_sep.mpr ⟨c.toPre hs,_,h.upward _ b _ (c.toPre (c.base.right pt)) (c.restrict_le pt),e⟩
  have w := c.orig.twice _ h
  rw [← w] at b
  obtain ⟨_,r,hr,d⟩ := mem_sep.mp b
  obtain ⟨v,hv,vr,vs⟩ := u.directed _ hr _ z
  obtain ⟨q,hq,n,l⟩ := c.has _ hp _ (u.cond _ hv)
  have f : pair (part a p) (part a q) ∈ A := by
    rw [l]
    exact c.down _ _ _ d vr
  refine ⟨q,hq,(c.top_table _ _).mpr ⟨hp,hq,f,n⟩,?_⟩
  exact c.compare hq hs n (c.reverse m) f pt (by rwa [l])

theorem dense (h : Here D k g) (he : E ∈ D)
    (e : Dense (fun x => x ∈ P D k) (relates (R D k)) E) :
    ∃ p ∈ moveAt D k L g, p ∈ E := by
  let B := (P D k).sep fun q => ∃ p ∈ E, pair p q ∈ L k.toZFSet
  have z : B ∈ D := by
    have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ p ∈ v (some 0), pair p (v none) ∈ v (some 1)) := by firstOrder
    exact code.sep c.base.model c.base.order.conditions ![E,L k.toZFSet] (by
      intro i; fin_cases i; exact he; exact c.known)
  have d : ∀ s ∈ g, ∃ q ∈ B, relates (R D k) q s := by
    intro s hs
    obtain ⟨t,ht,m,f⟩ := c.find (h.cond _ hs)
    obtain ⟨p,hp,v⟩ := e.2.1 _ ht
    obtain ⟨q,hq,l,r⟩ := c.refine_match (h.cond _ hs) m f v
    exact ⟨q,mem_sep.mpr ⟨hq,p,hp,l⟩,r⟩
  obtain ⟨q,hq,x⟩ := c.base.meet h z d
  obtain ⟨_,p,hp,l⟩ := mem_sep.mp x
  exact ⟨p,mem_sep.mpr ⟨e.1 _ hp,q,hq,l⟩,hp⟩

theorem generic (h : Here D k g) : Here D k (moveAt D k L g) := by
  obtain ⟨p,hp⟩ := (c.begin_gen h).nonempty
  rw [← c.exact_start h] at hp
  exact ⟨⟨p,(mem_inter.mp hp).1⟩,fun _ y => (mem_sep.mp y).1,fun _ v _ u => c.up h v u,
    fun _ v _ w => c.directed h v w,fun _ y => c.dense h y⟩

theorem involutive (h : Here D k g) : moveAt D k L (moveAt D k L g) = g := by
  have e := c.generic h
  refine (maximal c.base h (c.generic e) ?_).symm
  intro q hq
  obtain ⟨r,hr,_⟩ := c.back h hq
  obtain ⟨p,hp,m,l⟩ := c.has _ (h.cond _ hq) _ ((c.begin_gen h).cond _ hr)
  have v := c.enter h hp hq (c.reverse m) (l.symm ▸ hr)
  refine c.enter e (h.cond _ hq) v m ?_
  unfold start
  rw [c.exact_start h,start,c.orig.twice _ (c.restricted h)]
  exact c.pr h hq

theorem flip (bound : L k.toZFSet ⊆ prod (P D k) (P D k)) :
    Flip D (P D k) (R D k) (L k.toZFSet) :=
  ⟨c.known,bound,fun _ h => c.generic h,fun _ h => c.involutive h⟩

#print axioms flip
end
end UniversalDet.MitchellChoice.Relabel.Link
