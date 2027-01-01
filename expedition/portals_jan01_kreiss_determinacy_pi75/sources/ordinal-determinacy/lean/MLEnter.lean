import MLLink

/-! A matched tail with the right prefix suffices for generic membership.
    This also proves exact agreement on the original prefix. -/
namespace UniversalDet.MitchellChoice.Relabel
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Stages
variable {D A p q r s t g : Z} {a k : Ord} {L : Z → Z}

abbrev start (D : Z) (a : Ord) (A g : Z) := Iteration.pull (P D a) A (g ∩ P D a)

namespace Link
variable (c : Link D A a k L)
include c

theorem begin_gen (h : Here D k g) : Here D a (start D a A g) :=
  c.orig.generic _ (c.restricted h)

theorem top_table : AtLevel D A a L k := c.tables k c.lt.le le_rfl

theorem splice (h : Here D k g) (hp : p ∈ g) (hr : r ∈ g ∩ P D a) :
    joinAt a r p ∈ g := by
  obtain ⟨x,y⟩ := mem_inter.mp hr
  obtain ⟨s,hs,sp,sr⟩ := h.directed _ hp _ x
  have b := (c.low.carrier _).mp y
  have d := (c.law.carrier _).mp (h.cond _ hp)
  have w := (c.law.carrier _).mpr (d.join (c.run.prior c.high).toBackground c.lt.le b)
  refine h.upward _ hs _ w ((c.law.rel _ _).mpr ⟨h.cond _ hs,w,?_⟩)
  intro i hi
  rcases lt_or_ge i a with ia|ai
  · rw [join_low ia]
    exact ((c.law.rel _ _).mp sr).2.2 i hi
  rw [join_high b.tidy ai]
  exact ((c.law.rel _ _).mp sp).2.2 i hi

theorem witness (h : Here D k g) (hp : p ∈ moveAt D k L g) :
    p ∈ P D k ∧ part a p ∈ start D a A g ∧
      ∃ q ∈ g, Matches D a k L p q ∧ pair (part a p) (part a q) ∈ A := by
  obtain ⟨k,q,v,w⟩ := mem_sep.mp hp
  obtain ⟨_,_,r,m⟩ := (c.top_table _ _).mp w
  exact ⟨k,mem_sep.mpr ⟨c.toPre k,_,c.pr h v,r⟩,q,v,m,r⟩

theorem enter (h : Here D k g) (hp : p ∈ P D k) (hq : q ∈ g) (m : Matches D a k L p q)
    (b : part a p ∈ start D a A g) : p ∈ moveAt D k L g := by
  obtain ⟨_,r,hr,pr⟩ := mem_sep.mp b
  have z := c.splice h hq hr
  have d := ((c.low.carrier _).mp (mem_inter.mp hr).2).tidy
  refine mem_sep.mpr ⟨hp,_,z,(c.top_table _ _).mpr ⟨hp,h.cond _ z,?_,?_⟩⟩
  · unfold part
    rwa [join_take d]
  intro i ai ik u f
  rw [rowAt,join_high d ai]
  exact m _ ai ik u f

theorem exact_start (h : Here D k g) : moveAt D k L g ∩ P D a = start D a A g := by
  ext p
  rw [mem_inter]
  constructor
  · rintro ⟨x,y⟩
    have z := (c.witness h x).2.1
    unfold part at z
    rwa [((c.low.carrier _).mp y).tidy.fixed] at z
  intro x
  obtain ⟨y,q,hq,_⟩ := mem_sep.mp x
  obtain ⟨b,w⟩ := mem_inter.mp hq
  refine ⟨c.enter h (c.proj.sub y) b (c.first y w) ?_,y⟩
  unfold part
  rwa [((c.low.carrier _).mp y).tidy.fixed]

theorem up (h : Here D k g) (hp : p ∈ moveAt D k L g) (hs : s ∈ P D k)
    (ps : relates (R D k) p s) : s ∈ moveAt D k L g := by
  obtain ⟨_,z,q,v,m,d⟩ := c.witness h hp
  have w := c.small.success.top
  obtain ⟨t,ht,n,e⟩ := c.has _ hs _ w.1
  have qt := c.compare (h.cond _ v) ht m n d ps (by rw [e]; exact w.2 _ (c.toPre (h.cond _ v)))
  exact c.enter h hs (h.upward _ v _ ht qt) n
    ((c.begin_gen h).upward _ z _ (c.toPre hs) (c.restrict_le ps))

theorem back (h : Here D k g) (hq : q ∈ g) :
    ∃ r ∈ start D a A g, pair (part a q) r ∈ A := by
  have w := c.pr h hq
  have z := c.orig.twice _ (c.restricted h)
  rw [← z] at w
  exact (mem_sep.mp w).2

theorem directed (h : Here D k g) (hp : p ∈ moveAt D k L g) (hs : s ∈ moveAt D k L g) :
    ∃ x ∈ moveAt D k L g, relates (R D k) x p ∧ relates (R D k) x s := by
  obtain ⟨u,b,q,hq,m,_⟩ := c.witness h hp
  obtain ⟨v,w,t,ht,n,_⟩ := c.witness h hs
  obtain ⟨y,hy,yq,yt⟩ := h.directed _ hq _ ht
  obtain ⟨r,hr,d⟩ := c.back h hy
  have z := c.begin_gen h
  obtain ⟨l,hl,lp,ls⟩ := z.directed _ b _ w
  obtain ⟨a',ha,ar,al⟩ := z.directed _ hr _ hl
  obtain ⟨x,hx,i,e⟩ := c.has _ (h.cond _ hy) _ (z.cond _ ha)
  have f : pair (part a y) (part a x) ∈ A := by
    rw [e]
    exact c.down _ _ _ d ar
  exact ⟨x,c.enter h hx hy (c.reverse i) (e.symm ▸ ha),
    c.compare hx u i (c.reverse m) f yq (by rw [e]; exact c.pre.chain al lp),
    c.compare hx v i (c.reverse n) f yt (by rw [e]; exact c.pre.chain al ls)⟩

#print axioms exact_start
#print axioms directed
end Link
end
end UniversalDet.MitchellChoice.Relabel
