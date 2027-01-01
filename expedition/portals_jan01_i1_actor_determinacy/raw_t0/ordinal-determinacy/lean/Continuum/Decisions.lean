import Continuum.Names

namespace CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M P R Q S K G T U p q r s x t τ : Z} {π : Z → Z}

/-- Positive at p, or negative at p when no stronger condition is positive. -/
def NoBit (P R T x p : Z) := ¬ ∃ q ∈ P, relates R q p ∧ pair x q ∈ T

def Covers (P R K T U p : Z) :=
  ∀ x ∈ K, ∀ q, relates R q p → pair x q ∈ T → ∃ r ∈ P, relates R r q ∧ pair x r ∈ U

def Same (P R K T U p : Z) := Covers P R K T U p ∧ Covers P R K U T p

theorem dense_bit (b : Base M P R) (hp : p ∈ P) (x T : Z) :
    ∃ q, relates R q p ∧ (pair x q ∈ T ∨ NoBit P R T x q) := by
  by_cases h : ∃ q ∈ P, relates R q p ∧ pair x q ∈ T
  · obtain ⟨q,_,k,i⟩ := h
    exact ⟨q,k,.inl i⟩
  exact ⟨_,b.reflexive hp,.inr h⟩

theorem NoBit.mono (b : Base M P R) (h : NoBit P R T x p) (l : relates R q p) :
    NoBit P R T x q :=
  fun ⟨r,i,j,a⟩ => h ⟨r,i,b.chain j l,a⟩

theorem NoBit.absent (h : NoBit P R T x p) (d : Down K R T) (g : Generic M P R G)
    (hp : p ∈ G) : x ∉ readBits K G T := by
  intro v
  obtain ⟨hx,q,hq,l⟩ := mem_sep.mp v
  obtain ⟨r,hr,i,j⟩ := g.directed _ hp _ hq
  exact h ⟨r,g.cond _ hr,i,d hx j l⟩

theorem refine_of_subset (b : Base M P R) (g : Generic M P R G)
    (k : K ∈ M) (h : T ∈ M) (u : U ∈ M) (d : Down K R U)
    (sub : readBits K G T ⊆ readBits K G U) : ∃ p ∈ G, Covers P R K T U p := by
  let D := P.sep fun p => ∃ x ∈ K, pair x p ∈ T ∧ NoBit P R U x p
  have c : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ x ∈ v (some 0), pair x (v none) ∈ v (some 1) ∧
        NoBit (v (some 2)) (v (some 3)) (v (some 4)) x (v none)) := by
    unfold NoBit relates
    firstOrder
  have hd : D ∈ M := c.sep b.model b.order.conditions ![K,T,P,R,U]
    (by intro i; fin_cases i; exact k; exact h; exact b.order.conditions; exact b.order.order; exact u)
  rcases b.decide g hd with ⟨p,hp,a⟩|⟨p,hp,a⟩
  · obtain ⟨_,x,hx,v,w⟩ := mem_sep.mp a
    exact (w.absent d g hp (sub (mem_sep.mpr ⟨hx,p,hp,v⟩))).elim
  refine ⟨p,hp,?_⟩
  intro x hx q l v
  by_contra no
  exact a ⟨q,mem_sep.mpr ⟨b.left l,x,hx,v,no⟩,l⟩

theorem Covers.mono (b : Base M P R) (h : Covers P R K T U p) (l : relates R q p) :
    Covers P R K T U q := fun x i r j => h x i r (b.chain j l)

theorem Covers.subset (b : Base M P R) (g : Generic M P R G) (hp : p ∈ G)
    (k : K ∈ M) (u : U ∈ M) (d : Down K R T) (h : Covers P R K T U p) :
    readBits K G T ⊆ readBits K G U := by
  intro x a
  obtain ⟨hx,q,hq,v⟩ := mem_sep.mp a
  obtain ⟨r,hr,i,j⟩ := g.directed _ hp _ hq
  let D := P.sep fun s => pair x s ∈ U
  have c : Expressible (fun _ (w : Option (Fin 2) → Z) =>
      pair (w (some 0)) (w none) ∈ w (some 1)) := by firstOrder
  have hd : D ∈ M := c.sep b.model b.order.conditions ![x,U]
    (by intro l; fin_cases l; exact b.model.trans _ k hx; exact u)
  have dense (s) (_ : s ∈ P) (l : relates R s r) : ∃ t ∈ D, relates R t s := by
    obtain ⟨t,ht,y,z⟩ := h x hx s (b.chain l i) (d hx (b.chain l j) v)
    exact ⟨t,mem_sep.mpr ⟨ht,z⟩,y⟩
  obtain ⟨t,ht,a⟩ := b.below g hd hr dense
  exact mem_sep.mpr ⟨hx,t,ht,(mem_sep.mp a).2⟩

theorem equality_iff (b : Base M P R) (g : Generic M P R G) (k : K ∈ M)
    (h : T ∈ M) (u : U ∈ M) (d : Down K R T) (f : Down K R U) :
    readBits K G T = readBits K G U ↔ ∃ p ∈ G, Same P R K T U p := by
  constructor
  · intro a
    obtain ⟨p,hp,i⟩ := refine_of_subset b g k h u f (fun _ v => a ▸ v)
    obtain ⟨q,hq,j⟩ := refine_of_subset b g k u h d (fun _ v => a.symm ▸ v)
    obtain ⟨r,hr,l,m⟩ := g.directed _ hp _ hq
    exact ⟨r,hr,i.mono b l,j.mono b m⟩
  rintro ⟨p,hp,i,j⟩
  exact ZFSet.ext fun _ => ⟨fun v => i.subset b g hp k u d v,fun v => j.subset b g hp k h f v⟩

/-- Equal projections of deciders must have compatible answers. -/
def ConsistentAt (P R K T p : Z) (π : Z → Z) :=
  ∀ x ∈ K, ∀ r s, relates R r p → relates R s p → π r = π s →
    pair x r ∈ T → NoBit P R T x s → False

theorem ConsistentAt.mono (b : Base M P R) (h : ConsistentAt P R K T p π)
    (l : relates R q p) : ConsistentAt P R K T q π :=
  fun x i r s j k => h x i r s (b.chain j l) (b.chain k l)

namespace Exact
variable (e : Exact M P R Q S π)
include e

theorem consistency (h : Same P R K T (pullBits P K U π) p) :
    ConsistentAt P R K T p π := by
  intro x hx r s i j eq v w
  obtain ⟨a,_,l,k⟩ := h.1 x hx r i v
  have le := e.mono l
  rw [eq] at le
  obtain ⟨c,z,eq'⟩ := e.lift (e.source.left j) le
  have u := (pull_iff.mp k).2.2
  rw [← eq'] at u
  obtain ⟨d,hd,y,t⟩ := h.2 x hx c (e.source.chain z j)
    (pull_iff.mpr ⟨hx,e.source.left z,u⟩)
  exact w ⟨d,hd,e.source.chain y z,t⟩

end Exact

end
end CanonicalContinuum
