import Continuum.Decisions

namespace CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M P R Q S K G T U p q r s x t τ : Z} {π : Z → Z}

namespace Exact
variable (e : Exact M P R Q S π)
include e

/-- The table of projections of positive deciders below p. -/
def shadow (P R Q K T p : Z) (π : Z → Z) :=
  (prod K Q).sep fun z => ∃ x ∈ K, ∃ r ∈ P,
    z = pair x (π r) ∧ relates R r p ∧ pair x r ∈ T

omit e in
theorem shadow_iff : pair x q ∈ shadow P R Q K T p π ↔
    x ∈ K ∧ q ∈ Q ∧ ∃ r ∈ P, q = π r ∧ relates R r p ∧ pair x r ∈ T := by
  rw [shadow,mem_sep,pair_mem_prod]
  constructor
  · rintro ⟨⟨i,j⟩,y,_,r,hr,a,k,v⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    exact ⟨i,j,r,hr,rfl,k,v⟩
  · rintro ⟨i,j,r,hr,rfl,l,v⟩
    exact ⟨⟨i,j⟩,_,i,_,hr,rfl,l,v⟩

theorem shadow_mem (hp : p ∈ P) (k : K ∈ M) (h : T ∈ M) : shadow P R Q K T p π ∈ M := by
  have b := e.source
  have a := e.target.order.conditions
  have c : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      ∃ x ∈ v (some 0), ∃ r ∈ v (some 1), ∃ q ∈ v (some 2),
        pair r q ∈ v (some 3) ∧ v none = pair x q ∧
          pair r (v (some 4)) ∈ v (some 5) ∧ pair x r ∈ v (some 6)) := by firstOrder
  have eq : shadow P R Q K T p π = (prod K Q).sep fun z =>
      ∃ x ∈ K, ∃ r ∈ P, ∃ q ∈ Q, pair r q ∈ graphOn P π ∧ z = pair x q ∧
        pair r p ∈ R ∧ pair x r ∈ T := by
    ext z
    rw [shadow,mem_sep,mem_sep]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨x,i,r,j,rfl,y⟩
      exact ⟨x,i,r,j,_,e.maps _ j,pair_graphOn.mpr ⟨j,rfl⟩,rfl,y⟩
    · rintro ⟨x,i,r,j,q,_,w,rfl,y⟩
      exact ⟨x,i,r,j,congrArg (pair x) (pair_graphOn.mp w).2,y⟩
  rw [eq]
  exact c.sep b.model (b.model.product k a) ![K,P,Q,graphOn P π,p,R,T] (by
    intro i; fin_cases i
    · exact k
    · exact b.order.conditions
    · exact a
    · exact e.graph
    · exact b.point hp
    · exact b.order.order
    · exact h)

theorem compatible (d : Down K R T) (c : ConsistentAt P R K T p π)
    (hx : x ∈ K) (i : relates R r p) (j : relates R s p)
    (l : relates S (π s) (π r)) (v : pair x r ∈ T) :
    ∃ t ∈ P, relates R t s ∧ pair x t ∈ T := by
  obtain ⟨a,y,eq⟩ := e.lift (e.source.left i) l
  exact Classical.byContradiction (c x hx a s (e.source.chain y i) j eq (d hx y v))

theorem shadow_read (g : Generic M P R G) (hp : p ∈ G) (d : Down K R T)
    (k : K ∈ M) (h : T ∈ M) (c : ConsistentAt P R K T p π) :
    readBits K G T = readBits K (project Q S G π) (shadow P R Q K T p π) := by
  have b := e.source
  ext x
  rw [readBits,readBits,mem_sep,mem_sep]
  apply and_congr_right
  intro hx
  constructor
  · rintro ⟨r,hr,v⟩
    obtain ⟨s,hs,i,j⟩ := g.directed _ hp _ hr
    exact ⟨_,e.image g hs,shadow_iff.mpr ⟨hx,e.maps _ (b.left i),s,b.left i,rfl,i,d hx j v⟩⟩
  · rintro ⟨q,hq,v⟩
    obtain ⟨_,_,r,_,rfl,i,u⟩ := shadow_iff.mp v
    obtain ⟨_,s,hs,l⟩ := mem_sep.mp hq
    obtain ⟨a,ha,y,z⟩ := g.directed _ hp _ hs
    let D := P.sep fun w => pair x w ∈ T
    have code : Expressible (fun _ (w : Option (Fin 2) → Z) =>
        pair (w (some 0)) (w none) ∈ w (some 1)) := by firstOrder
    have hd : D ∈ M := code.sep b.model b.order.conditions ![x,T]
      (by intro n; fin_cases n; exact b.model.trans _ k hx; exact h)
    have dense (w) (_ : w ∈ P) (j : relates R w a) : ∃ t ∈ D, relates R t w := by
      obtain ⟨t,ht,o,f⟩ := e.compatible d c hx i (b.chain j y)
        (e.target.chain (e.mono (b.chain j z)) l) u
      exact ⟨t,mem_sep.mpr ⟨ht,f⟩,o⟩
    obtain ⟨t,ht,f⟩ := b.below g hd ha dense
    exact ⟨t,ht,(mem_sep.mp f).2⟩

/-- Membership in the actual projected extension is exactly local consistency.
There is no quantification over external names in the test on the right. -/
theorem membership (g : Generic M P R G) (k : K ∈ M) (h : T ∈ M) (d : Down K R T) :
    readBits K G T ∈ extension M (project Q S G π) ↔
      ∃ p ∈ G, ConsistentAt P R K T p π := by
  constructor
  · intro a
    have sub : readBits K G T ⊆ K := sep_subset
    obtain ⟨U,hU,f,eq⟩ := (nice_iff e.target (e.generic g) k sub).mp a
    rw [← e.pull_read f g] at eq
    obtain ⟨p,hp,c⟩ := (equality_iff e.source g k h (e.pull_mem k (mem_inter.mp hU).2)
      d (e.pull_down f)).mp eq
    exact ⟨p,hp,e.consistency c⟩
  · rintro ⟨p,hp,c⟩
    rw [e.shadow_read g hp d k h c]
    have gen := e.generic g
    have sub := e.target.ground gen
    exact read_mem (e.target.zf gen) (sub k) (e.target.generic_mem gen)
      (sub (e.shadow_mem (g.cond _ hp) k h))

/-- A negative decision yields opposite signs under *two prescribed* slices. -/
theorem split (d : Down K R T) (hs : s ∈ P) (eq : π r = π s)
    (bad : ¬ ConsistentAt P R K T r π) :
    ∃ x ∈ K, ∃ a b, relates R a r ∧ relates R b s ∧ π a = π b ∧
      ((pair x a ∈ T ∧ NoBit P R T x b) ∨ (NoBit P R T x a ∧ pair x b ∈ T)) := by
  have m := e.source
  by_contra none
  apply bad
  intro x hx u v i j same yes no
  have l := e.mono i
  rw [eq] at l
  obtain ⟨a,y,k⟩ := e.lift hs l
  obtain ⟨b,z,w⟩ := dense_bit m (m.left y) x T
  have h := e.mono z
  rw [k] at h
  rcases w with pos|neg
  · rw [same] at h
    obtain ⟨c,t,match'⟩ := e.lift (m.left j) h
    exact none ⟨x,hx,c,b,m.chain t j,m.chain z y,match',.inr ⟨no.mono m t,pos⟩⟩
  · obtain ⟨c,t,match'⟩ := e.lift (m.left i) h
    exact none ⟨x,hx,c,b,m.chain t i,m.chain z y,match',.inl ⟨d hx t yes,neg⟩⟩

end Exact

end
end CanonicalContinuum
