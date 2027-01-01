import Continuum.Classification

namespace CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M P R Q S K G T U p q r s x t τ : Z} {π : Z → Z}


variable {D E J RD RE RJ : Z} {δ ε ι : Z → Z}

/-- Below a common p the D and E restrictions can be used together. This is
weaker than amalgamation with both projections equal and includes disjoint sets. -/
def Amalgamates (R RD RE p : Z) (δ ε ι : Z → Z) :=
  ∀ r s, relates R r p → relates R s p → ι r = ι s →
    ∃ t, relates R t p ∧ relates RD (δ t) (δ r) ∧ relates RE (ε t) (ε s)

theorem meet (a : Exact M P R D RD δ) (b : Exact M P R E RE ε)
    (join : Amalgamates R RD RE p δ ε ι)
    (d : Down K R T) (h : ConsistentAt P R K T p δ) (k : ConsistentAt P R K T p ε) :
    ConsistentAt P R K T p ι := by
  intro x hx r s i j eq v w
  obtain ⟨t,l,u,y⟩ := join r s i j eq
  obtain ⟨z,_,o,f⟩ := a.compatible d h hx i l u v
  have le := b.target.chain (b.mono o) y
  obtain ⟨c,q,n⟩ := b.lift (b.source.left j) le
  exact k x hx z c (b.source.chain o l) (b.source.chain q j) n.symm f (w.mono b.source q)

theorem increase (f : ∀ r s, relates R r p → relates R s p → ε r = ε s → δ r = δ s)
    (h : ConsistentAt P R K T p δ) : ConsistentAt P R K T p ε :=
  fun x hx r s i j eq => h x hx r s i j (f r s i j eq)

theorem full (b : Base M P R) (p : Z) :
    ConsistentAt P R K T p id := by
  intro x _ r s i _ eq v w
  change r = s at eq
  subst s
  have hr := b.left i
  exact w ⟨r,hr,b.reflexive hr,v⟩

theorem meet_extension (a : Exact M P R D RD δ) (b : Exact M P R E RE ε)
    (c : Exact M P R J RJ ι) (g : Generic M P R G)
    (join : ∀ p ∈ P, Amalgamates R RD RE p δ ε ι)
    (k : K ∈ M) (h : T ∈ M) (d : Down K R T)
    (u : readBits K G T ∈ extension M (project D RD G δ))
    (v : readBits K G T ∈ extension M (project E RE G ε)) :
    readBits K G T ∈ extension M (project J RJ G ι) := by
  obtain ⟨p,hp,i⟩ := (a.membership g k h d).mp u
  obtain ⟨q,hq,j⟩ := (b.membership g k h d).mp v
  obtain ⟨r,hr,l,m⟩ := g.directed _ hp _ hq
  exact (c.membership g k h d).mpr ⟨r,hr,meet a b (join _ (g.cond _ hr)) d
    (i.mono a.source l) (j.mono b.source m)⟩

def good (P R K T F : Z) := P.sep fun p =>
  ∀ x ∈ K, ∀ r ∈ P, ∀ s ∈ P, relates R r p → relates R s p →
    (∃ q ∈ (⋃₀ (⋃₀ F)), pair r q ∈ F ∧ pair s q ∈ F) →
    pair x r ∈ T → NoBit P R T x s → False

namespace Exact
variable (e : Exact M P R Q S π)
include e

theorem good_iff : p ∈ good P R K T (graphOn P π) ↔ p ∈ P ∧ ConsistentAt P R K T p π := by
  rw [good,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx r s i j eq
    have a := e.source.left i
    have b := e.source.left j
    have f : pair r (π r) ∈ graphOn P π := pair_graphOn.mpr ⟨a,rfl⟩
    have y := mem_sUnion_of_mem (show π r ∈ ({r,π r} : Z) by simp)
      (mem_sUnion_of_mem (show ({r,π r} : Z) ∈ pair r (π r) by simp [pair]) f)
    exact h x hx r a s b i j ⟨_,y,f,pair_graphOn.mpr ⟨b,eq⟩⟩
  · rintro h x hx r _ s _ i j ⟨q,_,u,v⟩
    exact h x hx r s i j ((pair_graphOn.mp u).2.symm.trans (pair_graphOn.mp v).2)

theorem good_mem (k : K ∈ M) (h : T ∈ M) : good P R K T (graphOn P π) ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 6) → Z) =>
      ∀ x ∈ v (some 0), ∀ r ∈ v (some 1), ∀ s ∈ v (some 1),
      relates (v (some 2)) r (v none) → relates (v (some 2)) s (v none) →
      (∃ q ∈ v (some 3), pair r q ∈ v (some 4) ∧ pair s q ∈ v (some 4)) →
      pair x r ∈ v (some 5) → NoBit (v (some 1)) (v (some 2)) (v (some 5)) x s → False) := by
    unfold relates NoBit
    unfold relates
    firstOrder
  have b := e.source
  have m := b.model
  exact c.sep m b.order.conditions ![K,P,R,⋃₀ (⋃₀ (graphOn P π)),graphOn P π,T] (by
    intro i; fin_cases i
    · exact k
    · exact b.order.conditions
    · exact b.order.order
    · exact m.union _ (m.union _ e.graph)
    · exact e.graph
    · exact h)

theorem decision (g : Generic M P R G) (k : K ∈ M) (h : T ∈ M) :
    ∃ p ∈ G, ConsistentAt P R K T p π ∨ ∀ r, relates R r p → ¬ ConsistentAt P R K T r π := by
  rcases e.source.decide g (e.good_mem k h) with ⟨p,hp,i⟩|⟨p,hp,i⟩
  · exact ⟨p,hp,.inl (e.good_iff.mp i).2⟩
  exact ⟨p,hp,.inr fun r j v => i ⟨r,e.good_iff.mpr ⟨e.source.left j,v⟩,j⟩⟩

theorem avoids (g : Generic M P R G) (hp : p ∈ G) (k : K ∈ M) (h : T ∈ M)
    (d : Down K R T) (n : ∀ r, relates R r p → ¬ ConsistentAt P R K T r π) :
    readBits K G T ∉ extension M (project Q S G π) := by
  intro v
  obtain ⟨r,hr,a⟩ := (e.membership g k h d).mp v
  obtain ⟨s,_,i,j⟩ := g.directed _ hp _ hr
  exact n s i (a.mono e.source j)

end Exact

end
end CanonicalContinuum
