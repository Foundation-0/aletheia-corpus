import Foundations.CardinalTransfer

/-! Restrict the finite elementarity certificate to a transitive set
covering the domains, assignments and their truth tables. This makes
the certificate available in a full rank cut. -/
namespace UniversalDet.Foundations.Simulation
noncomputable section
open ZFSet OrdinalDefinition
variable {M W D G X Y A : Z} {n : ℕ}

def clip (D G : Z) := G ∩ prod D D

theorem clipped {p q : Z} (k : pair p q ∈ G) (hp : p ∈ D) (hq : q ∈ D) :
    pair p q ∈ clip D G := mem_inter.mpr ⟨k,pair_mem_prod.mpr ⟨hp,hq⟩⟩

theorem table_inside (m : M.IsTransitive) (t : D.IsTransitive) (c : Capacity M D X)
    {P : Z → Prop} (ha : A ∈ M) (h : Table M (natZ n) X A P) : A ∈ D :=
  t _ c.2.2.2 (mem_inter.mpr ⟨mem_powerset.mpr (fun _ k =>
    space (m _ ha k) ((h _ (m _ ha k)).mp k).1),ha⟩)

theorem clip_step {R : Rule} (m : M.IsTransitive) (t : D.IsTransitive)
    (sub : D ⊆ W) (inc : W ⊆ M) (cx : Capacity M D X) (cy : Capacity M D Y)
    (h : Step (op R) M omegaZ G X Y) : Step (op R) W omegaZ (clip D G) X Y := by
  intro z hz B hB b hb C hC c hc k l
  obtain ⟨i,rfl⟩ := omegaZ_cases hz
  obtain ⟨A,ha,a,hy,e,u,v⟩ := h _ hz B (inc hB) b (inc hb) C (inc hC) c (inc hc)
    (mem_inter.mp k).1 (mem_inter.mp l).1
  have ha' := table_inside m t cx ha u
  have hy' := table_inside m t cy hy v
  exact ⟨A,sub ha',a,sub hy',clipped e ha' hy',fun _ p => u _ (inc p),fun _ p => v _ (inc p)⟩

theorem clip_test (m : M.IsTransitive) (t : D.IsTransitive) (sub : D ⊆ W) (inc : W ⊆ M)
    (cx : Capacity M D X) (cy : Capacity M D Y) (h : Test M omegaZ G X Y) :
    Test W omegaZ (clip D G) X Y := by
  obtain ⟨⟨f,un,fix,mem,seq⟩,a,b,c,d,e⟩ := h
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,k⟩ := f x hx
    exact ⟨y,hy,clipped k (t _ cx.1 hx) (t _ cy.1 hy)⟩
  · exact fun x hx y hy z hz u v => un x hx y hy z hz (mem_inter.mp u).1 (mem_inter.mp v).1
  · exact fun i hi => clipped (fix _ hi) (t _ cx.2.1 hi) (t _ cx.2.1 hi)
  · exact fun p hp q hq A hA a ha u v =>
      mem p (inc hp) q (inc hq) A (inc hA) a (inc ha) (mem_inter.mp u).1 (mem_inter.mp v).1
  · intro n hn p hp k
    obtain ⟨i,rfl⟩ := omegaZ_cases hn
    obtain ⟨q,hq,v,g,w⟩ := seq _ hn p (inc hp) k
    have qd := t _ cy.2.2.1 (space hq g)
    exact ⟨q,sub qd,clipped v (t _ cx.2.2.1 (space (inc hp) k)) qd,g,
      fun j hj x hx y hy u l => w j hj x hx y hy u (mem_inter.mp l).1⟩
  · exact clip_step (R := fun U i k p => Match U i k p Eq) m t sub inc cx cy a
  · exact clip_step (R := fun U i k p => Match U i k p (· ∈ ·)) m t sub inc cx cy b
  · exact clip_step (R := fun _ B _ p => p ∉ B) m t sub inc cx cy c
  · exact clip_step (R := fun _ B C p => p ∈ B ∧ p ∈ C) m t sub inc cx cy d
  · exact clip_step (R := fun _ B _ p => ∃ q ∈ B, ∀ z ∈ p, z ∈ q) m t sub inc cx cy e

end
end UniversalDet.Foundations.Simulation
