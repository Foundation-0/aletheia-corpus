import Goldberg.Finite

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Propagation Pullback.CutTree
variable {n : ℕ}

theorem limit_support (m : ModelsZF D) (u : IsMeasure D I U)
    (p : ∃ X ∈ U, Emb D X (omegaLimit D)) :
    ∃ n, ∃ X ∈ U, Emb D X (aleph D n) := by
  obtain ⟨X,j,F,b,w,h⟩ := p
  obtain ⟨f,r,e⟩ := aleph_fn m
  let A := fun i => X.sep fun x => ev F x ∈ f i
  have k := (u.parts j).1
  have d : Fn D A := by unfold A; model
  by_contra s
  have o := dom u
  have c : Fn D (fun i => I \ A i) := by uniform
  have v (n : ℕ) : I \ A (natZ n) ∈ U := by
    have l := (u.parts j).2
    have a : A (natZ n) ∈ powers D I := mem_powers.mpr
      ⟨d.val (natZ_mem m n),fun _ z => l (mem_sep.mp z).1⟩
    apply (u.decides _ a).resolve_left
    intro q
    apply s
    refine ⟨n,_,q,F,b,?_,fun _ y _ t => h _ (mem_sep.mp y).1 _ (mem_sep.mp t).1⟩
    intro x i
    rw [← e]
    exact (mem_sep.mp i).2
  obtain ⟨x,t⟩ := u.nonempty (u.inter _ j _ (u.complete _ (SuslinSelect.sequence_old m c) v))
  obtain ⟨a,g⟩ := mem_inter.mp t
  obtain ⟨n,l⟩ := in_limit.mp (w _ a)
  exact (mem_sdiff.mp ((mem_sep.mp g).2 n)).2 (mem_sep.mpr ⟨a,by rwa [e]⟩)

theorem bounded_supports (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (u : IsMeasure D I U) (v : IsMeasure D J V)
    (x : ∃ X ∈ U, Emb D X (omegaLimit D)) (y : ∃ Y ∈ V, Emb D Y (omegaLimit D)) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V := by
  have m := lr.1.1
  obtain ⟨n,X,a,F,b,r,j⟩ := limit_support m u x
  obtain ⟨l,Y,c,G,d,s,t⟩ := limit_support m v y
  let k := max n l
  exact CommonBase.lift m (aleph_old m _) (aleph_base w lr ad k).1 u v
    ⟨_,a,F,b,fun _ i => aleph_increasing m (show n ≤ k+1 by unfold k; omega) (r _ i),j⟩
    ⟨_,c,G,d,fun _ i => aleph_increasing m (show l ≤ k+1 by unfold k; omega) (s _ i),t⟩

theorem below_limit_successor (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (h : Hart D (omegaLimit D) H) (d : H ∈ D) :
    (∀ I ∈ H, TA.Square.UAAt D I) ∧
    (∀ I ∈ H, ∀ J ∈ H, ∀ U V, IsMeasure D I U → IsMeasure D J V →
      ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V) := by
  have m := lr.1.1
  constructor
  · intro I i
    apply (ua_at_iff m (m.trans _ d i)).mpr
    exact fun _ _ u v => (bounded_supports w lr ad u v
      ⟨_,u.unit,h.2.2 _ i⟩ ⟨_,v.unit,h.2.2 _ i⟩).2.1
  exact fun _ i _ j _ _ u v => bounded_supports w lr ad u v
    ⟨_,u.unit,h.2.2 _ i⟩ ⟨_,v.unit,h.2.2 _ j⟩

end
end VerificationMaster.Goldberg
