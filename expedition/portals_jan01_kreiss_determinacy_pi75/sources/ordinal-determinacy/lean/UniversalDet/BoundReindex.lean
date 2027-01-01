import UniversalDet.FinalModel
import UniversalDet.IterationValClosed

/-!
# Reindexing a forcing order along a ground-model surjection

A condition is as strong as its image. Points of one fiber are
equivalent, so the inverse image of a generic filter is again generic.
Each extension contains the other filter, and hence both interpretations
of the ground names give exactly the same universe.
-/
namespace UniversalDet.Bound
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M P R A f E g D x y p q : Z}

namespace Reindex

def order (A P R f : Z) := filterPairs (prod A A) fun x y =>
  ∃ p ∈ P, ∃ q ∈ P, pair x p ∈ f ∧ pair y q ∈ f ∧ relates R p q

def pull (A f g : Z) := A.sep fun x => ∃ p ∈ g, pair x p ∈ f
def push (P f D : Z) := P.sep fun p => ∃ x ∈ D, pair x p ∈ f

theorem pull_mem (m : ModelsZF M) (ha : A ∈ M) (hf : f ∈ M) (hg : g ∈ M) :
    pull A f g ∈ M := by
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ p ∈ v (some 0), pair (v none) p ∈ v (some 1)) := by firstOrder
  exact h.sep m ha ![g,f] (by intro i; fin_cases i; exact hg; exact hf)

theorem push_mem (m : ModelsZF M) (hp : P ∈ M) (hf : f ∈ M) (hd : D ∈ M) :
    push P f D ∈ M := by
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ x ∈ v (some 0), pair x (v none) ∈ v (some 1)) := by firstOrder
  exact h.sep m hp ![D,f] (by intro i; fin_cases i; exact hd; exact hf)

theorem order_mem (m : ModelsZF M) (o : GroundOrder M P R) (ha : A ∈ M)
    (hf : f ∈ M) : order A P R f ∈ M := by
  let k := fun i : Fin 3 => some (some (some i))
  have h : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
      ∃ p ∈ v (k 0), ∃ q ∈ v (k 0), pair (v (some none)) p ∈ v (k 1) ∧
        pair (v none) q ∈ v (k 1) ∧ relates (v (k 2)) p q) := by
    unfold relates
    firstOrder
  obtain ⟨φ,t⟩ := h
  have hv : InModel M ![P,f,R] := by
    intro i; fin_cases i; exact o.conditions; exact hf; exact o.order
  have a := m.product ha ha
  apply m.filter a _ _ hv φ
  intro x hx y hy z hz
  exact t M m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z ![P,f,R])))
    (((hv.cons (m.trans _ a hz)).cons hx).cons hy)

theorem relates_iff (onto : Onto A P f) (xp : pair x p ∈ f) (yq : pair y q ∈ f) :
    relates (order A P R f) x y ↔ relates R p q := by
  have l := pair_mem_prod.mp (onto.1.1 xp)
  have r := pair_mem_prod.mp (onto.1.1 yq)
  constructor
  · intro h
    obtain ⟨_,a,_,b,_,xa,yb,k⟩ := pair_filterPairs.mp h
    obtain rfl := (onto.1.2 x l.1).unique xa xp
    obtain rfl := (onto.1.2 y r.1).unique yb yq
    exact k
  · intro h
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l.1,r.1⟩,p,l.2,q,r.2,xp,yq,h⟩

theorem ground (m : ModelsZF M) (o : GroundOrder M P R) (ha : A ∈ M)
    (hf : f ∈ M) (onto : Onto A P f) : GroundOrder M A (order A P R f) := by
  refine ⟨ha,order_mem m o ha hf,by unfold order filterPairs; exact sep_subset,?_,?_⟩
  · intro x hx
    obtain ⟨p,xp,_⟩ := onto.1.2 x hx
    exact (relates_iff onto xp xp).mpr (o.refl _ (pair_mem_prod.mp (onto.1.1 xp)).2)
  · intro x y z u v
    obtain ⟨_,p,_,q,_,xp,yq,h⟩ := pair_filterPairs.mp u
    obtain ⟨_,_,_,r,_,_,zr,_⟩ := pair_filterPairs.mp v
    exact (relates_iff onto xp zr).mpr (o.trans _ _ _ h ((relates_iff onto yq zr).mp v))

theorem dense (onto : Onto A P f)
    (d : Dense (fun x => x ∈ A) (relates (order A P R f)) D) :
    Dense (fun p => p ∈ P) (relates R) (push P f D) := by
  refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,xp⟩ := onto.2 p hp
    obtain ⟨y,hy,k⟩ := d.2.1 x hx
    obtain ⟨q,yq,_⟩ := onto.1.2 y (d.1 y hy)
    exact ⟨q,mem_sep.mpr ⟨(pair_mem_prod.mp (onto.1.1 yq)).2,y,hy,yq⟩,
      (relates_iff onto yq xp).mp k⟩
  · intro p hp q hq k
    obtain ⟨_,x,hx,xp⟩ := mem_sep.mp hp
    obtain ⟨y,hy,yq⟩ := onto.2 _ hq
    exact mem_sep.mpr ⟨hq,y,d.2.2 x hx y hy ((relates_iff onto yq xp).mpr k),yq⟩

theorem generic (m : ModelsZF M) (o : GroundOrder M P R) (hf : f ∈ M)
    (onto : Onto A P f) (gen : Generic M P R g) :
    Generic M A (order A P R f) (pull A f g) := by
  refine ⟨?_,fun _ h => (mem_sep.mp h).1,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := gen.nonempty
    obtain ⟨x,hx,xp⟩ := onto.2 p (gen.cond _ hp)
    exact ⟨x,mem_sep.mpr ⟨hx,p,hp,xp⟩⟩
  · intro x hx y hy k
    obtain ⟨_,p,hp,xp⟩ := mem_sep.mp hx
    obtain ⟨q,yq,_⟩ := onto.1.2 y hy
    have hq := (pair_mem_prod.mp (onto.1.1 yq)).2
    exact mem_sep.mpr ⟨hy,q,gen.upward p hp q hq ((relates_iff onto xp yq).mp k),yq⟩
  · intro x hx y hy
    obtain ⟨_,p,hp,xp⟩ := mem_sep.mp hx
    obtain ⟨_,q,hq,yq⟩ := mem_sep.mp hy
    obtain ⟨r,hr,rp,rq⟩ := gen.directed p hp q hq
    obtain ⟨z,hz,zr⟩ := onto.2 r (gen.cond _ hr)
    exact ⟨z,mem_sep.mpr ⟨hz,r,hr,zr⟩,(relates_iff onto zr xp).mpr rp,
      (relates_iff onto zr yq).mpr rq⟩
  · intro D hd d
    obtain ⟨p,hp,h⟩ := gen.meet _ (push_mem m o.conditions hf hd) (dense onto d)
    obtain ⟨_,x,hx,xp⟩ := mem_sep.mp h
    exact ⟨x,mem_sep.mpr ⟨d.1 x hx,p,hp,xp⟩,hx⟩

theorem recover (onto : Onto A P f) (gen : Generic M P R g) :
    push P f (pull A f g) = g := by
  ext p
  constructor
  · intro h
    obtain ⟨_,x,hx,xp⟩ := mem_sep.mp h
    obtain ⟨xa,q,hq,xq⟩ := mem_sep.mp hx
    exact (onto.1.2 x xa).unique xq xp ▸ hq
  · intro hp
    obtain ⟨x,hx,xp⟩ := onto.2 p (gen.cond _ hp)
    exact mem_sep.mpr ⟨gen.cond _ hp,x,mem_sep.mpr ⟨hx,p,hp,xp⟩,xp⟩

end Reindex

theorem reindex (m : ModelsZFC M) (o : GroundOrder M P R) (ha : A ∈ M)
    (hf : f ∈ M) (onto : Onto A P f) (inc : ∃ g, Generic M P R g ∧ Evaluates M E g) :
    ∃ S, GroundOrder M A S ∧ ∃ h, Generic M A S h ∧ Evaluates M E h := by
  obtain ⟨g,gen,ev⟩ := inc
  have r := Reindex.ground m.1 o ha hf onto
  have k := Reindex.generic m.1 o hf onto gen
  refine ⟨_,r,_,k,?_⟩
  have b : Base M P R := ⟨m.1,o⟩
  have c : Base M A (Reindex.order A P R f) := ⟨m.1,r⟩
  have v := (preserves_zfc m o g gen).1
  have u := (preserves_zfc m r _ k).1
  have hmem := Reindex.pull_mem v (b.ground gen ha) (b.ground gen hf) (b.generic_mem gen)
  have gmem := Reindex.push_mem u (c.ground k o.conditions) (c.ground k hf) (c.generic_mem k)
  rw [Reindex.recover onto gen] at gmem
  have eq := evaluations_eq (eval_extension M g) (eval_extension M (Reindex.pull A f g))
    v u (b.ground gen) (c.ground k) gmem hmem
  rw [extension_eq ev,eq]
  exact eval_extension _ _

end
end UniversalDet.Bound
