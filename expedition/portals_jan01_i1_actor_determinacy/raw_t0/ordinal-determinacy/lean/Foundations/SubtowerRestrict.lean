import Foundations.SubtowerPositive

/-! A restriction that preserves compatibility and meets all its
dense open sets is a generic filter for the induced order. -/
namespace UniversalDet.Foundations.Subtower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
open Limit.OrderTest

def Reflects (P R Q : Z) :=
  (∀ p ∈ Q, p ∈ P) ∧ ∀ p ∈ Q, ∀ q ∈ Q, Common P R p q → Common Q R p q

def resolves (Q R p q : Z) := relates R q p ∨ ¬ Common Q R q p

theorem refine_both (b : Base M Q R) (hp : p ∈ Q) (hq : q ∈ Q) :
    Q.sep (fun a => resolves Q R p a ∧ resolves Q R q a) ∈ openSets M Q R := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      resolves (v (some 0)) (v (some 1)) (v (some 2)) (v none) ∧
      resolves (v (some 0)) (v (some 1)) (v (some 3)) (v none)) := by
    unfold resolves Common relates
    firstOrder
  have step (x) (hx : x ∈ Q) (p) : ∃ a ∈ Q, relates R a x ∧ resolves Q R p a := by
    by_cases k : Common Q R x p
    · obtain ⟨a,h,i,j⟩ := k
      exact ⟨_,h,i,.inl j⟩
    exact ⟨_,hx,b.reflexive hx,.inr k⟩
  have down {x y p} (h : relates R x y) (k : resolves Q R p y) : resolves Q R p x :=
    k.imp (fun i => b.chain h i) (fun n ⟨_,a,i,j⟩ => n ⟨_,a,b.chain i h,j⟩)
  refine openSets_iff.mpr ⟨e.sep b.model b.order.conditions ![Q,R,p,q] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact b.point hp;
    exact b.point hq),fun _ t => (mem_sep.mp t).1,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,k,u⟩ := step x hx p
    obtain ⟨c,hc,r,v⟩ := step a ha q
    exact ⟨_,mem_sep.mpr ⟨hc,down r u,v⟩,b.chain r k⟩
  intro x hx y hy t
  obtain ⟨_,u,v⟩ := mem_sep.mp hx
  exact mem_sep.mpr ⟨hy,down t u,down t v⟩

theorem restricts_generic (b : Base M P R) (gen : Generic M P R g) (hq : Q ∈ M)
    (r : Reflects P R Q) (n : (g ∩ Q).Nonempty)
    (hits : ∀ D ∈ openSets M Q (induced R Q), ∃ p ∈ D, p ∈ g) :
    Generic M Q (induced R Q) (g ∩ Q) := by
  have a := Fixed.induced_base b hq (fun _ t => r.1 _ t)
  refine ⟨n,fun _ e => (mem_inter.mp e).2,?_,?_,?_⟩
  · intro x hx y hy k
    exact mem_inter.mpr ⟨gen.upward _ (mem_inter.mp hx).1 _ (r.1 _ hy) (Successor.imposed.mp k).1,hy⟩
  · intro x hx y hy
    obtain ⟨xg,xq⟩ := mem_inter.mp hx
    obtain ⟨yg,yq⟩ := mem_inter.mp hy
    obtain ⟨z,hz,zg⟩ := hits _ (refine_both a xq yq)
    obtain ⟨zq,s,t⟩ := mem_sep.mp hz
    have e (u) (ug : u ∈ g) (uq : u ∈ Q) : Common Q (induced R Q) z u := by
      obtain ⟨v,hv,i,j⟩ := gen.directed _ zg _ ug
      obtain ⟨w,hw,k,l⟩ := r.2 z zq u uq ⟨_,gen.cond _ hv,i,j⟩
      exact ⟨_,hw,Successor.imposed.mpr ⟨k,hw,zq⟩,Successor.imposed.mpr ⟨l,hw,uq⟩⟩
    exact ⟨_,mem_inter.mpr ⟨zg,zq⟩,s.resolve_right (not_not.mpr (e _ xg xq)),
      t.resolve_right (not_not.mpr (e _ yg yq))⟩
  intro D hd d
  obtain ⟨p,hp,k⟩ := hits _ (openSets_iff.mpr ⟨hd,d⟩)
  exact ⟨_,mem_inter.mpr ⟨k,d.1 _ hp⟩,hp⟩

end
end UniversalDet.Foundations.Subtower
