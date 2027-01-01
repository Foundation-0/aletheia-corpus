import Foundations.PovedaRecover
import UniversalDet.FixedRecord
import Foundations.ClosedLayers

/-! Restrict a countably closed order below a generic condition to
supply a greatest element without changing the generic extension. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def sectionAt (P R p : Z) := P.sep fun x => relates R x p

theorem section_base (b : Base D P R) (hp : p ∈ P) :
    Base D (sectionAt P R p) (induced R (sectionAt P R p)) := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v none) (v (some 0)) ∈ v (some 1)) := by firstOrder
  exact Fixed.induced_base b
    (c.sep b.model b.order.conditions ![p,R] (by
      intro i; fin_cases i; exact b.point hp; exact b.order.order)) sep_subset

theorem section_top (b : Base D P R) (hp : p ∈ P) :
    IsTop (sectionAt P R p) (induced R (sectionAt P R p)) p := by
  have u : p ∈ sectionAt P R p := mem_sep.mpr ⟨hp,b.reflexive hp⟩
  exact ⟨u,fun _ k => Successor.imposed.mpr ⟨(mem_sep.mp k).2,k,u⟩⟩

theorem section_closed (b : Base D P R) (cl : LiteralClosed D P R) (p : Z) :
    LiteralClosed D (sectionAt P R p) (induced R (sectionAt P R p)) := by
  intro f hf k
  let u : Play (Letter P) := fun i => ⟨_,(mem_sep.mp (f i).property).1⟩
  obtain ⟨r,hr,l⟩ := cl u hf (fun n => (Successor.imposed.mp (k n)).1)
  have h : r ∈ sectionAt P R p := mem_sep.mpr
    ⟨hr,b.chain (l 0) (mem_sep.mp (f 0).property).2⟩
  exact ⟨_,h,fun n => Successor.imposed.mpr ⟨l n,h,(f n).property⟩⟩

theorem section_generic (b : Base D P R) (gen : Generic D P R H) (hp : p ∈ H) :
    Generic D (sectionAt P R p) (induced R (sectionAt P R p)) (H ∩ sectionAt P R p) := by
  refine ⟨⟨p,mem_inter.mpr ⟨hp,(section_top b (gen.cond _ hp)).1⟩⟩,
    fun _ k => (mem_inter.mp k).2,?_,?_,?_⟩
  · intro r hr t ht l
    exact mem_inter.mpr ⟨gen.upward _ (mem_inter.mp hr).1 _ (mem_sep.mp ht).1
      (Successor.imposed.mp l).1,ht⟩
  · intro x hx y hy
    obtain ⟨a,u⟩ := mem_inter.mp hx
    obtain ⟨c,v⟩ := mem_inter.mp hy
    obtain ⟨r,hr,s,t⟩ := gen.directed _ a _ c
    have k : r ∈ sectionAt P R p := mem_sep.mpr ⟨gen.cond _ hr,b.chain s (mem_sep.mp u).2⟩
    exact ⟨_,mem_inter.mpr ⟨hr,k⟩,Successor.imposed.mpr ⟨s,k,u⟩,Successor.imposed.mpr ⟨t,k,v⟩⟩
  intro A ha d
  obtain ⟨r,hr,k⟩ := b.below gen ha hp (by
    intro q hq l
    obtain ⟨r,hr,t⟩ := d.2.1 _ (mem_sep.mpr ⟨hq,l⟩)
    exact ⟨_,hr,(Successor.imposed.mp t).1⟩)
  exact ⟨_,mem_inter.mpr ⟨hr,d.1 _ k⟩,k⟩

theorem section_eq (b : Base D P R) (gen : Generic D P R H) (hp : p ∈ H) :
    extension D H = extension D (H ∩ sectionAt P R p) := by
  let Q := sectionAt P R p
  let G := H ∩ Q
  have a := section_base b (gen.cond _ hp)
  have h := section_generic b gen hp
  refine evaluations_eq (eval_extension _ _) (eval_extension _ _) (b.zf gen) (a.zf h)
    (b.ground gen) (a.ground h) ?_
    ((b.zf gen).intersection (b.generic_mem gen) (b.ground gen a.order.conditions))
  have e : H = P.sep fun x => ∃ q ∈ G, pair q x ∈ R := by
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq,l,k⟩ := gen.directed _ hx _ hp
      exact mem_sep.mpr ⟨gen.cond _ hx,_,mem_inter.mpr
        ⟨hq,mem_sep.mpr ⟨gen.cond _ hq,k⟩⟩,l⟩
    intro hx
    obtain ⟨k,q,hq,l⟩ := mem_sep.mp hx
    exact gen.upward _ (mem_inter.mp hq).1 _ k l
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ q ∈ v (some 0), pair q (v none) ∈ v (some 1)) := by firstOrder
  exact Eq.mpr (congrArg (fun x => x ∈ extension D G) e) (show P.sep (fun x => ∃ q ∈ G, pair q x ∈ R) ∈ extension D G from
    c.sep (a.zf h) (a.ground h b.order.conditions) ![G,R] (by
      intro i; fin_cases i; exact a.generic_mem h; exact a.ground h b.order.order))

theorem closed_extension (b : Base D P R) (cl : LiteralClosed D P R)
    (gen : Generic D P R H) : Sealing.ClosedExtension D (extension D H) := by
  obtain ⟨p,hp⟩ := gen.nonempty
  exact ⟨_,_,_,_,section_base b (gen.cond _ hp),section_top b (gen.cond _ hp),
    section_closed b cl p,section_generic b gen hp,section_eq b gen hp⟩

theorem closed_step (b : Base D P R) (cl : LiteralClosed D P R)
    (gen : Generic D P R H) (l : max P.rank R.rank < δ) :
    Sealing.ClosedStep D (extension D H) δ := by
  obtain ⟨p,hp⟩ := gen.nonempty
  refine ⟨_,_,_,_,section_base b (gen.cond _ hp),section_top b (gen.cond _ hp),
    section_closed b cl p,?_,section_generic b gen hp,section_eq b gen hp⟩
  exact (max_le_max (rank_mono sep_subset)
    (rank_mono (fun _ k => (mem_inter.mp k).1))).trans_lt l

end
end UniversalDet.Foundations.Poveda
