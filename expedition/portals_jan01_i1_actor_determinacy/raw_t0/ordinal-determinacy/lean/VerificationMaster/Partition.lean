import VerificationMaster.Syntax

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}

theorem knows_iff (d : Base M P R) {I : Z} (h : IsFunc I X s) :
    Sieve.decides R a p s ↔ Knows P R a p s := by
  constructor
  · intro k z l
    obtain ⟨i,_,x,_,rfl⟩ := mem_prod.mp (h.1 l)
    exact (read d).mp (k _ _ (at_iff.mpr l))
  exact fun k _ _ u => (read d).mpr (k _ (at_iff.mp u))

theorem branch_iff (d : Base M P R) (ha : a ∈ M) (hb : b ∈ M) :
    Sieve.forcesBranch (Sieve.inside M) R p X Y T a b ↔ Branch M omegaZ P R p X Y T a b := by
  refine and_congr (name_iff d ha) (and_congr (name_iff d hb) ?_)
  constructor
  · intro h i k q _ l
    obtain ⟨r,s,t,w,u,v,y,z,c⟩ := h i q ((finite d.model).mpr k) (at_iff.mpr l)
    obtain ⟨a,f⟩ := maps_iff.mp u
    obtain ⟨b,g⟩ := maps_iff.mp v
    exact ⟨_,d.left (at_iff.mp w),at_iff.mp w,s,a,t,b,⟨f,g⟩,
      (knows_iff d f).mp y,(knows_iff d g).mp z,at_iff.mp c⟩
  intro h i q k l
  obtain ⟨r,_,t,s,v,w,z,⟨f,g⟩,a,b,c⟩ := h i ((finite d.model).mp k) q
    (d.left (at_iff.mp l)) (at_iff.mp l)
  exact ⟨r,s,w,at_iff.mpr t,maps_iff.mpr ⟨v,f⟩,maps_iff.mpr ⟨z,g⟩,
    (knows_iff d f).mpr a,(knows_iff d g).mpr b,at_iff.mpr c⟩

theorem split_iff (d : Base M P R) :
    Sieve.partition (Sieve.inside M) P R X Y Z' T H ↔ Split M omegaZ P R X Y Z' T H := by
  constructor
  · intro h p hp a ha v
    obtain ⟨u,t⟩ := h p a hp ((name_iff d ha).mpr v)
    constructor
    · rintro ⟨b,hb,c,hc,w,z⟩
      exact u ⟨b,c,(branch_iff d ha hb).mpr w,(branch_iff d ha hc).mpr z⟩
    intro q _ l
    obtain ⟨r,k,y⟩ := t q (at_iff.mpr l)
    refine ⟨r,d.left (at_iff.mp k),at_iff.mp k,?_⟩
    exact y.imp (fun ⟨_,j⟩ => ⟨_,j.2.1.1,(branch_iff d ha j.2.1.1).mp j⟩)
      (fun ⟨_,j⟩ => ⟨_,j.2.1.1,(branch_iff d ha j.2.1.1).mp j⟩)
  intro h p a hp v
  obtain ⟨u,t⟩ := h p hp a v.1 ((name_iff d v.1).mp v)
  constructor
  · rintro ⟨b,c,w,z⟩
    exact u ⟨b,w.2.1.1,c,z.2.1.1,(branch_iff d v.1 w.2.1.1).mp w,(branch_iff d v.1 z.2.1.1).mp z⟩
  intro q l
  obtain ⟨r,_,k,y⟩ := t q (d.left (at_iff.mp l)) (at_iff.mp l)
  exact ⟨r,at_iff.mpr k,y.imp (fun ⟨_,b,j⟩ => ⟨_,(branch_iff d v.1 b).mpr j⟩)
      (fun ⟨_,c,j⟩ => ⟨_,(branch_iff d v.1 c).mpr j⟩)⟩

end
end VerificationMaster.Nice
