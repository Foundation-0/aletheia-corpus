import VerificationMaster.Thin

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}
open Limit.Packing Iteration

theorem convert (d : Base M P R) (o : D.IsOrdinal) (f : IsFunc P D F)
    (gen : Generic M P R g) : Generic M P (Thin R F) g := by
  have comp (p q : Z) (h : relates R p q) :
      relates (Thin R F) p q ∨ relates (Thin R F) q p := by
    by_cases k : relates R q p
    · rcases (o.mem (value f (d.left h))).mem_trichotomous (o.mem (value f (d.right h))) with a|a|a
      · exact .inl (thin.mpr ⟨h,.inr (.inl a)⟩)
      · exact .inl (thin.mpr ⟨h,.inr (.inr a)⟩)
      exact .inr (thin.mpr ⟨k,.inr (.inl a)⟩)
    exact .inl (thin.mpr ⟨h,.inl k⟩)
  have refl (p : Z) (h : p ∈ g) : relates (Thin R F) p p :=
    thin.mpr ⟨d.order.refl p (gen.cond _ h),.inr (.inr rfl)⟩
  refine ⟨gen.nonempty,gen.cond,fun p h q k r => gen.upward p h q k (thin.mp r).1,?_,?_⟩
  · intro p h q k
    obtain ⟨u,t,v,w⟩ := gen.directed p h q k
    rcases comp _ _ v with a|a
    · rcases comp _ _ w with b|b
      · exact ⟨u,t,a,b⟩
      rcases comp _ _ (d.chain (thin.mp b).1 v) with c|c
      · exact ⟨q,k,c,refl q k⟩
      exact ⟨p,h,refl p h,c⟩
    rcases comp _ _ (d.chain (thin.mp a).1 w) with c|c
    · exact ⟨p,h,refl p h,c⟩
    exact ⟨q,k,c,refl q k⟩
  intro U h b
  obtain ⟨p,k⟩ := gen.nonempty
  apply d.below gen h k
  intro q l _
  obtain ⟨r,t,s⟩ := b.2.1 q l
  exact ⟨r,t,(thin.mp s).1⟩

theorem as_base (m : ModelsZF M) (o : Sieve.forcing (Sieve.inside M) P R) :
    Base M P R := by
  obtain ⟨hp,_,⟨hr,d⟩,r,t,_⟩ := o
  refine ⟨m,hp,hr,?_,fun a h => at_iff.mp (r _ h),fun a b c u v =>
    at_iff.mp (t _ _ _ (at_iff.mpr u) (at_iff.mpr v))⟩
  intro z h
  obtain ⟨i,j,hi,hj,e⟩ := d _ h
  exact mem_prod.mpr ⟨i,hi,j,hj,pair_iff.mp e⟩

end
end VerificationMaster.Nice
