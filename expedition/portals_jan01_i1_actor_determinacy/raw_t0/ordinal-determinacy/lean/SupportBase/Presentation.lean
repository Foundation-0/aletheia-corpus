import SupportBase.Density
import SmallRange.Recover

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Pool
open Names OrdinalDefinition SmallRange.Prefix
variable {P Q T Y E J S N R t u v w p q r s e h k l M G a b c d n : Z} {ι : Type}

def hasOp : Operation := fun M _ k n _ s => Bit M k n s

theorem has_code : OrdinalDefinition.Code hasOp := by
  intro ι i j k l r
  unfold hasOp Bit
  firstOrder

theorem Family.observe (m : ModelsZF D) (f : Family D H K Q P B)
    (o : Bits D H Q P T B) (a : Tuple D s) (i : k ∈ omegaZ) (j : y ∈ Cantor D)
    (e : pair k y ∈ s) (h : n ∈ omegaZ) :
    n ∈ y ↔ ∃ p ∈ P, pair p s ∈ B ∧ pair (pair k n) p ∈ T := by
  have l := (f.packets.2 s).mpr a
  constructor
  · intro v
    have ord (i) (b : i ∈ omegaZ) : Local D H i :=
      Names.atom (m.trans _ m.omega_mem b)
        (.inl ((show omegaZ.IsOrdinal from isOrdinal_toZFSet _).mem b))
    obtain ⟨p,t,w⟩ := f.realize m has_code (ord k i) (ord n h) (ord n h) l
      ⟨_,(mem_powers.mp j).1,e,v⟩ (by rintro _ _ _ _ sub ⟨_,g,b,d⟩; exact ⟨_,g,sub b,d⟩)
    exact ⟨_,t,(w _ l).mpr ⟨_,(mem_powers.mp j).1,e,v⟩,
      (o.test _ i _ h _ t).mpr fun _ k => (w _ k).mp⟩
  rintro ⟨p,t,w,r⟩
  obtain ⟨x,_,g,b⟩ := (o.test _ i _ h _ t).mp r s l w
  obtain rfl := a.uni e g
  exact b

theorem Family.top (m : ModelsZF D) (f : Family D H K Q P B)
    (o : Order D H Q P R B) : ∃ p, Forcing.IsTop P R p := by
  have a : (∅ : Z) ∈ Q := by
    apply (f.packets.2 _).mpr
    refine ⟨m.empty,_,natZ_in_omega 0,?_⟩
    rw [show natZ 0 = ∅ by simp [natZ]]
    exact ⟨fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨p,k,w⟩ := f.contains Q f.packets.1 (fun _ e => e)
    ⟨⟨_,a,a⟩,fun _ _ _ e _ => e⟩
  exact ⟨_,k,fun _ j => (o.test _ j _ k).mpr fun _ v _ => (w _ v).mpr v⟩

theorem Family.tickets (m : ModelsZF D) (ok : K.IsOrdinal) (f : Family D H K Q P B)
    (o : Order D H Q P R B) (v : Bits D H Q P T B) (a : Local D H A) :
    Tickets D (sectionL D ∅ A) P R T B := by
  have w := f.packets.2
  constructor
  · intro p k
    obtain ⟨s,i,r⟩ := f.starts p k
    exact ⟨s,(w s).mp i,r⟩
  · exact fun s t h k e p i l => f.extend p i s ((w _).mpr h) l t ((w _).mpr k) e
  · exact fun s h p i q j l => (o.test p i q j).mp l s ((w _).mpr h)
  · exact fun _ h _ i _ j => f.joint m ok o ((w _).mpr h) i j
  · intro E l d s h
    have localE := on_section m ord_in (Names.zero m) a (fun _ k => (notMem_empty _ k).elim) l
    obtain ⟨t,k,r⟩ := f.dense m o localE d ((w _).mpr h)
    exact ⟨t,(w _).mp k,r⟩
  exact fun _ h _ i _ j l _ k => f.observe m v h i j l k

end Pool
end
end VerificationMaster.Support
