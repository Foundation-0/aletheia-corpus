import SupportBase.Presentation
import Coding.Parameters
import SmallRange.RealTuple

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Pool
open Names OrdinalDefinition SmallRange.Prefix
variable {P Q T Y E J S N R t u v w p q r s e h k l M G a b c d n : Z} {ι : Type}

theorem Inner_family (ad : AD D) (t : Theta D K) (z : Inner D H A) :
    ∃ Q P B, Family D H K Q P B := by
  have m := z.m
  obtain ⟨Q,w⟩ := packets m H
  obtain ⟨G,h,g,f,j⟩ := tuple_injection m w.1.1 (fun s => (w.2 s).mp)
  have localG := inferOp m tuple_code (Names.omega m) (Names.reals m) w.1 w.1 h g
  obtain ⟨X,J,r⟩ := z.indexing ad t w.1 localG f j
  exact ⟨_,assemble m t w r⟩

theorem packed (m : ModelsZF D) (ad : AD D) (t : Theta D K) (b : X ∈ D)
    (s : X ⊆ K) :
    ∃ A ∈ D, A ⊆ K ∧ X ∈ sectionL D ∅ A ∧ ∃ P R T B p,
      GroundOrder (sectionL D ∅ A) P R ∧ Forcing.IsTop P R p ∧
      T ∈ sectionL D ∅ A ∧ B ∈ D ∧ Tickets D (sectionL D ∅ A) P R T B := by
  have z := Names.inner m b t s
  obtain ⟨Q,P,B,f⟩ := Inner_family ad t z
  obtain ⟨R,o⟩ := f.order m
  obtain ⟨T,l⟩ := f.bits m
  have sr : R ⊆ prod K K := by
    intro y h
    obtain ⟨_,v,_,w,rfl⟩ := mem_prod.mp (o.domain h)
    exact pair_mem_prod.mpr ⟨f.subset v,f.subset w⟩
  have st : T ⊆ prod (prod K K) K := by
    intro y h
    obtain ⟨u,v,_,w,rfl⟩ := mem_prod.mp (l.domain h)
    obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp v
    have e := Coding.infinite m t
    exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨e a,e b⟩,f.subset w⟩
  obtain ⟨A,a,r,k,c,u,v,w⟩ := Coding.parcel m t b f.conditions.1 o.known.1 l.known.1 s f.subset sr st
  have ke := z.atom (z.ord _ t.1 t.2.1)
  have xp := Names.Local.pair m (z.atom z.a) f.conditions
  have d := inferOp m Coding.pack_code ke xp o.known l.known a k
  obtain ⟨p,y⟩ := f.top m o
  exact ⟨_,a,r,c,P,R,T,B,p,o.ground u v,y,w,f.read.1,f.tickets m t.2.1 o l d⟩

end Pool
end
end VerificationMaster.Support
