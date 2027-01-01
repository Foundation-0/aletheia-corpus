import SupportBase.OrdinalIndex
import SmallRange.Tickets

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Pool
open Names OrdinalDefinition SmallRange.Prefix
variable {P Q T Y E J S N R t u v w p q r s e h k l M G a b c d n : Z} {ι : Type}

def packetOp : Operation := fun _ ω C _ _ s => ∃ n ∈ ω, IsFunc n C s

theorem packet_code : OrdinalDefinition.Code packetOp := by
  intro ι i j k l r
  unfold packetOp
  firstOrder

def Packets (D H Q : Z) := Local D H Q ∧ ∀ s, s ∈ Q ↔ Tuple D s

theorem packets (m : ModelsZF D) (H : Z) : ∃ Q, Packets D H Q := by
  have o := Names.omega (H := H) m
  have c := Names.reals (H := H) m
  obtain ⟨Q,w,v⟩ := separate m packet_code o c o o (m.power _ (m.product o.1 c.1)) (by
    rintro s hs ⟨n,hn,f⟩
    refine mem_powers.mpr ⟨hs,?_⟩
    intro t l
    obtain ⟨i,k,x,b,rfl⟩ := mem_prod.mp (f.1 l)
    exact pair_mem_prod.mpr ⟨(show omegaZ.IsOrdinal from
      isOrdinal_toZFSet _).isTransitive _ hn k,b⟩)
  refine ⟨Q,w,?_⟩
  intro s
  exact ⟨fun p => ⟨m.trans _ w.1 p,(v s (m.trans _ w.1 p)).mp p⟩,
    fun p => (v s p.1).mpr p.2⟩

def Up (Q C : Z) :=
  (∃ x ∈ Q, x ∈ C) ∧ ∀ s ∈ C, ∀ t ∈ Q, s ⊆ t → t ∈ C

def condOp : Operation := fun _ X J Q _ p => ∃ C ∈ X, Up Q C ∧ pair C p ∈ J

def useOp : Operation := fun _ X J K _ z =>
  ∃ C ∈ X, ∃ p ∈ K, ∃ s ∈ C, z = pair p s ∧ pair C p ∈ J

theorem cond_code : OrdinalDefinition.Code condOp := by
  intro ι i j k l r
  unfold condOp Up
  firstOrder

theorem use_code : OrdinalDefinition.Code useOp := by
  intro ι i j k l r
  unfold useOp
  firstOrder

structure Family (D H K Q P B : Z) : Prop where
  packets : Packets D H Q
  conditions : Local D H P
  subset : P ⊆ K
  read : Local D H B
  starts : ∀ p ∈ P, ∃ s ∈ Q, pair p s ∈ B
  extend : ∀ p ∈ P, ∀ s ∈ Q, pair p s ∈ B → ∀ t ∈ Q, s ⊆ t → pair p t ∈ B
  contains : ∀ x, Local D H x → x ⊆ Q → Up Q x →
    ∃ p ∈ P, ∀ s ∈ Q, pair p s ∈ B ↔ s ∈ x

theorem assemble (m : ModelsZF D) (t : Theta D K) (q : Packets D H Q)
    (f : Indexing D H Q K X J) : ∃ P B, Family D H K Q P B := by
  have x := f.family.1
  have v : Local D H K := Names.atom t.1 (.inl t.2.1)
  obtain ⟨P,hp,p⟩ := separate m cond_code x f.code q.1 q.1 t.1
    (by rintro y _ ⟨_,_,_,k⟩; exact (f.image _ y k).2)
  have sp : P ⊆ K := by
    intro i k
    obtain ⟨_,_,_,u⟩ := (p _ (m.trans _ hp.1 k)).mp k
    exact (f.image _ _ u).2
  obtain ⟨B,hb,b⟩ := separate m use_code x f.code v x (m.product t.1 q.1.1)
    (by rintro y _ ⟨_,w,_,k,_,a,rfl,_⟩; exact pair_mem_prod.mpr ⟨k,((f.family.2 _).mp w).1 a⟩)
  have read (C i : Z) (a : pair C i ∈ J) (s : Z) (l : s ∈ Q) :
      pair i s ∈ B ↔ s ∈ C := by
    obtain ⟨r,k⟩ := f.image _ _ a
    rw [b _ (m.ordered (m.trans _ t.1 k) (m.trans _ q.1.1 l))]
    constructor
    · rintro ⟨Y,_,_,_,_,u,z,g⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp z
      exact f.right Y C _ g a ▸ u
    exact fun w => ⟨_,r,_,k,_,w,rfl,a⟩
  refine ⟨P,B,q,hp,sp,hb,?_,?_,?_⟩
  · intro i k
    obtain ⟨_,_,⟨⟨s,l,w⟩,_⟩,r⟩ := (p _ (m.trans _ hp.1 k)).mp k
    exact ⟨_,l,(read _ _ r s l).mpr w⟩
  · intro i k s l a t u h
    obtain ⟨_,_,⟨_,w⟩,r⟩ := (p _ (m.trans _ hp.1 k)).mp k
    exact (read _ _ r _ u).mpr (w _ ((read _ _ r _ l).mp a) t u h)
  intro y hy s w
  have l := (f.family.2 y).mpr ⟨s,hy⟩
  obtain ⟨i,k,r⟩ := f.into y l
  exact ⟨_,(p _ (m.trans _ t.1 k)).mpr ⟨_,l,w,r⟩,read y i r⟩

end Pool
end
end VerificationMaster.Support
