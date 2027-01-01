import SupportBase.Conditions

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Pool
open Names OrdinalDefinition SmallRange.Prefix
variable {P Q T Y E J S N R t u v w p q r s e h k l M G a b c d n : Z} {ι : Type}

def leOp : Operation := fun _ P Q B _ z => ∃ p ∈ P, ∃ q ∈ P,
  z = pair p q ∧ ∀ s ∈ Q, pair p s ∈ B → pair q s ∈ B

def Bit (D k n s : Z) := ∃ y ∈ D, pair k y ∈ s ∧ n ∈ y

def bitOp : Operation := fun M P Q B W z => ∃ k ∈ W, ∃ n ∈ W, ∃ p ∈ P,
  ∃ u ∈ M, u = pair k n ∧ z = pair u p ∧ ∀ s ∈ Q, pair p s ∈ B → Bit M k n s

theorem le_code : OrdinalDefinition.Code leOp := by
  intro ι i j k l r
  unfold leOp
  firstOrder

theorem bit_code : OrdinalDefinition.Code bitOp := by
  intro ι i j k l r
  unfold bitOp Bit
  firstOrder

structure Order (D H Q P R B : Z) : Prop where
  known : Local D H R
  domain : R ⊆ prod P P
  test : ∀ p ∈ P, ∀ q ∈ P,
    relates R p q ↔ ∀ s ∈ Q, pair p s ∈ B → pair q s ∈ B

structure Bits (D H Q P T B : Z) : Prop where
  known : Local D H T
  domain : T ⊆ prod (prod omegaZ omegaZ) P
  test : ∀ k ∈ omegaZ, ∀ n ∈ omegaZ, ∀ p ∈ P,
    pair (pair k n) p ∈ T ↔ ∀ s ∈ Q, pair p s ∈ B → Bit D k n s

theorem Family.order (f : Family D H K Q P B) (m : ModelsZF D) :
    ∃ R, Order D H Q P R B := by
  have p := f.conditions
  have x := m.product p.1 p.1
  have s (y) (_ : y ∈ D) (v : leOp D P Q B P y) : y ∈ prod P P := by
    obtain ⟨_,a,_,b,rfl,_⟩ := v
    exact pair_mem_prod.mpr ⟨a,b⟩
  obtain ⟨R,u,k⟩ := separate m le_code p f.packets.1 f.read p x s
  refine ⟨_,u,fun _ h => s _ (m.trans _ u.1 h) ((k _ (m.trans _ u.1 h)).mp h),?_⟩
  intro i a j b
  rw [relates,k _ (m.ordered (m.trans _ p.1 a) (m.trans _ p.1 b))]
  constructor
  · rintro ⟨_,_,_,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact h
  exact fun h => ⟨_,a,_,b,rfl,h⟩

theorem Family.bits (f : Family D H K Q P B) (m : ModelsZF D) :
    ∃ T, Bits D H Q P T B := by
  have p := f.conditions
  have x := m.product (m.product m.omega_mem m.omega_mem) p.1
  have s (y) (_ : y ∈ D) (v : bitOp D P Q B omegaZ y) :
      y ∈ prod (prod omegaZ omegaZ) P := by
    obtain ⟨_,a,_,b,_,c,_,_,rfl,rfl,_⟩ := v
    exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,c⟩
  obtain ⟨T,u,k⟩ := separate m bit_code p f.packets.1 f.read (Names.omega m) x s
  refine ⟨_,u,fun _ h => s _ (m.trans _ u.1 h) ((k _ (m.trans _ u.1 h)).mp h),?_⟩
  intro i a j b v w
  have t := m.ordered (m.trans _ m.omega_mem a) (m.trans _ m.omega_mem b)
  rw [k _ (m.ordered t (m.trans _ p.1 w))]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,rfl,e,h⟩
    simp only [pair_inj] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    exact h
  exact fun h => ⟨_,a,_,b,_,w,_,t,rfl,rfl,h⟩

theorem Order.ground (o : Order D H Q P R B) (p : P ∈ M) (q : R ∈ M) : GroundOrder M P R := by
  refine ⟨p,q,o.domain,fun _ k => (o.test _ k _ k).mpr fun _ _ a => a,?_⟩
  intro i j k h l
  obtain ⟨a,b⟩ := pair_mem_prod.mp (o.domain h)
  have c := (pair_mem_prod.mp (o.domain l)).2
  exact (o.test _ a _ c).mpr fun s u v =>
    (o.test _ b _ c).mp l s u ((o.test _ a _ b).mp h s u v)

end Pool
end
end VerificationMaster.Support
