import Coding.Plays
import Coding.Pairing
import Coding.Inner

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000


open OrdinalDefinition
variable {T o u v w k d e : Z} {ι : Type}

def tupleOp : Operation := fun _ X P _ _ B => B = pair X P

theorem tuple_code : OrdinalDefinition.Code tupleOp := by
  intro ι i j k l p
  firstOrder

theorem tuple_only (D X P : Z) : OrdinalDefinition.only tupleOp D X P X P (pair X P) :=
  ⟨rfl,fun _ _ e => e⟩

def Signal (D F i j z : Z) := ∃ q ∈ D, q = pair i j ∧ pair q z ∈ F

def Payload (D K F X P R T o u v w i j : Z) :=
  (i = o ∧ j ∈ X) ∨ (i = u ∧ j ∈ P) ∨
  (i = v ∧ ∃ q ∈ R, pair q j ∈ F) ∨
  (i = w ∧ ∃ a ∈ K, ∃ b ∈ K, Signal D F a b j ∧
    ∃ p ∈ D, pair p a ∈ F ∧ pair p b ∈ T)

def Slot (D K F X P R T o u v w z : Z) :=
  ∃ i ∈ K, ∃ j ∈ K, Signal D F i j z ∧ Payload D K F X P R T o u v w i j

def PackedSet (D K F X P R T A : Z) :=
  A ⊆ K ∧ ∀ z ∈ K, z ∈ A ↔ Slot D K F X P R T (natZ 0) (natZ 1) (natZ 2) (natZ 3) z

def packOp : Operation := fun D K B R T A =>
  ∃ F ∈ D, pairOp D K K K K F ∧ ∃ X ∈ D, ∃ P ∈ D, B = pair X P ∧
    ∃ o ∈ K, ∃ u ∈ K, ∃ v ∈ K, ∃ w ∈ K, AtZero o ∧ Succ o u ∧ Succ u v ∧ Succ v w ∧
      (∀ z ∈ A, z ∈ K) ∧ ∀ z ∈ K, z ∈ A ↔ Slot D K F X P R T o u v w z

theorem pack_code : OrdinalDefinition.Code packOp := by
  intro ι k b r t a
  unfold packOp
  apply Expressible.bound
  apply Expressible.conj
  · apply pair_code
  firstOrder

theorem pack_iff (m : ModelsZF D) (t : Theta D K) (f : pairOp D K K K K F)
    (hf : F ∈ D) (hx : X ∈ D) (hp : P ∈ D) :
    packOp D K (pair X P) R T A ↔ PackedSet D K F X P R T A := by
  constructor
  · rintro ⟨G,_,g,Y,_,Q,_,eq,o,_,u,_,v,_,w,_,e,r,s,d,b,c⟩
    obtain rfl := pair_unique m t (fun _ h => h) g f
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain rfl := at_zero.mp e
    obtain rfl := (succ_iff 0 _).mp r
    obtain rfl := (succ_iff 1 _).mp s
    obtain rfl := (succ_iff 2 _).mp d
    exact ⟨fun _ h => b _ h,c⟩
  rintro ⟨b,c⟩
  have p (n : ℕ) := infinite m t (natZ_in_omega n)
  exact ⟨_,hf,f,_,hx,_,hp,rfl,_,p 0,_,p 1,_,p 2,_,p 3,at_zero.mpr rfl,
    (succ_iff 0 _).mpr rfl,(succ_iff 1 _).mpr rfl,(succ_iff 2 _).mpr rfl,fun _ h => b h,c⟩

theorem packed_set (m : ModelsZF D) (k : K ∈ D) (f : F ∈ D)
    (hx : X ∈ D) (hp : P ∈ D) (hr : R ∈ D) (ht : T ∈ D) :
    ∃ A ∈ D, PackedSet D K F X P R T A := by
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  have c := natZ_mem m 2
  have d := natZ_mem m 3
  let S := Slot D K F X P R T (natZ 0) (natZ 1) (natZ 2) (natZ 3)
  have h : K.sep S ∈ D := by
    apply Rel.sep m k
    unfold S Slot Payload Signal
    model
  exact ⟨_,h,sep_subset,fun _ e => mem_sep.trans (and_iff_right e)⟩

end
end VerificationMaster.Coding
