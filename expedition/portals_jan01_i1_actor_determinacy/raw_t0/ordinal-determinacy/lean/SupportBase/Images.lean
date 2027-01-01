import SupportBase.Collection

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}
variable {t u v w p q r s e h k l M G : Z} {ι : Type}
variable {P Q T Y E J S N : Z}

def Send (D G x y : Z) := ∀ t ∈ D, t ∈ y ↔ ∃ s ∈ x, pair s t ∈ G

theorem send_code : OrdinalDefinition.Code (fun _ G x _ _ t => ∃ s ∈ x, pair s t ∈ G) := by
  intro ι i j k l r
  firstOrder

theorem send_exists (m : ModelsZF D) (g : Local D H G) (x' : Local D H x) (_s : x ⊆ Q)
    (f : IsFunc Q (Cantor D) G) : ∃ y, Local D H y ∧ y ⊆ Cantor D ∧ Send D G x y := by
  obtain ⟨y,b,h⟩ := separate (F := fun _ G x _ _ t => ∃ s ∈ x, pair s t ∈ G) m send_code g x' g g (cantor_mem m)
    (by rintro t _ ⟨_,_,u⟩; exact (pair_mem_prod.mp (f.1 u)).2)
  refine ⟨y,b,?_,h⟩
  intro t k
  obtain ⟨_,_,v⟩ := (h t (m.trans _ b.1 k)).mp k
  exact (pair_mem_prod.mp (f.1 v)).2

theorem send_unique (m : ModelsZF D) (a : y ∈ D) (b : z ∈ D)
    (p : Send D G x y) (q : Send D G x z) : y = z := by
  ext u
  exact ⟨fun h => (q _ (m.trans _ a h)).mpr ((p _ (m.trans _ a h)).mp h),
    fun h => (p _ (m.trans _ b h)).mpr ((q _ (m.trans _ b h)).mp h)⟩

theorem send_back (_m : ModelsZF D) (f : IsFunc Q (Cantor D) G) (g : Injects Q (Cantor D) G)
    (u : x ⊆ Q) (v : z ⊆ Q) (a : Send D G x y) (b : Send D G z y) : x ⊆ z := by
  intro s l
  obtain ⟨t,k,h⟩ := (isFunc_iff.mp f).2.2 _ (u l)
  have d := (mem_powers.mp k).1
  obtain ⟨j,r,e⟩ := (b t d).mp ((a t d).mpr ⟨_,l,h⟩)
  have t' := (isFunc_iff.mp f).2.1
  exact (g.2 _ (u l) _ (v r) ((ev_eq t' h).trans (ev_eq t' e).symm)).symm ▸ r

def sendOp : Operation := fun M X G Y E z =>
  ∃ a ∈ X, ∃ i ∈ M, z = pair a i ∧ ∃ b ∈ Y, Send M G a b ∧ pair b i ∈ E

theorem sends_code : OrdinalDefinition.Code sendOp := by
  intro ι i j k l r
  unfold sendOp Send
  firstOrder

structure Indexing (D H Q K X J : Z) : Prop where
  family : AllLocal D H Q X
  code : Local D H J
  into : ∀ x ∈ X, ∃ i ∈ K, pair x i ∈ J
  image : ∀ x i, pair x i ∈ J → x ∈ X ∧ i ∈ K
  right : ∀ x z i, pair x i ∈ J → pair z i ∈ J → x = z

end Names
end
end VerificationMaster.Support
