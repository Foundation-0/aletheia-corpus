import Goldberg.Collect

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {M N O : Z}

def normAt (B i : Z) := left (ev B i)
def yesTree (B i : Z) := left (right (ev B i))
def noTree (B i : Z) := right (right (ev B i))

structure File (D A F K B : Z) : Prop where
  bound : Bound D K
  base : A ∈ D
  sizes : F ∈ D
  old : B ∈ D
  listed : IsFunc omegaZ (deck D A K) B
  data : ∀ i ∈ omegaZ, Dual (Cantor D) (sequences D K) (ev F i)
    (normAt B i) (yesTree B i) (noTree B i)

theorem gather (m : ModelsZF D) (dc : DC D) (a : A ∈ D) (f : F ∈ D)
    (l : ∀ i ∈ omegaZ, ev F i ⊆ A) (u : ∀ i ∈ omegaZ, ∃ P, RankedCover D (ev F i) P) :
    ∃ K B, File D A F K B := by
  obtain ⟨K,d,v⟩ := uniform_height m f u
  obtain ⟨B,b,g,r⟩ := choices m dc (deck_old m a d.label)
    (dual_pred m (sequences_in m d.label) f) (by
      intro i j
      obtain ⟨P,p,S,s,T,t,z⟩ := v _ j
      exact ⟨_,file_entry (l _ j) p s t z,by rw [left_pair,right_pair,left_pair,right_pair]; exact z⟩)
  exact ⟨K,B,d,a,f,b,g,r⟩

namespace File
variable (book : File D A F K B)
include book

theorem stored (t : i ∈ omegaZ) :
    normAt B i ∈ D ∧ yesTree B i ∈ D ∧ noTree B i ∈ D := by
  have h := value book.listed t
  obtain ⟨p,a,y,e,w⟩ := mem_prod.mp h
  obtain ⟨s,j,u,r,rfl⟩ := mem_prod.mp e
  simp only [normAt,yesTree,noTree,w,left_pair,right_pair]
  exact ⟨(mem_powers.mp a).1,(mem_powers.mp j).1,(mem_powers.mp r).1⟩

theorem entries (t : i ∈ omegaZ) : RealCover D (ev F i) (normAt B i) :=
  ⟨(book.stored t).1,(book.data _ t).1,fun _ e => im_iff.mpr ((book.data _ t).2.1 _ e)⟩

theorem yes (t : i ∈ omegaZ) : Closed D K (yesTree B i) := by
  have a := (book.data _ t).2.2.1
  exact ⟨book.bound.label,book.bound.ord,(book.stored t).2.1,fun {z} j => a.1 z j,a.2⟩

theorem no (t : i ∈ omegaZ) : Closed D K (noTree B i) := by
  have a := (book.data _ t).2.2.2.1
  exact ⟨book.bound.label,book.bound.ord,(book.stored t).2.2,fun {z} j => a.1 z j,a.2⟩

end File

end
end VerificationMaster.Goldberg
