import Erdos1183.TerminalPool
import Erdos1183.TerminalGainSites

/-! Offset pools for single rows, row unions and adaptive triples. -/

namespace Erdos1183.Terminal.Run
open Finset
open scoped Classical
noncomputable section

variable {γ : Type*} {K : ℤ → γ} {M f H a c l : ℕ}
variable {P Q : Finset ℤ} {S T I : Finset ℕ} {B : Finset γ}
variable {v : RunRow} {j t : ℕ}

def Covered (P : Finset ℤ) (j : ℕ) (S : Finset ℕ) : Prop :=
  ∀ y ∈ S, (y:ℤ)-j ∈ P

theorem Covered.keys (h : Covered P j S) (K : ℤ → γ) :
    (S.image fun y : ℕ => K y) ⊆ offsetKeys K P j := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,h y hy,by congr 1;omega⟩

theorem Covered.mono (h : Covered P j S) (hP : P ⊆ Q) (hT : T ⊆ S) :
    Covered Q j T := fun y hy => hP (h y (hT hy))

theorem Covered.union (h : Covered P j S) (h' : Covered Q j T) :
    Covered (P ∪ Q) j (S ∪ T) := by
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · exact mem_union_left _ (h _ hy)
  exact mem_union_right _ (h' _ hy)

def offsets (v : RunRow) :=
  (range (v.gaps+1)).image fun i => ((v.base+i*v.step:ℕ):ℤ)

theorem offsets_card (v : RunRow) : (offsets v).card ≤ v.gaps+1 :=
  card_image_le.trans_eq (card_range _)

theorem covered_row (v : RunRow) (j : ℕ) : Covered (offsets v) j (v.sites j) := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := RunRow.mem_sites.mp hy
  exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),by omega⟩

def shifts (I : Finset ℕ) : Finset ℤ :=
  insert 0 (I.image (fun x : ℕ => (x:ℤ)) ∪ I.image (fun x : ℕ => -(x:ℤ)))

def tripOffsets (v : RunRow) (I : Finset ℕ) :=
  (offsets v ×ˢ shifts I).image fun p => p.1+p.2

theorem tripOffsets_card (v : RunRow) (I : Finset ℕ) :
    (tripOffsets v I).card ≤ (v.gaps+1)*(2*I.card+1) := by
  have hs : (shifts I).card ≤ 2*I.card+1 := by
    unfold shifts
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  exact card_image_le.trans ((card_product ..).le.trans (Nat.mul_le_mul (offsets_card _) hs))

theorem covered_trip (v : RunRow) (ht : t ∈ I) (hj : t ≤ j) :
    Covered (tripOffsets v I) j (trip v j t) := by
  have h {y r : ℕ} (hy : y ∈ v.sites r) (hr : (r:ℤ)-j ∈ shifts I) :
      (y:ℤ)-j ∈ tripOffsets v I :=
    mem_image.mpr ⟨(_, _),mem_product.mpr ⟨covered_row v r _ hy,hr⟩,by dsimp;omega⟩
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · rcases mem_union.mp hy with hy|hy
    · apply h hy
      rw [show ((j-t:ℕ):ℤ)-j = -(t:ℤ) by omega]
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨_,ht,rfl⟩))
    exact h hy (by rw [sub_self]; exact mem_insert_self _ _)
  apply h hy
  rw [show ((j+t:ℕ):ℤ)-j = (t:ℤ) by omega]
  exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨_,ht,rfl⟩))

end
end Erdos1183.Terminal.Run
