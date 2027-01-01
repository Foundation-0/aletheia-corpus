import Goldberg.FirstSup

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

theorem firstSup_below (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K) :
    firstSup D K ∈ K := by
  apply CutRanks.image_lt m t (firstSup_ord m dc ad t)
  intro nz
  obtain ⟨F,e,_⟩ := hereditary_truth m dc ad
  have c := firstSup_old m t.1
  have u := e.covers.1
  have h := resultAt_fn m c
  have b : ∅ ∈ firstSup D K := by
    rcases isOrdinal_empty.mem_trichotomous (firstSup_ord m dc ad t) with v|v|v
    · exact v
    · obtain ⟨_,i⟩ := nz
      exact (notMem_empty _ (v.symm ▸ i)).elim
    exact (notMem_empty _ v).elim
  have z := m.empty
  apply image_fn m (m.power _ m.omega_mem) (f := fun r =>
    if resultAt D (firstSup D K) (ev F r) ∈ firstSup D K then
      resultAt D (firstSup D K) (ev F r) else ∅)
  · generalize resultAt D (firstSup D K) = f at h ⊢
    unfold Fn
    model
  · intro r _
    split
    · assumption
    exact b
  intro y i
  obtain ⟨_,j,k⟩ := resultAt_onto m dc i
  obtain ⟨_,g,r⟩ := im_iff.mp (e.covers.2.2 j)
  exact ⟨_,g,by simp only [r,k,ite_eq_left i]⟩

def Earliest (φ : Form (Fin 2)) (X z T : Z) :=
  entryAt φ X z (strata X T) ∧ ∀ i ∈ T, ¬entryAt φ X z (strata X i)

theorem common_bound (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K) :
    ∃ L ∈ K, L.IsOrdinal ∧ ∀ x, x ∈ L ↔
      ∃ (φ : Form (Fin 2)), ∃ z ∈ Cantor D, ∃ T ∈ D, T.IsOrdinal ∧
        Earliest φ (Cantor D) z T ∧ (x ∈ T ∨ x = T) := by
  refine ⟨_,firstSup_below m dc ad t,firstSup_ord m dc ad t,fun x => ?_⟩
  rw [firstSup_mem m dc ad t]
  constructor
  · rintro ⟨ψ,z,M,a,T,I,H,o,j⟩
    rw [o.index] at j
    exact ⟨ψ,z,o.input,T,m.trans _ a (o.display o.top),o.ord.mem o.top,o.first,
      (mem_insert_iff.mp j).symm⟩
  rintro ⟨ψ,z,b,T,h,r,⟨u,v⟩,j⟩
  obtain ⟨_,a,_,o⟩ := origin_old m (m.power _ m.omega_mem) b h r u v
  exact ⟨_,_,_,a,_,_,_,o,mem_insert_iff.mpr j.symm⟩
end
end VerificationMaster.Goldberg
