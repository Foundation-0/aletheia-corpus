import Goldberg.AllKeys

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

def firstSup (D K : Z) := K.sep (appears D (Cantor D))

theorem firstSup_old (m : ModelsZF D) (a : K ∈ D) : firstSup D K ∈ D := by
  apply Rel.sep m a
  exact (Tm.const (m.power _ m.omega_mem)).subst
    (P := fun v x => appears D x (v ())) (appears_rel m none (some ()))

theorem firstSup_mem (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K) :
    x ∈ firstSup D K ↔
      ∃ (φ : Form (Fin 2)) (z : Z), ∃ M ∈ D, ∃ T I H, Origin φ M (Cantor D) z T I H ∧ x ∈ I := by
  rw [firstSup,mem_sep,appears_iff m]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,_,_,b,_,_,_,o,j⟩
  have u := o.below m dc ad b t
  rw [o.index] at j
  exact (mem_insert_iff.mp j).elim (fun e => e.symm ▸ u) (fun e => t.2.1.mem_trans e u)

theorem firstSup_ord (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K) :
    (firstSup D K).IsOrdinal := by
  constructor
  · intro x i y j
    obtain ⟨_,_,_,b,_,_,_,o,h⟩ := (firstSup_mem m dc ad t).mp i
    exact (firstSup_mem m dc ad t).mpr ⟨_,_,_,b,_,_,_,o,o.ord.mem_trans j h⟩
  exact fun a b c => t.2.1.mem_trans' a b (mem_sep.mp c).1

def resultAt (D A r : Z) := ⋃₀ (A.sep (keyed D (Cantor D) r))

theorem resultAt_fn (m : ModelsZF D) (a : A ∈ D) : Fn D (resultAt D A) := by
  unfold Fn resultAt
  apply Tm.union m
  apply Tm.sep m (Tm.const a)
  apply (Tm.const (m.power _ m.omega_mem)).subst
    (P := fun v x => keyed D x (v (some ())) (v none))
  exact keyed_rel m _ _ _

theorem resultAt_onto (m : ModelsZF D) (dc : DC D) (i : y ∈ firstSup D K) :
    ∃ r ∈ hereditary D, resultAt D (firstSup D K) r = y := by
  obtain ⟨_,_,_,a,_,_,_,o,j⟩ := (appears_iff m).mp (mem_sep.mp i).2
  obtain ⟨r,k,e⟩ := o.full_key m dc a (o.display j)
  have w : (firstSup D K).sep (keyed D (Cantor D) r) = ({y} : Z) := by
    ext x
    simp only [mem_sep,e,mem_singleton]
    exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ i,h⟩⟩
  exact ⟨_,k,by rw [resultAt,w,sUnion_singleton]⟩
end
end VerificationMaster.Goldberg
