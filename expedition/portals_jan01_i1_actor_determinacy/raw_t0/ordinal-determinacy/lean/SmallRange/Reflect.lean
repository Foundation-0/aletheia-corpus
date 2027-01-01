import SmallRange.Countable
import SmallRange.Preserve

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- Prepare the collapse for arbitrary D. The collapse map preserves the relative hierarchy. -/

open Construct
variable {π : Z → Z}

theorem empty_map (w : ModelsZF W) (e : Limit.Map W D π) : π ∅ = ∅ := by
  have c : Expressible (fun _ (v : Fin 1 → Z) => ∀ x ∈ v 0, ¬x = x) := by firstOrder
  have a : ∀ x ∈ π ∅, ¬x = x :=
    (c.transfer e.elem e.left e.right ![∅] (by intro i; fin_cases i; exact w.empty)).mp
      (fun _ h => (notMem_empty _ h).elim)
  exact ZFSet.ext fun x => ⟨fun b => (a x b rfl).elim, fun b => (notMem_empty _ b).elim⟩

theorem cantor_map (w : ModelsZF W) (e : Limit.Map W D π) :
    π (Cantor W) = Cantor D := by
  have c : Expressible (fun M (v : Fin 2 → Z) =>
      ∀ x ∈ M, x ∈ v 0 ↔ ∀ z ∈ x, z ∈ v 1) := by firstOrder
  have a : ∀ x ∈ D, x ∈ π (Cantor W) ↔ ∀ z ∈ x, z ∈ π omegaZ :=
    (c.transfer e.elem e.left e.right ![Cantor W,omegaZ]
      (by intro i; fin_cases i; exact cantor_mem w; exact w.omega_mem)).mp
      (fun _ h => ⟨fun b _ r => (mem_powers.mp b).2 r,
        fun q => mem_powers.mpr ⟨h,fun _ => q _⟩⟩)
  rw [e.fix] at a
  ext x
  rw [show Cantor D = powers D omegaZ from rfl,mem_powers]
  constructor
  · intro b
    have u := e.right _ (e.elem.maps (cantor_mem w)) b
    exact ⟨u,fun _ => (a _ u).mp b _⟩
  exact fun b => (a _ b.1).mpr (fun _ i => b.2 i)

theorem old_map (w : ModelsZF W) (e : Limit.Map W D π)
    (a : A ∈ W) (xw : x ∈ W) : x ∈ L W A ↔ π x ∈ L D (π A) := by
  have r : RelL W ∅ A x ↔ RelL D (π ∅) (π A) (π x) :=
    (rel_code (0 : Fin 3) 1 2).transfer e.elem e.left e.right ![∅,A,x]
      (by intro i; fin_cases i; exact w.empty; exact a; exact xw)
  rw [empty_map w e] at r
  exact ⟨fun b => mem_sep.mpr ⟨e.elem.maps xw,r.mp (mem_sep.mp b).2⟩,
    fun b => mem_sep.mpr ⟨xw,r.mpr (mem_sep.mp b).2⟩⟩

theorem descend_closed (w : ModelsZF W) (e : Limit.Map W D π)
    (closed : D = sectionL D (Cantor D) ∅) : W = sectionL W (Cantor W) ∅ := by
  have r : Built W (Cantor W) ∅ ↔ Built D (π (Cantor W)) (π ∅) :=
    (built_code (0 : Fin 2) 1).transfer e.elem e.left e.right ![Cantor W,∅]
      (by intro i; fin_cases i; exact cantor_mem w; exact w.empty)
  rw [empty_map w e,cantor_map w e] at r
  have h := r.mpr (fun x i => (mem_sep.mp
    (show x ∈ sectionL D (Cantor D) ∅ from closed ▸ i)).2)
  ext x
  exact ⟨fun u => mem_sep.mpr ⟨u,h _ u⟩,fun u => (mem_sep.mp u).1⟩

end
end VerificationMaster.SmallRange.Prefix
