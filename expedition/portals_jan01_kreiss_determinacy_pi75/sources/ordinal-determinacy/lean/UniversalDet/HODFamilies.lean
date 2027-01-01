import UniversalDet.HODTrace

/-! Meets and diagonal intersections computed with the HOD universe.
The graph is in HOD. No choice of a sequence of witnessing clubs in
HOD is required. -/
namespace UniversalDet.HOD
noncomputable section
open ZFSet OrdinalDefinition Construction Omega
variable {W D F I : Z} {κ μ : Ord}

theorem restrict {x : Z} (h : F ∈ HOD W) (i : Z) :
    (∀ S ∈ HOD W, pair i S ∈ F → x ∈ S) ↔ (∀ S ∈ W, pair i S ∈ F → x ∈ S) := by
  exact ⟨fun p _ _ e => p _ (snd_in (trans W) (trans W _ h e)) e,
    fun p _ k => p _ (od k).1⟩

theorem meet_eq (κ : Ord) (I : Z) (hf : F ∈ HOD W) :
    meet (HOD W) κ I F = meet W κ I F := by
  ext x
  simp only [meet,mem_sep,restrict hf]

theorem diagonal_eq (κ : Ord) (I : Z) (hf : F ∈ HOD W) :
    Omega.diagonal (HOD W) κ I F = Omega.diagonal W κ I F := by
  ext x
  simp only [Omega.diagonal,mem_sep,restrict hf]

theorem meet_od (m : ModelsZF W) (b : Big W κ) (lt : μ < κ)
    (hf : F ∈ HOD W) : OD W (meet W κ μ.toZFSet F) := by
  have a := ordinal b.card.1 (isOrdinal_toZFSet _)
  have i := ordinal (b.low m lt) (isOrdinal_toZFSet _)
  apply write (F := fun M K I G _ x =>
    x ∈ K ∧ ∀ j ∈ I, ∀ S ∈ M, pair j S ∈ G → x ∈ S) m _ a i (od hf) a
    (meet_mem m b i.1 (od hf).1)
  · exact fun _ _ => mem_sep
  intro ι u v g l r
  firstOrder

theorem diag_od (m : ModelsZF W) (b : Big W κ)
    (hf : F ∈ HOD W) : OD W (Omega.diagonal W κ κ.toZFSet F) := by
  have a := ordinal b.card.1 (isOrdinal_toZFSet _)
  apply write (F := fun M K I G _ x =>
    x ∈ K ∧ ∀ j ∈ x, j ∈ I → ∀ S ∈ M, pair j S ∈ G → x ∈ S) m _ a a (od hf) a
    (diagonal_mem m b b.card.1 (od hf).1)
  · exact fun _ _ => mem_sep
  intro ι u v g l r
  firstOrder

theorem complete (w : Witness D W) (b : Big W κ) (lt : μ < κ)
    (hf : F ∈ HOD W) (fn : IsFunc μ.toZFSet (measure W κ) F) :
    meet (HOD W) κ μ.toZFSet F ∈ measure W κ := by
  rw [meet_eq _ _ hf,mem_measure w b]
  have m := w.world.1
  exact ⟨sep_subset,of_subset m.1 b sep_subset (meet_od m.1 b lt hf),
    (family w b (b.low m.1 lt) hf fn).complete m b lt⟩

theorem diag (w : Witness D W) (b : Big W κ)
    (hf : F ∈ HOD W) (fn : IsFunc κ.toZFSet (measure W κ) F) :
    Omega.diagonal (HOD W) κ κ.toZFSet F ∈ measure W κ := by
  rw [diagonal_eq _ _ hf,mem_measure w b]
  have m := w.world.1
  exact ⟨sep_subset,of_subset m.1 b sep_subset (diag_od m.1 b hf),
    (family w b b.card.1 hf fn).diagonal m b⟩

end
end UniversalDet.HOD
