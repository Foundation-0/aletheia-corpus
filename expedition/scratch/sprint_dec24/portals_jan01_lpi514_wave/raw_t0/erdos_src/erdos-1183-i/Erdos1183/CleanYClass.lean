import Erdos1183.CleanBank

/-!
Canonical compression of a row partition onto just its occupied
classes. No nonempty global palette is required.
-/
namespace Erdos1183.Near.Remote
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {D ι : Type*} [DecidableEq D] [DecidableEq ι]
    {slots : Fin s → Finset ι} {key : Fin s → D}

abbrev Used (key : Fin s → D) := ↥(univ.image key)

def label (key : Fin s → D) (i : Fin s) : Fin (Fintype.card (Used key)) :=
  Fintype.equivFin _ ⟨key i,mem_image_of_mem _ (mem_univ i)⟩

theorem label_eq (key : Fin s → D) {i j : Fin s} :
    label key i = label key j ↔ key i = key j := by
  rw [label,label,(Fintype.equivFin _).injective.eq_iff]
  exact Subtype.ext_iff

theorem label_onto (key : Fin s → D) : Function.Surjective (label key) := by
  intro z
  let u := (Fintype.equivFin (Used key)).symm z
  obtain ⟨i,_,hi⟩ := mem_image.mp u.property
  refine ⟨i,?_⟩
  exact (congrArg (Fintype.equivFin (Used key)) (Subtype.ext hi :
    (⟨key i,mem_image_of_mem _ (mem_univ _)⟩ : Used key) = u)).trans
    ((Fintype.equivFin _).apply_symm_apply _)

theorem label_double (h : Double key) : Double (label key) := by
  intro z
  obtain ⟨i,rfl⟩ := label_onto key z
  simpa only [bucket,label_eq] using h (key i)

omit [DecidableEq ι] in
theorem label_projects (h : Projects key slots) : Projects (label key) slots :=
  fun i j he => h i j (mt (label_eq key).mpr he)

theorem grouped_all (key : Fin s → D) (slots : Fin s → Finset ι) [Fintype D] :
    univ.biUnion (grouped key slots) = univ.biUnion slots := by
  ext z
  constructor
  · intro hz
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hk
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  intro hz
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨key i,mem_univ _,in_group key slots _ hi⟩

end
end Erdos1183.Near.Remote
