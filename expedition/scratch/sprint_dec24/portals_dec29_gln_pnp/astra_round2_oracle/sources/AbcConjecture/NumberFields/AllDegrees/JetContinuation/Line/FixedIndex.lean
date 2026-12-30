import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.WittJets AbcFoundations.JetTheory

namespace FarName

theorem exists_far (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset Name) :
    ∃ i ∉ L, nam p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => nam p m ι l) ⁻¹' (I : Set Name)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (FrameCones.name_inj₂.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem rename_eq_self_of_dependsOn {Γ : Type} {h : Ren} {I J : Finset Name} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : NameSampleSpace → Γ} (hZ : DependsOn Z (J : Set Name)) : variableMap₂ h Z = Z := by
  have symm := (FreshCopies.renaming_iff.1 (NamePerm.renaming_symm hI)).1
  refine funext fun ω => hZ fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end FarName

open FarName in
theorem farName : FarName := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, hiL, hiI⟩ := exists_far p m ι L I
  have hd : Disjoint {nam p m ι i} I := Finset.disjoint_singleton_left.2 hiI
  refine ⟨i, hiL, rename_eq_self_of_dependsOn hI hd (dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd

end AbcNumberFields.DegreeFree.Continued.Line
