module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.IntegerGradings
public import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.SectionCount
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.TripodContact
open FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (G : IntGrading M)

theorem apply_mem_of_ge {f : M.toPP.defEnd} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i, im (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ el (G.ge i)) : f.1 w ∈ el S :=
  (G.mapEnd_ge f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem apply_mem_of_lt {f : M.toPP.defEnd} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i, im (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ el (G.lt i)) : f.1 w ∈ el S :=
  (G.mapEnd_lt f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem im_zero_le (S : M.Sub Unit) : im (0 : M.toPP.defEnd) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem im_le_ge {i l : ℤ} (h : i ≤ l) : im (G.π l) ≤ G.ge i := le_iSup₂ (f := fun l (_ : l ≥ i) => im (G.π l)) l h
theorem im_le_lt {i l : ℤ} (h : l < i) : im (G.π l) ≤ G.lt i := le_iSup₂ (f := fun l (_ : l < i) => im (G.π l)) l h

theorem π_mem_ge (i : ℤ) (w : M.W) : (G.π i).1 w ∈ el (G.ge i) := im_le_ge G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem π_mem_of_ge {i : ℤ} {w : M.W} (hw : w ∈ el (G.ge (i + 1))) (S : M.Sub Unit) : (G.π i).1 w ∈ el S :=
  apply_mem_of_ge G (fun l hl => by rw [G.orth i l (by omega)]; exact im_zero_le S) hw

theorem π_mem_of_between {i : ℤ} {S : M.Sub Unit} (h₁ : G.lt i ≤ S) (h₂ : S ≤ G.lt (i + 1)) {w : M.W}
    (hw : w ∈ el S) : (G.π i).1 w ∈ el S := by
  have : (1 - G.π i).1 w ∈ el S := apply_mem_of_lt G (fun l hl => by
    rcases eq_or_ne i l with rfl | hne
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact im_zero_le S
    · rw [sub_mul, one_mul, G.orth i l hne, sub_zero]; exact (im_le_lt G (by omega)).trans h₁) (elements_le_elements h₂ hw)
  simpa using sub_mem hw this

theorem sum_π_mul (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.orth i l h

theorem sub_sum_π_mem (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ el (G.ge T ⊔ G.lt (-T)) := by
  have : (fun _ => w) ∈ (G.ge T ⊔ G.lt T).1 := by rw [(G.isCompl T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, h⟩ := PP.Sub.mem_sup.1 this
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (apply_mem_of_ge G (fun l hl => ?_) (mem_iff_apply_mem_elements.1 hu))
    (apply_mem_of_lt G (fun l hl => ?_) (mem_iff_apply_mem_elements.1 hv))
  · rw [sub_mul, one_mul, sum_π_mul, ite_eq_right (by simp; omega), sub_zero]
    exact (im_le_ge G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sum_π_mul]
    split_ifs with h
    · rw [sub_self]; exact im_zero_le _
    · rw [sub_zero]
      exact (im_le_lt G (by simp at h; omega)).trans le_sup_right

def Bad (Lo : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.ge T ⊔ G.lt (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.ge i ⊓ Lo i

variable {Lo : ℤ → M.Sub Unit} {T : ℤ}

theorem mem_Bad {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ el (Lo i)) : w ∈ el (Bad G Lo T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ el (Bad G Lo T) := elements_le_elements le_sup_left (sub_sum_π_mem G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ el (Bad G Lo T) := sum_mem fun i hi =>
    elements_le_elements ((Finset.le_sup (f := fun i => G.ge i ⊓ Lo i) hi).trans le_sup_right) ⟨π_mem_ge G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem fn_sub_mem_Bad (h₁ : ∀ i, G.lt i ≤ Lo i) (h₂ : ∀ i, Lo i ≤ G.lt (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ el (G.ge (i + 1)) ∨ f j ∈ el (Lo i) ∨ b j = c i) :
    (G.fn c).1 (∑ j, f j) - ∑ j, b j • f j ∈ el (Bad G Lo T) := by
  refine mem_Bad G fun i hi => ?_
  have e : (G.π i).1 ((G.fn c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.π_mul_fn c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (π_mem_of_ge G hj _)
  · exact Submodule.smul_mem _ _ (π_mem_of_between G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

theorem length_finsetSup_le_sum {J : Type} (s : Finset J) (A : J → M.Sub Unit) : lg (s.sup A) ≤ ∑ j ∈ s, lg (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact length_bot₂.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (length_sup_le₃ _ _).trans (add_le_add le_rfl ih)

theorem length_exceptional_le : lg (Bad G Lo T) ≤ lg (G.ge T) + lg (G.lt (-T)) + ∑ i ∈ Finset.Ico (-T) T, lg (G.ge i ⊓ Lo i) :=
  (length_sup_le₃ _ _).trans (add_le_add (length_sup_le₃ _ _) (length_finsetSup_le_sum _ _))

end AbcFoundations.JetTheory.TripodContact
