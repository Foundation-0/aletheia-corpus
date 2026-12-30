import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.WordsOfDigits

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.WittJets AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Continued
open AbcFoundations.JetTheory (Kb AA eA)

namespace WordsOnOfDigits

theorem single_eq_smul_basis {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : AA p m) = a • eA k := by
  simp [eA, Finsupp.smul_single]

end WordsOnOfDigits

open WordsOfDigits WordsOnOfDigits in
theorem wordsOnOfDigits : WordsOnOfDigits := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => digitWord l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, digitWord, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, single_eq_smul_basis l _⟩
  · intro l
    rw [wordVec_flatMap, Finset.sum_map_toList w.support fun i => wordVec (digitWord (m := m) i (t i) (m + 1))]
    simp only [wordVec_digitWord _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end AbcNumberFields.DegreeFree.Continued.Line
