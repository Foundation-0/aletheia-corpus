import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.DigitsStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.WittJets AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Continued
open AbcFoundations.JetTheory (Kb AA eA)

namespace WordsOfDigits

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem wordVec_append (u v : List (AA p m × Kb p)) : wordVec (u ++ v) = wordVec u + wordVec v := by
  simp [wordVec, List.map_append, List.sum_append]

theorem wordVec_flatMap {ι : Type} (L : List ι) (f : ι → List (AA p m × Kb p)) :
    wordVec (L.flatMap f) = (L.map fun i => wordVec (f i)).sum := by
  induction L with
  | nil => simp [wordVec]
  | cons a L ih => simp [List.flatMap_cons, wordVec_append, ih]

theorem liftVec_single_pow (l c : ℕ) (hc : c < m + 1) :
    liftVec (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : AA p m) = Finsupp.single l ((p : Witt p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold liftVec
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def digitWord (l : ℕ) (t : ℕ → Kb p) (n : ℕ) : List (AA p m × Kb p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem wordVec_digitWord (l : ℕ) (t : ℕ → Kb p) (n : ℕ) (hn : n ≤ m + 1) :
    wordVec (digitWord (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : Witt p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [digitWord, wordVec]
  | succ n ih =>
    have hlast := liftVec_single_pow (p := p) (m := m) l n (by omega)
    rw [digitWord, List.range_succ, List.map_append, wordVec_append, ← digitWord, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wordVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end WordsOfDigits

open WordsOfDigits in
theorem wordsOfDigits : WordsOfDigits := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => digitWord l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, digitWord, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hl0 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hl0]
  · intro l
    rw [wordVec_flatMap, Finset.sum_map_toList w.support fun i => wordVec (digitWord (m := m) i (t i) (m + 1))]
    simp only [wordVec_digitWord _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end AbcNumberFields.DegreeFree.Continued.Line
