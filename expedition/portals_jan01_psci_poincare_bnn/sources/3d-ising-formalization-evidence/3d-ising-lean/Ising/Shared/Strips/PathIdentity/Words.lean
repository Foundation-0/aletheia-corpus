import Ising.Shared.Strips.PathIdentity.Definitions

/-!
# Hop paths: words and direction statistics

Elementary facts about the finite sets `hopWords α L` of words of length `L` and about the
numbers `hopHNum`, `hopVNum` of horizontal and vertical letters of a direction word.

* `mem_hopWords`: `hopWords α L` is the set of all lists of length `L`.
* `sum_hopWords_succ`, `sum_hopWords_succ_last`: a sum over the words of length `L + 1`, split
  by the first or by the last letter.
* `hopHNum_add_hopVNum`, `hopDirMono_cons`, `hopDirMono_concat`: statistics of a direction word.
* `hopStat_sum_antidiagonal`: a sum weighted by `y ^ h * z ^ v`, sorted by the pair `(h, v)`.
-/

open Finset

namespace Ising3D

/-! ### Words -/

section Words

variable {α : Type*} [Fintype α]

/-- `hopWords α L` is the set of all lists of length `L`. -/
theorem mem_hopWords {L : ℕ} {w : List α} : w ∈ hopWords α L ↔ w.length = L := by
  induction L generalizing w with
  | zero => simp [hopWords]
  | succ L ih =>
    cases w with
    | nil => simp [hopWords]
    | cons a w =>
      simp only [hopWords, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and, ih,
        List.length_cons, Nat.add_right_cancel_iff, Prod.exists]
      constructor
      · rintro ⟨a', w', hw, h⟩
        obtain ⟨-, rfl⟩ := List.cons.inj h
        exact hw
      · exact fun hw ↦ ⟨a, w, hw, rfl⟩

/-- A sum over the words of length `0`. -/
theorem sum_hopWords_zero {M : Type*} [AddCommMonoid M] (f : List α → M) :
    ∑ w ∈ hopWords α 0, f w = f [] := by
  simp [hopWords]

/-- A sum over the words of length `L + 1`, split by the first letter. -/
theorem sum_hopWords_succ {M : Type*} [AddCommMonoid M] (L : ℕ) (f : List α → M) :
    ∑ w ∈ hopWords α (L + 1), f w = ∑ a, ∑ w ∈ hopWords α L, f (a :: w) := by
  rw [hopWords, Finset.sum_map, Finset.sum_product]
  rfl

/-- Reversal permutes the words of length `L`. -/
theorem sum_hopWords_reverse {M : Type*} [AddCommMonoid M] (L : ℕ) (f : List α → M) :
    ∑ w ∈ hopWords α L, f w.reverse = ∑ w ∈ hopWords α L, f w := by
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_ <;> simp [mem_hopWords]

/-- A sum over the words of length `L + 1`, split by the last letter. -/
theorem sum_hopWords_succ_last {M : Type*} [AddCommMonoid M] (L : ℕ) (f : List α → M) :
    ∑ w ∈ hopWords α (L + 1), f w = ∑ a, ∑ w ∈ hopWords α L, f (w ++ [a]) := by
  rw [← sum_hopWords_reverse, sum_hopWords_succ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← sum_hopWords_reverse L fun w ↦ f (w ++ [a])]
  simp

end Words

/-- Every letter of a direction word is horizontal or vertical. -/
theorem hopHNum_add_hopVNum (ds : List HopDir) : hopHNum ds + hopVNum ds = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d <;> simp [hopHNum, hopVNum, hopDirVert, List.countP_cons] at ih ⊢ <;> omega

/-- The monomial weight of a direction word, split off the first letter. -/
theorem hopDirMono_cons {R : Type*} [CommRing R] (y z : R) (d : HopDir) (ds : List HopDir) :
    y ^ hopHNum (d :: ds) * z ^ hopVNum (d :: ds) =
      hopDirWt y z d * (y ^ hopHNum ds * z ^ hopVNum ds) := by
  cases d <;> simp [hopHNum, hopVNum, hopDirVert, hopDirWt, List.countP_cons] <;> ring

/-- The monomial weight of a direction word, split off the last letter. -/
theorem hopDirMono_concat {R : Type*} [CommRing R] (y z : R) (ds : List HopDir) (d : HopDir) :
    y ^ hopHNum (ds ++ [d]) * z ^ hopVNum (ds ++ [d]) =
      hopDirWt y z d * (y ^ hopHNum ds * z ^ hopVNum ds) := by
  cases d <;> simp [hopHNum, hopVNum, hopDirVert, hopDirWt, List.countP_append] <;> ring

/-- A sum weighted by the monomial `y ^ h * z ^ v` of the direction word, sorted by `(h, v)`. -/
theorem hopStat_sum_antidiagonal {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (dirs : ι → List HopDir) (L : ℕ) (hL : ∀ x ∈ s, (dirs x).length = L) (y z : R)
    (g : ι → R) :
    ∑ x ∈ s, y ^ hopHNum (dirs x) * z ^ hopVNum (dirs x) * g x =
      ∑ p ∈ antidiagonal L, y ^ p.1 * z ^ p.2 *
        ∑ x ∈ s, if hopHNum (dirs x) = p.1 ∧ hopVNum (dirs x) = p.2 then g x else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_eq_single (hopHNum (dirs x), hopVNum (dirs x))]
  · simp
  · rintro ⟨a, b⟩ - hne
    have hne' : ¬ (hopHNum (dirs x) = a ∧ hopVNum (dirs x) = b) := fun h ↦
      hne (Prod.ext h.1.symm h.2.symm)
    simp only [hne', ↓reduceIte, mul_zero]
  · intro hmem
    exact absurd (mem_antidiagonal.mpr ((hopHNum_add_hopVNum _).trans (hL x hx))) hmem

end Ising3D
