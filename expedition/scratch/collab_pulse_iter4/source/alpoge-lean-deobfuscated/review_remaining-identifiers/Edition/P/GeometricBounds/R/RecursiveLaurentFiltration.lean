/- Reading edition
Constructs a chain of Laurent roots from truncated monic series, verifies consecutive pair
relations, and defines a recursive extension of the initial filtration terms.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.LaurentRootFiltration
open HahnSeries (single)

variable {R : Type} [CommRing R]

def truncatedMonicSeries (b M : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  ∑ w ∈ Finset.range (M + 1), single ((w : ℤ) - b) (if w = 0 then 1 else c w)

open Classical in
def chosenSemigroupPolynomial (hF : MonicPairRelationBounds) (a b : ℕ) (y u : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  if h : 0 < a ∧ 0 < b ∧ a.Coprime b ∧ IsMonicPole a y ∧ IsMonicPole b u then
    (hF R a b y u h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

open Classical in
def chosenLaurentRoot (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) (a b : ℕ) (ta : R) (y u : R⸨X⸩) : R⸨X⸩ :=
  if h : 0 < a ∧ 0 < b ∧ (a : R) * ta = 1 ∧ IsMonicPole a y ∧ HasWeightedLeadingTerms a b (chosenSemigroupPolynomial hF a b y u) then
    (hP R a b ta y (chosenSemigroupPolynomial hF a b y u) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

def inverseFromSmall (g : ℕ) (t : R) (a : ℕ) : R := ((small g / a : ℕ) : R) * t

section Construction
variable (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R)

def laurentRootChain : ℕ → R⸨X⸩
  | 0 => single (-(2 * g : ℕ) : ℤ) 1
  | k + 1 => chosenLaurentRoot hF hP (2 * g + k) (2 * g + k + 1) (inverseFromSmall g t (2 * g + k)) (laurentRootChain k)
      (truncatedMonicSeries (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))

def perturbedLaurentRoot (h : ℕ) : R⸨X⸩ :=
  chosenLaurentRoot hF hP (2 * g) (2 * g + 1) (inverseFromSmall g t (2 * g)) (laurentRootChain hF hP g t x 0)
    (truncatedMonicSeries (2 * g + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1)))

def base_proof (j : ℕ) : R⸨X⸩ :=
  if j = 0 then 1 else if j ∈ S then 0 else if j < 2 * g then perturbedLaurentRoot hF hP g t x j - laurentRootChain hF hP g t x 1
    else laurentRootChain hF hP g t x (j - 2 * g)

end Construction

def extendFiltration2 (g : ℕ) (b : ℕ → R⸨X⸩) (j : ℕ) : R⸨X⸩ :=
  if g = 0 ∨ j ≤ 4 * g + 1 then b j else
    b (2 * g) * extendFiltration2 g b (j - 2 * g) -
      ∑ l : Fin j, (b (2 * g) * extendFiltration2 g b (j - 2 * g)).coeff (-(l : ℤ)) • extendFiltration2 g b l
termination_by j
decreasing_by all_goals omega

section Basic

theorem truncated_series_monic_pole (b M : ℕ) (c : ℕ → R) : IsMonicPole b (truncatedMonicSeries b M c) := by
  have key : ∀ n : ℤ, (truncatedMonicSeries b M c).coeff n = ∑ w ∈ Finset.range (M + 1),
      if n = (w : ℤ) - b then (if w = 0 then 1 else c w) else 0 := fun n => by
    unfold truncatedMonicSeries
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : n = (w : ℤ) - b
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      exact HahnSeries.coeff_single_of_ne h
  refine ⟨?_, fun n hn => ?_⟩
  · rw [key, Finset.sum_eq_single 0]
    · simp
    · intro w _ hw
      simp only [show ¬(-(b : ℤ) = (w : ℤ) - b) by omega, ↓reduceIte]
    · simp
  · rw [key]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [show ¬(n = (w : ℤ) - b) by omega, ↓reduceIte]

theorem truncated_series_coeff (b M : ℕ) (c : ℕ → R) {w : ℕ} (hw : 1 ≤ w) (hwLe6 : w ≤ M) :
    (truncatedMonicSeries b M c).coeff ((w : ℤ) - b) = c w := by
  unfold truncatedMonicSeries
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single w]
  · rw [HahnSeries.coeff_single_same]
    simp only [show w ≠ 0 by omega, ↓reduceIte]
  · intro w' _ hw'
    exact HahnSeries.coeff_single_of_ne (by omega)
  · intro hw'
    exact absurd (Finset.mem_range.2 (by omega)) hw'

theorem chosen_semigroup_polynomial_spec (hF : MonicPairRelationBounds) {a b : ℕ} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hy : IsMonicPole a y) (hu : IsMonicPole b u) : IsSemigroupRelation a b y u (chosenSemigroupPolynomial hF a b y u) := by
  unfold chosenSemigroupPolynomial
  split
  · exact (hF R a b y u ha hb hab hy hu).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, hab, hy, hu⟩ hn

theorem chosen_laurent_root_spec (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : IsMonicPole a y) (hu : IsMonicPole b u) :
    IsMonicPole b (chosenLaurentRoot hF hP a b ta y u) ∧ IsMonicPairRelation a b y (chosenLaurentRoot hF hP a b ta y u) (chosenSemigroupPolynomial hF a b y u) := by
  have hs := (chosen_semigroup_polynomial_spec hF ha hb hab hy hu).1
  unfold chosenLaurentRoot
  split
  · exact (hP R a b ta y (chosenSemigroupPolynomial hF a b y u) ha hb ht hy hs).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, ht, hy, hs⟩ hn

theorem mul_inverse_from_small {g a : ℕ} {t : R} (ht : small g * t = 1) (ha : 0 < a) (ha' : a ≤ 4 * g + 2) :
    (a : R) * inverseFromSmall g t a = 1 := by
  have hdvd : a ∣ small g := Nat.dvd_factorial ha
    (ha'.trans (Nat.le_self_pow (by norm_num) _))
  unfold inverseFromSmall
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  exact ht

theorem chain_monic_pole (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g + 1) : IsMonicPole (2 * g + k) (laurentRootChain hF hP g t x k) := by
  induction k with
  | zero =>
    refine ⟨?_, fun n hn => ?_⟩
    · simp [laurentRootChain, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne (by push_cast at hn ⊢; omega)
  | succ k ih =>
    exact (chosen_laurent_root_spec hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
      (mul_inverse_from_small ht (by omega) (by omega)) (ih (by omega)) (truncated_series_monic_pole _ _ _)).1

theorem chain_successor_pair_relation (hF : MonicPairRelationBounds) (hP : LaurentRootExistenceAndBounds) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g) :
    IsMonicPairRelation (2 * g + k) (2 * g + k + 1) (laurentRootChain hF hP g t x k) (laurentRootChain hF hP g t x (k + 1))
      (chosenSemigroupPolynomial hF (2 * g + k) (2 * g + k + 1) (laurentRootChain hF hP g t x k)
        (truncatedMonicSeries (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))) := by
  exact (chosen_laurent_root_spec hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
    (mul_inverse_from_small ht (by omega) (by omega)) (chain_monic_pole hF hP x hg ht (by omega))
    (truncated_series_monic_pole _ _ _)).2

theorem extend_filtration_eq_base {g j : ℕ} (b : ℕ → R⸨X⸩) (hj : j ≤ 4 * g + 1) : extendFiltration2 g b j = b j := by
  rw [extendFiltration2]
  simp only [show g = 0 ∨ j ≤ 4 * g + 1 from Or.inr hj, ↓reduceIte]

theorem extend_filtration_recursion {g j : ℕ} (b : ℕ → R⸨X⸩) (hg : 0 < g) (hj : 4 * g + 1 < j) :
    extendFiltration2 g b j = b (2 * g) * extendFiltration2 g b (j - 2 * g) - ∑ l ∈ Finset.range j,
      (b (2 * g) * extendFiltration2 g b (j - 2 * g)).coeff (-(l : ℤ)) • extendFiltration2 g b l := by
  rw [extendFiltration2]
  simp only [show ¬(g = 0 ∨ j ≤ 4 * g + 1) by omega, ↓reduceIte]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l => (b (2 * g) * extendFiltration2 g b (j - 2 * g)).coeff (-(l : ℤ)) •
    extendFiltration2 g b l) j

end Basic

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.LaurentRootFiltration
