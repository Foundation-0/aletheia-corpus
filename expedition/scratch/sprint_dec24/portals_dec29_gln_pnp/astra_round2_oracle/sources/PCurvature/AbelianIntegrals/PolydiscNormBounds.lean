import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.MvPowerSeries.Inverse

noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries NumberField NNReal Finset
variable {K σ ι : Type} [Field K] [NumberField K]

def NormLe (r : ℝ≥0) (f : MvPowerSeries σ K) (B : ℝ) : Prop :=
  ∀ s : Finset (σ →₀ ℕ), ∑ α ∈ s, house (coeff α f) * (r : ℝ) ^ α.degree ≤ B

namespace NormLe
variable {r : ℝ≥0} {f g : MvPowerSeries σ K} {A B : ℝ}

theorem term_nonneg (r : ℝ≥0) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) : 0 ≤ house (coeff α f) * (r : ℝ) ^ α.degree :=
  mul_nonneg (house_nonneg _) (by positivity)

theorem nonneg (h : NormLe r f B) : 0 ≤ B := by simpa using h ∅

theorem mono (h : NormLe r f A) (hB : A ≤ B) : NormLe r f B := fun s => (h s).trans hB

theorem term_le (h : NormLe r f B) (α : σ →₀ ℕ) : house (coeff α f) * (r : ℝ) ^ α.degree ≤ B := by simpa using h {α}

theorem house_le (h : NormLe r f B) (hr : 0 < r) (α : σ →₀ ℕ) : house (coeff α f) ≤ B * (r : ℝ)⁻¹ ^ α.degree := by
  rw [inv_pow, le_mul_inv_iff₀ (by positivity)]
  exact h.term_le α

protected theorem monomial (β : σ →₀ ℕ) (c : K) : NormLe r (monomial β c) (house c * (r : ℝ) ^ β.degree) := fun s => by
  classical
  refine (sum_le_sum_of_subset_of_nonneg (subset_insert β s) fun _ _ _ => term_nonneg ..).trans ?_
  rw [sum_eq_single_of_mem β (mem_insert_self ..) fun α _ h => by simp [coeff_monomial_ne h, house], coeff_monomial_same]

theorem const (c : K) : NormLe r (C c : MvPowerSeries σ K) (house c) := by simpa using NormLe.monomial (r := r) (0 : σ →₀ ℕ) c

theorem one : NormLe r (1 : MvPowerSeries σ K) 1 := by simpa [house] using const (r := r) (σ := σ) (1 : K)

theorem add (hf : NormLe r f A) (hg : NormLe r g B) : NormLe r (f + g) (A + B) := fun s => by
  refine le_trans ?_ (add_le_add (hf s) (hg s))
  simp only [← sum_add_distrib, ← add_mul, map_add]
  gcongr
  exact house_add_le ..

theorem mul (hf : NormLe r f A) (hg : NormLe r g B) : NormLe r (f * g) (A * B) := fun s => by
  classical
  let t := s.biUnion fun α => antidiagonal α
  refine le_trans ?_ (mul_le_mul (hf (t.image Prod.fst)) (hg (t.image Prod.snd)) (sum_nonneg fun _ _ => term_nonneg ..) hf.nonneg)
  rw [sum_mul_sum, ← sum_product']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg subset_product fun _ _ _ => mul_nonneg (term_nonneg ..) (term_nonneg ..))
  rw [sum_biUnion fun α _ β _ h => disjoint_left.2 fun p h1 h2 => h ((mem_antidiagonal.1 h1).symm.trans (mem_antidiagonal.1 h2))]
  refine sum_le_sum fun α _ => ?_
  grw [coeff_mul, house_sum_le_sum_house, sum_mul]
  refine sum_le_sum fun p hp => ?_
  grw [house_mul_le, ← mem_antidiagonal.1 hp, map_add]
  exact le_of_eq (by ring)

theorem smul (hf : NormLe r f B) {c : K} (hc : house c ≤ A) : NormLe r (c • f) (A * B) := by
  rw [smul_eq_C_mul]
  exact ((const c).mono hc).mul hf

theorem pow (hf : NormLe r f B) : ∀ n : ℕ, NormLe r (f ^ n) (B ^ n)
  | 0 => by simpa using one
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

protected theorem sum {f : ι → MvPowerSeries σ K} (h : ∀ i, NormLe r (f i) B) (s : Finset ι) : NormLe r (∑ i ∈ s, f i) (#s * B) := by
  induction s using Finset.cons_induction with
  | empty => simp [NormLe, house]
  | cons i s hi ih => simpa [add_mul, add_comm] using (h i).add ih

protected theorem prod {f : ι → MvPowerSeries σ K} (h : ∀ i, NormLe r (f i) B) (s : Finset ι) : NormLe r (∏ i ∈ s, f i) (B ^ #s) := by
  induction s using Finset.cons_induction with
  | empty => simpa using one
  | cons i s hi ih => simpa [pow_succ'] using (h i).mul ih

end NormLe
end PCurvatureTheory.Abel
