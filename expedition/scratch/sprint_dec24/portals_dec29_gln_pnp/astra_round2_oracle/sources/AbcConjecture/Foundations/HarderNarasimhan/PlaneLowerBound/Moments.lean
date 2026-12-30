module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCountDefs

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneLowerBound
open HCone Hadamard HarderNarasimhan PP.Sub FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem sum_triangle (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem sum_range_cast (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem step_eq_top {x : M.F} {R : ℕ} (h : IsIntegerLabel x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)

theorem sum_colength_eq_firstBinomialMoment {x : M.F} {c : ℕ} (h : IsIntegerLabel x c) :
    ∑ j ∈ Finset.range (2 * c), (M.mass - lg (x.step (c - j))) = firstBinomialMoment x c := by
  rw [Finset.sum_sub_distrib, ← h.mean_eq, firstBinomialMoment]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem sum_mul_colength_eq_secondBinomialMoment {x : M.F} {c : ℕ} (h : IsIntegerLabel x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.mass - lg (x.step (c - j))) = secondBinomialMoment x c := by
  have e : ∑ j ∈ Finset.range (2 * c), (2 * (c - j : ℝ) - 1) * lg (x.step (c - j)) =
      (2 * c - 1) * (x.mean + c * M.mass) - 2 * ∑ j ∈ Finset.range (2 * c), (j : ℝ) * lg (x.step (c - j)) := by
    rw [h.mean_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [secondBinomialMoment, h.nrm_sq, e, sum_range_cast]
  push_cast
  ring

theorem moments {x : M.F} {c : ℕ} (h : IsIntegerLabel x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.mass - lg (x.step (c - j))) =
      q * firstBinomialMoment x c - secondBinomialMoment x c := by
  rw [sum_triangle, ← sum_colength_eq_firstBinomialMoment h, ← sum_mul_colength_eq_secondBinomialMoment h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have : (2 * c : ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [step_eq_top h (by linarith), FiniteLengthSystem.mass, sub_self, mul_zero]

end PlaneLowerBound
end AbcFoundations.JetTheory
