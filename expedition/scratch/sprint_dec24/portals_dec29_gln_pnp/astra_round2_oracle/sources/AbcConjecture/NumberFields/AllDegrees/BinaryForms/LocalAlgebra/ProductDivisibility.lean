import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.TaylorStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree

namespace ProductDiv

theorem monomial_one_dvd_iff {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def baseVar (r m : ℕ) (y : Letter r) : Var (depOne r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem barVar_eq (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Letter r) :
    barVar p K r m y = X (baseVar r m y) ^ p ^ m := by
  simp only [barVar, bar, aeval_X, uni, WittVector.coeff_mk, baseVar, depOne, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end ProductDiv

open ProductDiv in
theorem productDiv : ProductDiv := by
  intro p _ K _ r m n y N Q hy hQ
  have hv : Function.Injective fun j => baseVar r m (y j) := fun i j h =>
    hy (congrArg (fun v : Var (depOne r m) => v.1.1) h)
  have hpow : ∀ j, barVar p K r m (y j) ^ N j = monomial (Finsupp.single (baseVar r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [barVar_eq, ← pow_mul, X_pow_eq_monomial]
  have hprod : (∏ j, barVar p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (baseVar r m (y j)) (p ^ m * N j)) 1 := by
    simp only [hpow, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, hprod, monomial_one_dvd_iff]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, baseVar r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (hv h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, hpow, monomial_one_dvd_iff] at hj
    simpa using hj a ha (baseVar r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
