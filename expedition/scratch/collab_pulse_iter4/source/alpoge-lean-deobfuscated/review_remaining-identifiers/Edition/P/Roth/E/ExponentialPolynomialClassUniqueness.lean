/- Reading edition
Groups polynomial coefficients by exponential base and uses uniqueness of vanishing
exponential sums to match terms between two representations of the same residue class.
-/

import P.Roth.C.ClassificationProofPlanStatements

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

open scoped Classical in
def polynomialAtBase {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : ℂ) : ℂ[X] :=
  ∑ i, if β i = b then Q i else 0

theorem polynomial_at_base_of_injective {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) (hβ : Function.Injective β)
    (j : Fin s) : polynomialAtBase β Q (β j) = Q j := by
  unfold polynomialAtBase
  rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right fun h => hij (hβ h))
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]

theorem polynomial_at_base_of_absent {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) {b : ℂ}
    (hb : ¬ ∃ i, β i = b) : polynomialAtBase β Q b = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hb ⟨i, h⟩

theorem sum_polynomial_at_base_eq_exp_sum {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (S : Finset ℂ)
    (hS : ∀ i, β i ∈ S) (m : ℕ) :
    ∑ b ∈ S, (polynomialAtBase β Q b).eval (m : ℂ) * b ^ m = exponentialPolynomialValue β Q m := by
  classical
  unfold polynomialAtBase exponentialPolynomialValue
  simp_rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [apply_ite (Polynomial.eval (m : ℂ)), Polynomial.eval_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (hS i)]

theorem coefficients_zero_of_sum_zero (hUnique : ExpPolyVanishingUnique) (S : Finset ℂ) (hS : (0 : ℂ) ∉ S)
    (R : ℂ → ℂ[X]) (h : ∀ m : ℕ, ∑ b ∈ S, (R b).eval (m : ℂ) * b ^ m = 0) :
    ∀ b ∈ S, R b = 0 := by
  intro b hb
  let e : S ≃ Fin S.card := S.equivFin
  have key := hUnique S.card (fun i => (e.symm i : ℂ)) (fun i => R (e.symm i))
    (Subtype.val_injective.comp e.symm.injective)
    (fun i hi => hS (by rw [← hi]; exact (e.symm i).2))
    (fun m => by
      show ∑ i, (R (e.symm i : ℂ)).eval (m : ℂ) * ((e.symm i : ℂ)) ^ m = 0
      rw [Equiv.sum_comp e.symm (fun x : S => (R x).eval (m : ℂ) * (x : ℂ) ^ m),
        Finset.sum_coe_sort S (fun b => (R b).eval (m : ℂ) * b ^ m)]
      exact h m)
  simpa using key (e ⟨b, hb⟩)

theorem exists_matching_class_term (hRecurrence5 : ExpPolyVanishingUnique) {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : ResidueClassExponentialForm u L r β Q) (h' : ResidueClassExponentialForm u L r β' Q') (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have hBetaMem : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, h'.2.1⟩
  have hz := coefficients_zero_of_sum_zero hRecurrence5 S h0 (fun b => polynomialAtBase β Q b - polynomialAtBase β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, sum_polynomial_at_base_eq_exp_sum β Q S hmem,
        sum_polynomial_at_base_eq_exp_sum β' Q' S hBetaMem, ← h.2.2.2 m, ← h'.2.2.2 m, sub_self])
    (β i) (hmem i)
  have heq : polynomialAtBase β' Q' (β i) = Q i := by
    rw [← polynomial_at_base_of_injective Q h.1 i]
    exact (sub_eq_zero.mp hz).symm
  by_cases hb : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hb
    exact ⟨j, hj, by rw [← polynomial_at_base_of_injective Q' h'.1 j, hj, heq]⟩
  · exact absurd (heq.symm.trans (polynomial_at_base_of_absent Q' hb)) (h.2.2.1 i)

theorem transfer_class_form_bounds : CanonicityFromUniqueness := by
  intro hRecurrence5 hBAux k H a u hu r hr s β Q hResidueForm
  obtain ⟨s', β', Q', hResidueFormPrime, hDegSumLe, hRoot, hconj⟩ := hBAux k H a u hu r hr
  have back : ∀ j, ∃ i, β i = β' j ∧ Q i = Q' j := exists_matching_class_term hRecurrence5 hResidueFormPrime hResidueForm
  choose f hf1 hf2 using exists_matching_class_term hRecurrence5 hResidueForm hResidueFormPrime
  have finj : Function.Injective f := fun i i' hii => hResidueForm.1 (by rw [← hf1 i, ← hf1 i', hii])
  refine ⟨?_, ⟨hResidueForm.2.1, fun i j hij m hm => ?_⟩, fun i => ?_⟩
  · calc ∑ i, ((Q i).natDegree + 1)
          = ∑ j ∈ Finset.univ.image f, ((Q' j).natDegree + 1) := by
            rw [Finset.sum_image fun x _ y _ hxy => finj hxy]
            simp_rw [hf2]
      _ ≤ ∑ j, ((Q' j).natDegree + 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ k := hDegSumLe
  · rw [← hf1 i, ← hf1 j]
    exact hRoot.2 (f i) (f j) (fun h => hij (finj h)) m hm
  · obtain ⟨j', hjBaseConj, hjConj⟩ := hconj (f i)
    obtain ⟨j, hj1, hj2⟩ := back j'
    exact ⟨j, by rw [hj1, hjBaseConj, hf1], by rw [hj2, hjConj, hf2]⟩

end ArithmeticCore.Roth2.Positivity2
