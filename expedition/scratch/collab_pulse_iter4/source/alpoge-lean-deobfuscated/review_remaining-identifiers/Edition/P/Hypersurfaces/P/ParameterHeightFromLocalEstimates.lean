/- Reading edition
Combines archimedean and nonarchimedean local estimates for a bounded certificate to bound
the logarithmic height of the parameter tuple by m times a mixed quantity plus
(b+3)³(1+log N).
-/

import P.Hypersurfaces.H.HeightEstimatesFromJacobianRelations
import P.Hypersurfaces.L.LocalHeightEstimatesAtPlaces
set_option autoImplicit false

namespace SmoothHypersurfaces2.Vojta
open NumberField Height Real Module LocalHeightEstimates2

theorem log_height_bound_of_local_estimates : DiagonalAbsoluteValueBounds → DiagonalJacobianHeightBound := by
  intro cs b c m p N ι K _ _ _ y τ u J ξ f hFinalCost hmBound hNPos hfNeZero t0 n0 h h' hy
  classical
  choose a ha using inf2 cs hfNeZero t0 (fun j => (n0 j).2.1) h
  choose a' t ht ha' using fin cs hNPos hfNeZero t0 n0 h h' hy
  have M0 : 0 < N * b.factorial := Nat.mul_pos hNPos b.factorial_pos
  obtain ⟨s₁, h₁⟩ := energy_bound_with_five_level_tower (fun i => f * one2 τ i) fun i => mul_ne_zero hfNeZero (consOne_ne_zero t0 i)
  obtain ⟨s₂, h₂⟩ := energy_bound_with_five_level_tower J fun j => (n0 j).2.1
  obtain ⟨s₃, h₃⟩ := energy_bound_with_five_level_tower (fun q : Fin c × Fin p => u q.1 q.2) fun q => (n0 q.1).2.2 q.2
  obtain ⟨s₄, h₄⟩ := energy_bound_with_five_level_tower (fun _ : Unit => ((N * b.factorial : ℕ) : K)) fun _ => Nat.cast_ne_zero.2 M0.ne'
  have k := exists_height_add_err_bound (fun i => f * one2 τ i) (fun i => mul_ne_zero hfNeZero (consOne_ne_zero t0 i)) _ _ (s₁ ∪ s₂ ∪ s₃ ∪ s₄)
    (fun w q => h₁ w fun e => q (by simp [e])) ha ha'
  have e : logHeight (fun i => f * one2 τ i) = logHeight (one2 τ) := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_smul_eq_mulHeight (one2 τ) hfNeZero]
    rfl
  have sl := sum_log_finite_place_nat_cast M0 (s₁ ∪ s₂ ∪ s₃ ∪ s₄) fun w q => h₄ w (fun e => q (by simp [e])) ()
  have nu := mul_le_mul_of_nonneg_left (log_add_mul_log_factorial_le hFinalCost hmBound hNPos) (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨a, a', ?_⟩
  have fs : ∑ w : InfinitePlace K, w.mult * log (w (J (a w))) + ∑ w ∈ s₁ ∪ s₂ ∪ s₃ ∪ s₄, (log (w (J (a' w))) - t w) ≤
      ArithmeticCore.V.placeLogSum J u a a' := by
    rw [ArithmeticCore.V.placeLogSum, finsum_eq_sum_of_support_subset (s := s₁ ∪ s₂ ∪ s₃ ∪ s₄) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 := h₂ w (fun e => r (by simp [e])) (a' w)
      have hEntry := fun i => h₃ w (fun e => r (by simp [e])) (a' w, i)
      simp only at hEntry
      simp only [r2, hEntry, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ log_prime_norm_nonneg w
      · exact e.ge
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl] at k
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (m : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at k
  nlinarith [mul_le_mul_of_nonneg_left fs m0]

end SmoothHypersurfaces2.Vojta
