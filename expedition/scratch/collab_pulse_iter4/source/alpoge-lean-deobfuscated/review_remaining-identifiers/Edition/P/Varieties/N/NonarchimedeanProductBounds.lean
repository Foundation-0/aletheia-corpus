/- Reading edition
Bounds multilinear contractions at both archimedean and
nonarchimedean absolute values. In the nonarchimedean case a common
upper bound on the individual summands also bounds their sum.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.A.AbsoluteValueProductExpansionBounds
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open ProjectiveVarieties2.E ProjectiveVarieties2.E.ProductExpansionNormBounds

theorem ProductExpansionNormBounds.nonarchimedean_sum_le7 {K ι : Type} [Field K] [Fintype ι] {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {g : ι → K} {Λ : ℝ} (h0 : 0 ≤ Λ) (h : ∀ l, w (g l) ≤ Λ) : w (∑ l, g l) ≤ Λ :=
  Finset.sum_induction g (w · ≤ Λ) (fun a b u v => (hw a b).trans (max_le u v)) ((map_zero w).trans_le h0) fun l _ => h l

theorem product_bound_of_foundations : CoreFoundations → NonarchimedeanProductBound := fun e => by
  have ad := fun {f g} a b => ((e.addClosure f g).2 a b).1
  have mu := fun {f g} a b => ((e.addClosure f g).2 a b).2.1
  have hProj := fun {f g} a b => ((e.addClosure f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => (σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1))) ^ (σ + 2), hProj (mu ((e.addClosure _ _).2 i i).2.2.2
    (mu (hProj (ad i (.const 1)) i) (ad (mu (mu i i) (hProj (ad (ad i i) (.const 2)) i)) (.const 1)))) (ad i (.const 2)), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  rintro k T p q h m K _ _ y τ π z Ξ t w v expansionCoeffs o Λ s - ⟨c1, c2⟩ hv hLambda hl
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have n1 := pow_mul_le_factorial_mul_of_sum_le (show k + p + h + m ≤ σ by omega)
  have hPowMulLeM := pow_mul_le_factorial_mul_of_sum_le (show k + q + h + m ≤ σ by omega)
  have hFactorialBoundAtZero := pow_mul_le_factorial_mul_of_sum_le (show k + q + h + 0 ≤ σ by omega)
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = A at d n1 hPowMulLeM hFactorialBoundAtZero ⊢
  have hw0Le : w 0 ≤ 1 := by simp
  have hLamNonneg := zero_le_one.trans hLambda
  refine ⟨fun hw => ?_, fun hw => ⟨?_, fun a1 hy nonarchimedean_sum_le7 hz => ?_⟩⟩
  · obtain ⟨j, hj⟩ := (e.valuationCriterion _ _ K k h _ _ _ w c1 fun _ => hw0Le).2 hw
    rw [Fintype.card_unique] at hj
    have C1 := Nat.le_add_left 1 (h * k * (1 + 2 * h + 1) ^ k)
    generalize h * k * (1 + 2 * h + 1) ^ k + 1 = C at *
    have nm : p ^ m * C * (q * C) ^ m ≤ A ^ (σ + 2) := by
      rw [pow_zero, one_mul] at hFactorialBoundAtZero
      rw [mul_pow, pow_succ', pow_succ']
      exact Nat.mul_le_mul n1 (Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ C1).trans hPowMulLeM) ((Nat.pow_le_pow_left hFactorialBoundAtZero m).trans (Nat.pow_le_pow_right (C1.trans hFactorialBoundAtZero) (by omega))))
    refine (weighted_product_le (Λ := q * C * Λ) (hv j) (fun L => (one_mul _).symm.trans_le (mul_le_of_le_mul_invOrOne (Nat.cast_nonneg _) (hj (.inl (o, L)) hw0Le))) fun i a =>
      (w.sum_le _ _).trans ((Finset.sum_le_sum fun l _ => (map_mul w _ _).trans_le (mul_le_mul ((one_mul _).symm.trans_le (mul_le_of_le_mul_invOrOne (Nat.cast_nonneg _) (hj (.inr (a, l)) hw0Le)))
        (hl i l) (w.nonneg _) (Nat.cast_nonneg _))).trans_eq (by simp [mul_assoc]))).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast nm) (pow_nonneg hLamNonneg m)
  · obtain ⟨j, hj⟩ := (e.valuationCriterion _ _ K k h _ _ _ w c1 fun _ => hw0Le).1 hw
    have b := nonarch_weighted_product_le (x := k.factorial * o.elim 1 τ) (π := π) (t := t j) (v := fun i a => k.factorial * v i a) (expansionCoeffs := fun i a => ∑ l, k.factorial * Ξ j (a, l) * expansionCoeffs i l) hw
      (fun i a => by simp only [hv j, Finset.mul_sum, mul_assoc, mul_left_comm]) hLamNonneg (fun L => by
        rw [mul_assoc, map_mul]
        exact mul_le_of_le_mul_invOrOne zero_le_one ((hj (.inl (o, L)) hw0Le).trans_eq (one_mul _).symm)) fun i a => .inr (ProductExpansionNormBounds.nonarchimedean_sum_le7 hw hLamNonneg fun l => by
        rw [map_mul, map_mul]
        exact (mul_le_mul (mul_le_of_le_mul_invOrOne zero_le_one ((hj (.inr (a, l)) hw0Le).trans_eq (one_mul _).symm)) (hl i l) (w.nonneg _) zero_le_one).trans_eq (one_mul Λ))
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_right (nonarch_le_of_dvd hw ((pow_dvd_pow_of_dvd d (m + 1)).trans (pow_dvd_pow A (by omega)))) (w.nonneg _)).trans ((map_mul w _ _).symm.trans_le
      ((congrArg w ?_).trans_le b))
    simp only [multilinearContract, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.mul_sum, Nat.cast_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨j, hj⟩ := (e.valuationCriterion _ _ K k h _ _ _ w c2 hy).1 hw
  have one := fun u b => (a1.ge.trans (nonarch_le_of_dvd hw (d.trans (dvd_pow_self A σ.succ.succ_ne_zero)))).trans (hj u b)
  refine (nonarch_weighted_product_le hw (hv j) zero_le_one (fun L => (one_mul _).symm.trans_le (mul_le_of_le_mul_invOrOne zero_le_one ((one (.inl (.inl (o, L))) hw0Le).trans_eq (one_mul _).symm)))
    fun i a => .inr (ProductExpansionNormBounds.nonarchimedean_sum_le7 hw zero_le_one fun l => ?_)).trans_eq (one_pow m)
  rw [map_mul]
  obtain u | u : w (Ξ j (a, l)) < 1 ∨ w (Ξ j (a, l)) = 1 := ((one_mul _).symm.trans_le (mul_le_of_le_mul_invOrOne zero_le_one ((one (.inl (.inr (a, l))) hw0Le).trans_eq (one_mul _).symm))).lt_or_eq
  · exact (mul_le_mul_of_nonneg_left (hl i l) (w.nonneg _)).trans (nonarchimedean_sum_le7 _ u)
  have n : ![Ξ j (a, l)] ≠ 0 := fun n => zero_ne_one ((map_zero w).symm.trans ((congrArg w (congrFun n 0)).symm.trans u))
  have r : w (Ξ j (a, l))⁻¹ ≤ 1 := by rw [map_inv₀, u, inv_one]
  have a' : 1 ≤ w (guardByZero ![Ξ j (a, l)] (z l)) := one (.inr (.inl (a, l))) r
  have b' : 1 ≤ w (guardByZero ![Ξ j (a, l)] (z l)⁻¹) := one (.inr (.inr (a, l))) r
  simp only [guardByZero, n, if_false, map_inv₀] at a' b'
  rw [u, one_mul]
  exact hz i l (le_antisymm ((one_le_inv₀ (one_pos.trans_le a')).1 b') a')

end ProjectiveVarieties2.C
