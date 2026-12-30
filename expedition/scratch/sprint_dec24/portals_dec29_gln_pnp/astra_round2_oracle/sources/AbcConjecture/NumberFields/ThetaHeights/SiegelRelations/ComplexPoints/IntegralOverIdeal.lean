module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.BoundedIntegral.Density

@[expose] public section

namespace AbcNumberFields.ThetaHeights

private theorem prod_pow_mem_span_pow {A : Type} [CommRing A] {m : ℕ} (s : Fin m → A)
    (d : Fin m →₀ ℕ) : ∏ i, s i ^ d i ∈ Ideal.span (Set.range s) ^ (∑ i, d i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

private theorem exists_monic_of_aeval_eq_one {A : Type} [CommRing A] [IsDomain A] {m : ℕ}
    (s : Fin m → A) (r : A) (hr : r ≠ 0) (Φ : MvPolynomial (Fin m) A)
    (h0 : MvPolynomial.constantCoeff Φ = 0)
    (h1 : MvPolynomial.aeval (fun j => algebraMap A (FractionRing A) (s j) /
        algebraMap A (FractionRing A) r) Φ = 1) :
    ∃ p : Polynomial A, p.Monic ∧
        (∀ i, p.coeff i ∈ Ideal.span (Set.range s) ^ (p.natDegree - i)) ∧ p.eval r = 0 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = Φ.support.sup fun d => ∑ i, d i := ⟨_, rfl⟩
  have hpos : ∀ d ∈ Φ.support, 0 < ∑ i, d i := by
    intro d hd
    rcases Nat.eq_zero_or_pos (∑ i, d i) with h | h
    · exfalso
      have hd0 : d = 0 := by
        ext i
        exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
      subst hd0
      exact (MvPolynomial.mem_support_iff.mp hd) h0
    · exact h
  have hle : ∀ d ∈ Φ.support, ∑ i, d i ≤ N := fun d hd => by
    rw [hN]
    exact Finset.le_sup (f := fun d : Fin m →₀ ℕ => ∑ i, d i) hd
  obtain ⟨q, hq⟩ : ∃ q : Polynomial A, q = ∑ d ∈ Φ.support,
      Polynomial.C (Φ.coeff d * ∏ i, s i ^ d i) * Polynomial.X ^ (N - ∑ i, d i) := ⟨_, rfl⟩
  have hqdeg : q.degree < N := by
    rw [← Polynomial.mem_degreeLT, hq]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [Polynomial.mem_degreeLT]
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast Nat.sub_lt (lt_of_lt_of_le (hpos d hd) (hle d hd)) (hpos d hd)
  have hdeg : (Polynomial.X ^ N - q).natDegree = N := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  refine ⟨Polynomial.X ^ N - q, Polynomial.monic_X_pow_sub hqdeg, fun i => ?_, ?_⟩
  · rw [hdeg]
    by_cases hi : N ≤ i
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hq]
      simp only [show ¬ i = N by omega, ↓reduceIte, zero_sub]
      refine neg_mem ?_
      rw [Polynomial.finsetSum_coeff]
      refine Submodule.sum_mem _ fun d hd => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · have hNi : N - i = ∑ i, d i := by
          have := hle d hd
          omega
        rw [hNi]
        exact Ideal.mul_mem_left _ _ (prod_pow_mem_span_pow s d)
      · exact Submodule.zero_mem _
  · apply IsFractionRing.injective A (FractionRing A)
    have hR : algebraMap A (FractionRing A) r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hr
    have hterm : ∀ d ∈ Φ.support, (∏ i, (algebraMap A (FractionRing A) (s i) /
        algebraMap A (FractionRing A) r) ^ d i) * algebraMap A (FractionRing A) r ^ N =
        algebraMap A (FractionRing A) (∏ i, s i ^ d i) *
          algebraMap A (FractionRing A) r ^ (N - ∑ i, d i) := by
      intro d hd
      have e : algebraMap A (FractionRing A) r ^ N = algebraMap A (FractionRing A) r ^
          (N - ∑ i, d i) * ∏ i, algebraMap A (FractionRing A) r ^ d i := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel (hle d hd)]
      rw [e, ← mul_assoc, mul_comm _ (algebraMap A (FractionRing A) r ^ _), mul_assoc,
        ← Finset.prod_mul_distrib, mul_comm, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, ← mul_pow, div_mul_cancel₀ _ hR]
    have key : algebraMap A (FractionRing A) r ^ N = ∑ d ∈ Φ.support,
        algebraMap A (FractionRing A) (Φ.coeff d * ∏ i, s i ^ d i) *
          algebraMap A (FractionRing A) r ^ (N - ∑ i, d i) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h1
      rw [← one_mul (algebraMap A (FractionRing A) r ^ N), ← h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_assoc, hterm d hd, map_mul, mul_assoc]
    simp only [hq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, map_sub, map_pow,
      map_sum, map_mul, map_zero]
    rw [key, sub_eq_zero]
    simp only [map_mul]

theorem integralOverIdealOfUnit_holds : IntegralOverIdealOfUnit := by
  intro A _ _ m s r hr h
  classical
  rw [Ideal.eq_top_iff_one] at h
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  have hP : ∀ j, ∃ P : MvPolynomial (Fin m) A, MvPolynomial.aeval (fun j =>
      algebraMap A (FractionRing A) (s j) / algebraMap A (FractionRing A) r) P =
        (c j : FractionRing A) := by
    intro j
    have hj : (c j : FractionRing A) ∈ (MvPolynomial.aeval (R := A) fun j : Fin m =>
        algebraMap A (FractionRing A) (s j) / algebraMap A (FractionRing A) r).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (c j).2
    obtain ⟨Q, hQ⟩ := hj
    exact ⟨Q, hQ⟩
  choose P hP using hP
  refine exists_monic_of_aeval_eq_one s r hr (∑ j, P j * MvPolynomial.X j) ?_ ?_
  · simp [map_sum, map_mul, MvPolynomial.constantCoeff_X]
  · have hc' := congrArg Subtype.val hc
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, hP]
    simpa using hc'

end AbcNumberFields.ThetaHeights
