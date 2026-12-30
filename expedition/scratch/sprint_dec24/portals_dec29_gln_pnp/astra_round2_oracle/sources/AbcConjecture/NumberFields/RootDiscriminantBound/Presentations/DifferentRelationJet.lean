import AbcConjecture.NumberFields.RootDiscriminantBound.PresentationStatements.DifferentRelation

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField MvPolynomial

private theorem coeff_mul_of_degree_eq_one {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) :
    (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]

private theorem constantCoeff_aeval_add_X {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem differentRelationJet : DifferentRelationJet := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have hT0 : ∀ P : MvPolynomial (Fin r) ℤ, (taylorAt s P).coeff 0 = aeval s P := fun P => by
    exact constantCoeff_aeval_add_X s P
  have hκ0 : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : taylorAt s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) =
      ∑ j, taylorAt s (X i * ω j - ∑ k, C (t j k) * ω k) * taylorAt s (L j) := by
    simp only [taylorAt, map_sum, map_mul]
  rw [hsum]
  rcases (by omega : μ.degree = 0 ∨ μ.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    simp only [← constantCoeff_eq, map_sum, map_mul, constantCoeff_X, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [constantCoeff_eq, hT0, hκ0, zero_mul]
  · simp only [coeff_sum, coeff_mul_of_degree_eq_one h, hT0, hκ0, zero_mul, zero_add]
    have hμ0 : (0 : Fin r →₀ ℕ) ≠ μ := by rintro rfl; simp at h
    have hlin : ∀ j, (taylorAt s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ =
        (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (taylorAt s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (taylorAt s (ω k)).coeff μ := by
      intro j
      have e : taylorAt s (X i * ω j - ∑ k, C (t j k) * ω k) =
          (C (s i) + X i) * taylorAt s (ω j) - ∑ k, C (t j k : 𝓞 F) * taylorAt s (ω k) := by
        simp [taylorAt]
      rw [e, coeff_sub, coeff_mul_of_degree_eq_one h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, hT0]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ +
        (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 =
        if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (taylorAt s (ω j)).coeff μ -
        ∑ k, (t j k : 𝓞 F) * (taylorAt s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (taylorAt s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (taylorAt s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (taylorAt s (ω j)).coeff μ -
            ∑ k, (t j k : 𝓞 F) * (taylorAt s (ω k)).coeff μ * aeval s (L j) := by
        intro j
        rw [← hL j]
        simp only [sub_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_eq_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∀ j, ((if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
        s i * (taylorAt s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (taylorAt s (ω k)).coeff μ) *
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) +
        (s i * (taylorAt s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (taylorAt s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [hlin j, hsplit j], Finset.sum_add_distrib, key,
      add_zero, hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]

theorem differentRelationJet_holds : DifferentRelationJet := differentRelationJet

end AbcNumberFields.DegreeFree
