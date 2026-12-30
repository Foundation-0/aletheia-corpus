module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private lemma biconeTwist_variable (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (x : Characteristic g M ⊕ Characteristic g M) :
    Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
      (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
        MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) := by
  cases x <;> rfl

private lemma biconeTwist_monomial (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (a : ℂ) :
    biconeTwist σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * ∏ x ∈ m.support, Sum.elim ε ε x ^ m x) := by
  rw [biconeTwist, aeval_monomial]
  simp only [biconeTwist_variable, mul_pow, ← C_pow]
  rw [Finsupp.prod, Finset.prod_mul_distrib, ← map_prod, monomial_eq,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod, C_mul, algebraMap_eq]
  ring

private lemma coeff_sum_monomial_mapDomain {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : α →₀ ℕ}
    (hm : m ∈ S) : (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff (m.mapDomain f) = c m := by
  rw [coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, ite_eq_left_iff]
    exact fun h => absurd rfl h
  · intro n _ hn
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (Finsupp.mapDomain_injective hf h) hn
  · exact fun h => absurd hm h

private lemma coeff_sum_monomial_mapDomain_eq_zero {α β : Type*} [DecidableEq β] {f : α → β}
    (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : β →₀ ℕ}
    (hm : m ∉ S.image (Finsupp.mapDomain f)) :
    (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd (Finset.mem_image.2 ⟨n, hn, h⟩) hm

public theorem biconeFourierCoeffTwistOf_holds : BiconeFourierCoeffTwistOf := by
  intro g M hM hfin htw φ k hk hφ σ hσ P A v
  classical
  have hf : Function.Injective (Sum.map σ σ) :=
    Sum.map_injective.2 ⟨σ.injective, σ.injective⟩
  have hQ : biconeTwist σ (twistScalar M k) (P.map (φ : ℂ →+* ℂ)) =
      ∑ m ∈ P.support, monomial (m.mapDomain (Sum.map σ σ))
        (φ (P.coeff m) *
          ∏ x ∈ m.support, Sum.elim (twistScalar M k) (twistScalar M k) x ^ m x) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, map_monomial, biconeTwist_monomial]
    rfl
  unfold biconeFourierCoeff
  rw [hQ, map_sum]
  rw [Finset.sum_subset (s₂ := P.support.image (Finsupp.mapDomain (Sum.map σ σ)))]
  · rw [Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_sum_monomial_mapDomain hf _ _ hm, map_mul,
      htw hfin φ k hk hφ σ hσ m A v, mul_assoc]
  · intro m hm
    by_contra h
    exact (mem_support_iff.1 hm) (coeff_sum_monomial_mapDomain_eq_zero _ _ h)
  · intro m _ hm
    rw [notMem_support_iff.1 hm, zero_mul]

end AbcNumberFields.ThetaHeights
