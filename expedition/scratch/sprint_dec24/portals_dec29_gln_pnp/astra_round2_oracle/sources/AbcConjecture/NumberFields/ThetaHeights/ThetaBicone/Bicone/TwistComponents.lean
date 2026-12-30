module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private theorem coeff_biconeComponent (d e : ℕ)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ)
    (n : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) :
    (biconeComponent d e P).coeff n =
      if constantDegree n = d ∧ functionDegree n = e then P.coeff n else 0 := by
  classical
  unfold biconeComponent
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : P.coeff n = 0
  · simp [h]
  · simp [Finset.mem_filter, mem_support_iff, h]

private theorem biconeComponent_add (d e : ℕ)
    (P Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    biconeComponent d e (P + Q) = biconeComponent d e P + biconeComponent d e Q := by
  ext n
  by_cases hc : constantDegree n = d ∧ functionDegree n = e <;>
    simp [coeff_biconeComponent, hc]

private theorem biconeComponent_monomial (d e : ℕ)
    (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (a : ℂ) :
    biconeComponent d e (monomial m a) =
      if constantDegree m = d ∧ functionDegree m = e then monomial m a else 0 := by
  ext n
  rw [coeff_biconeComponent, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    by_cases hc : constantDegree m = d ∧ functionDegree m = e <;> simp [hc]
  · by_cases hc : constantDegree m = d ∧ functionDegree m = e <;> simp [hc, coeff_monomial, hmn]

private theorem biconeTwist_monomial (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (a : ℂ) :
    biconeTwist σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * m.prod fun x k => Sum.elim ε ε x ^ k) := by
  have key : ∀ x : Characteristic g M ⊕ Characteristic g M,
      Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
        (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
          MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) := by
    rintro (c | c) <;> rfl
  rw [biconeTwist, aeval_monomial, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [key, mul_pow, Finsupp.prod_mul, algebraMap_eq, C_mul, map_finsuppProd, map_pow]
  ring

private theorem constantDegree_mapDomain (σ : Characteristic g M ≃ Characteristic g M)
    (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) :
    constantDegree (m.mapDomain (Sum.map σ σ)) = constantDegree m := by
  unfold constantDegree
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inl c)

private theorem functionDegree_mapDomain (σ : Characteristic g M ≃ Characteristic g M)
    (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) :
    functionDegree (m.mapDomain (Sum.map σ σ)) = functionDegree m := by
  unfold functionDegree
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inr c)

theorem biconeTwistComponent_holds (g M : ℕ) : BiconeTwistComponent g M := by
  intro φ σ ε P d e
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [map_monomial, biconeTwist_monomial, biconeComponent_monomial, biconeComponent_monomial,
      constantDegree_mapDomain, functionDegree_mapDomain]
    split_ifs
    · rw [map_monomial, biconeTwist_monomial]
    · simp
  | add p q hp hq =>
    simp only [map_add, biconeComponent_add, hp, hq]

end AbcNumberFields.ThetaHeights
