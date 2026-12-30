module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Directions

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four

namespace DerivationSlope

variable {γ ι S : Type} [CommRing S] [Fintype γ] [Fintype ι]

theorem map_evalAt (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    D (evalAt c x P) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k * evalAt c x (pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalAt]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k h =>
    have hX : ∀ j, evalAt c x (pderiv j (p * X k)) = evalAt c x (pderiv j p) * Sum.elim c x k +
        if j = k then evalAt c x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hj : j = k
      · subst hj; simp [evalAt, add_comm, mul_comm]
      · simp [evalAt, Ne.symm hj, hj, add_comm, mul_comm]
    simp only [hX, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, D.leibniz, h]
    have hk : D (evalAt c x (X k)) = Sum.elim (D ∘ c) (D ∘ x) k := by
      cases k <;> simp [evalAt]
    have hk' : evalAt c x (X k) = Sum.elim c x k := by cases k <;> simp [evalAt]
    rw [hk, hk', smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [← mul_assoc]
    rw [add_comm]; congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem map_evalRoot (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    D (evalRoot c x Θ a) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k *
      evalRoot c x Θ (a.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      evalRoot c x Θ (Polynomial.derivative a) * D Θ := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    have hs : ∀ k, (p + q).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        p.sum (fun n b => Polynomial.monomial n (pderiv k b)) + q.sum (fun n b => Polynomial.monomial n (pderiv k b)) :=
      fun k => Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n b b' => by simp)
    simp only [evalRoot, Polynomial.eval₂_add, map_add, hs] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n b =>
    have hs : ∀ k, (Polynomial.monomial n b).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        Polynomial.monomial n (pderiv k b) := fun k => Polynomial.sum_monomial_index _ _ (by simp)
    simp only [evalRoot, hs, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, map_natCast,
      D.leibniz, D.leibniz_pow, map_evalAt, smul_eq_mul, nsmul_eq_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    · ring


end DerivationSlope

theorem derivationSlope : DerivationSlope := by
  intro γ σ S _ _ _ _ s r 𝒮 D c t ϑ f hW hW'
  have key := DerivationSlope.map_evalRoot D c t ϑ 𝒮.W
  rw [hW, D.map_zero] at key
  have hθ : D ϑ = -(∑ k, Sum.elim (D ∘ c) (D ∘ t) k *
      evalRoot c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
      evalRoot c t ϑ (Polynomial.derivative 𝒮.W) := by
    field_simp
    linear_combination -key
  rw [DerivationSlope.map_evalRoot, hθ]
  simp only [Sheet.slope]
  field_simp
  ring

end AbcNumberFields.Extra.Towers.Normal
