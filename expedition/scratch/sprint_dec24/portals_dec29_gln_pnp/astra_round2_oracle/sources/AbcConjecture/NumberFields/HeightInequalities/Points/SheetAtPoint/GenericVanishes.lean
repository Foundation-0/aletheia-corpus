import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.Generic

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four
open AbcNumberFields.V.EffSharp.Adjunction (subst)

namespace GenericVanishes

theorem evalAt_algebraMap {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evalAt (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalAt, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evalAt, subst] at hp ⊢ <;> rw [hp]

theorem evalAt_eq_zero_of_generic {F γ ι K S : Type} [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
    (c : γ → F) {T : ι → K} (hT : AlgebraicIndependent F T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : evalAt (algebraMap F K ∘ c) T f = 0) : evalAt (algebraMap F S ∘ c) t f = 0 := by
  rw [evalAt_algebraMap] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem evalRoot_modByMonic {γ ι R : Type} [CommRing R] (c : γ → R) (t : ι → R) (θ : R)
    (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h0 : evalRoot c t θ W = 0) :
    evalRoot c t θ P = evalRoot c t θ (P %ₘ W) := by
  conv_lhs => rw [← Polynomial.modByMonic_add_div P W]
  simp only [evalRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

theorem evalRoot_eq_zero_of_coeff {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, evalAt c t (P.coeff k) = 0) : evalRoot c t θ P = 0 := by
  rw [evalRoot, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

end GenericVanishes

open GenericVanishes in
theorem genericVanishes : GenericVanishes := by
  intro F γ ι K S _ _ _ _ _ c T Θ W P hT hW hmin hW0 hP t θ hθ
  have hR := hmin (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW)
    (by rw [← evalRoot_modByMonic _ _ _ W P hW0]; exact hP)
  rw [evalRoot_modByMonic _ _ _ W P hθ]
  exact evalRoot_eq_zero_of_coeff _ _ _ _ fun k => evalAt_eq_zero_of_generic c hT t (hR k)

end AbcNumberFields.Extra.Points.ComponentAtPointOf
