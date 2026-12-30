module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

private lemma adjoin_inf_ker_eq_bot {ι : Type} {P Q : Ideal (MvPolynomial ι ℂ)} (hPQ : P ≤ Q)
    {n : ℕ} (w : Fin n → MvPolynomial ι ℂ ⧸ P)
    (hv : AlgebraicIndependent ℂ (Ideal.Quotient.factorₐ ℂ hPQ ∘ w))
    (s : Algebra.adjoin ℂ (Set.range w)) (hs : Ideal.Quotient.factorₐ ℂ hPQ (s : _) = 0) :
    s = 0 := by
  obtain ⟨f, hf⟩ : (s : MvPolynomial ι ℂ ⧸ P) ∈ (aeval (R := ℂ) w).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact s.2
  have hf0 : aeval (Ideal.Quotient.factorₐ ℂ hPQ ∘ w) f = 0 := by
    change aeval (fun i => Ideal.Quotient.factorₐ ℂ hPQ (w i)) f = 0
    rw [← MvPolynomial.comp_aeval_apply, ← hs, ← hf]
    rfl
  have : f = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hv
    exact hv (by rw [hf0, map_zero])
  apply Subtype.ext
  rw [← hf, this, map_zero]
  rfl

theorem primeEqOfTrdeg_holds : PrimeEqOfTrdeg := by
  intro ι _ P Q n hP _ hPQ ⟨v, hv⟩ hP1
  by_contra hne
  obtain ⟨q, hqQ, hqP⟩ : ∃ q ∈ Q, q ∉ P := SetLike.exists_of_lt (lt_of_le_of_ne hPQ hne)
  choose a ha using fun j => Ideal.Quotient.mk_surjective (I := Q) (v j)
  set w : Fin n → MvPolynomial ι ℂ ⧸ P := fun j => Ideal.Quotient.mk P (a j)
  have hφw : Ideal.Quotient.factorₐ ℂ hPQ ∘ w = v := funext fun j => ha j
  have hw : AlgebraicIndependent ℂ w :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.factorₐ ℂ hPQ) (hφw ▸ hv)
  have halg : IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) (Ideal.Quotient.mk P q) := by
    by_contra htr
    have hopt := (hw.option_iff_transcendental _).mpr htr
    exact hP1 _ (hopt.comp (finSuccEquiv n) (finSuccEquiv n).injective)
  have hne0 : Ideal.Quotient.mk P q ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hmem : Ideal.Quotient.mk P q ∈ RingHom.ker (Ideal.Quotient.factorₐ ℂ hPQ) := by
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hqQ
  apply Ideal.under_ne_bot_of_algebraic_mem hne0 hmem halg
  rw [eq_bot_iff]
  intro s hs
  rw [Ideal.mem_bot]
  exact adjoin_inf_ker_eq_bot hPQ w (hφw ▸ hv) s hs

end AbcNumberFields.ThetaHeights
