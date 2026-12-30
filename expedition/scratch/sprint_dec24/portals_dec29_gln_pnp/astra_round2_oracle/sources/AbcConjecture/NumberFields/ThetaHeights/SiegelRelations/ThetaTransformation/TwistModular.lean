module

public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

private theorem aeval_weight_scale {ι : Type*} (w : ι → ℕ) {G : MvPolynomial ι ℂ} {k : ℕ}
    (hG : G.IsWeightedHomogeneous w k) (h : ℂ) (x : ι → ℂ) :
    aeval (fun i => h ^ w i * x i) G = h ^ k * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = k := hG (mem_support_iff.mp hd)
  rw [← hw, Finsupp.weight_apply]
  unfold Finsupp.prod Finsupp.sum
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    smul_eq_mul]
  simp only [mul_comm (w _)]
  ring

theorem twistModularOf_holds : TwistModularOf := by
  intro hJ g M hM hM0 γ hγ σ ζ hζ
  obtain ⟨σγ, ζγ, hζγ, -, hτ⟩ := hJ g M hM hM0 γ hγ
  refine ⟨σ.trans σγ, fun c => ζ c * ζγ (σ c),
    fun c => by rw [mul_pow, hζ, hζγ, one_mul], fun τ hτs => ?_⟩
  obtain ⟨h, hh, hθ, hW⟩ := hτ τ hτs
  refine ⟨h, hh, fun k G hG => ?_⟩
  have hval : twistValue σ ζ (symplecticAction γ τ) = fun i => h ^ thetaFrameWeight g M i *
      twistValue (σ.trans σγ) (fun c => ζ c * ζγ (σ c)) τ i := by
    funext i
    rcases i with c | f
    · simp only [twistValue, thetaFrameWeight, Sum.elim_inl, hθ, Equiv.trans_apply, pow_one]
      ring
    · simp only [twistValue, thetaFrameWeight, Sum.elim_inr, hW, Equiv.trans_apply,
        Finset.prod_mul_distrib]
      ring
  rw [hval, aeval_weight_scale _ hG]

end AbcNumberFields.ThetaHeights
