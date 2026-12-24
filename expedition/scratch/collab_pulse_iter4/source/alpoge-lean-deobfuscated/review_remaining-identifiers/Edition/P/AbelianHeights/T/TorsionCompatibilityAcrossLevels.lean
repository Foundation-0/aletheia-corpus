/- Reading edition
Proves a compatibility statement between two period data sets by applying torsion results
to each level and comparing the resulting points under the given hypotheses.
-/

import P.AbelianHeights.S.ScaledThetaTorsionEmbedding

namespace ArithmeticCore.AbelianHeights2.Dual

theorem torsion_compatibility_across_levels : thetaLinearMapStatement := by
  intro _ g M hM τ hE hτ g' M' τ' J _ T hM' hEAux hτ' hT σ z w hzw
  have t := ThetaAnalyticFacts.tor hM hE hτ
  have t' := ThetaAnalyticFacts.tor hM' hEAux hτ'
  have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap AlgebraicNumbers3 ℂ) = algebraMap AlgebraicNumbers3 ℂ := RingHom.ext fun a => σ.commutes a
  obtain ⟨p, d, hhom, hEvalWNeZero, hp⟩ := t.hasMultihomogeneousRepresentation_comp_linear t' (LinearMap.toContinuousLinearMap T)
    (fun z hz => (ThetaAnalyticFacts.mem_scaled_period_pair_iff _).2 (hT z fun j => (ThetaAnalyticFacts.mem_scaled_period_pair_iff _).1 (hz j))) w
  choose κ hκ using hzw
  have hKappaNeZero : ∀ j, κ j ≠ 0 := fun j h0 => t.ne (z j) (funext fun i => by
    have e := congrFun (hκ j) i
    rw [h0, zero_smul] at e
    exact (map_eq_zero_iff σ σ.injective).1 e)
  obtain ⟨s, s₀, hs⟩ := Torsion5.Algebraization.exists_nonzero_scale_multihomogeneous (ι := fun _ : J => ThetaCharacteristic g M) (algebraMap AlgebraicNumbers3 ℂ) hKappaNeZero d
  beta_reduce at hEvalWNeZero hp
  obtain ⟨scaleZ, hcz⟩ := hp z
  obtain ⟨scaleW, hpwRight⟩ := hp w
  have key : ∀ k, σ (MvPolynomial.eval₂ (algebraMap AlgebraicNumbers3 ℂ) (fun s => thetaSeries M τ (z s.1) s.2) (p k)) =
      s * MvPolynomial.eval₂ (algebraMap AlgebraicNumbers3 ℂ) (fun s => thetaSeries M τ (w s.1) s.2) (p k) := fun k => by
    have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap AlgebraicNumbers3 ℂ)
      (fun s : (Σ _ : J, ThetaCharacteristic g M) => thetaSeries M τ (z s.1) s.2) (p k)
    rw [hcomp] at e
    refine e.trans ((congrArg (fun x => MvPolynomial.eval₂ (algebraMap AlgebraicNumbers3 ℂ) x (p k)) (funext fun s => ?_)).trans
      (hs _ _ (hhom k)))
    exact congrFun (hκ s.1) s.2
  have hSigmaNeZero3 : σ scaleZ ≠ 0 := by
    intro h0
    rw [map_eq_zero_iff σ σ.injective] at h0
    apply hEvalWNeZero
    funext k
    have e := key k
    rw [congrFun hcz k, h0, zero_smul, Pi.zero_apply, map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left s₀
  refine ⟨(σ scaleZ)⁻¹ * (s * scaleW), funext fun k => ?_⟩
  have e := key k
  rw [congrFun hcz k, congrFun hpwRight k] at e
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, LinearMap.coe_toContinuousLinearMap'] at e
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination e

end ArithmeticCore.AbelianHeights2.Dual
