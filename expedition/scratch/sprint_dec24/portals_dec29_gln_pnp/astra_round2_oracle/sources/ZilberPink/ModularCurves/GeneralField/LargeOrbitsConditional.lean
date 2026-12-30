import Mathlib
import ZilberPink.ModularCurves.GeneralField.ReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

noncomputable section

namespace FieldTowerAndLegendreCurveLemmas

open Polynomial IntermediateField

def toMv {r : ℕ} (Ψ : Polynomial (Polynomial Qb)) : MvPolynomial (Fin r ⊕ Fin 2) Qb :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
    (MvPolynomial.X (Sum.inr 1)) Ψ

theorem aeval_toMv {r : ℕ} (v : Fin r ⊕ Fin 2 → ℂ) (Ψ : Polynomial (Polynomial Qb)) :
    MvPolynomial.aeval v (toMv Ψ) = evalEval (v (Sum.inr 0)) (v (Sum.inr 1)) (mapBivariatePolynomial Qb Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
        (MvPolynomial.X (Sum.inr 1)))) =
      (Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (mapBivariatePolynomial Qb) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
            (MvPolynomial.X (Sum.inr 1)))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (mapBivariatePolynomial Qb)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [mapBivariatePolynomial]
        · simp [mapBivariatePolynomial]
      exact RingHom.congr_fun h2 q
    · simp [mapBivariatePolynomial]
  have := RingHom.congr_fun key Ψ
  simpa [toMv, Polynomial.coe_evalEvalRingHom] using this

theorem conj_cm (hG0 : G0) (hG1b : ZilberPinkModularCurves.G.G1b) (hJ : ZilberPinkModularCurves.J.IsCMIffModularRelSelf) (c' x : ℂ) (hc' : IsCMValue c')
    (hint : IsIntegral ℚ c') (hx : aeval x (minpoly ℚ c') = 0) : IsCMValue x := by
  have : FiniteDimensional ℚ ℚ⟮c'⟯ := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic ℚ ℚ⟮c'⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮c'⟯
  have hroot : x ∈ (minpoly ℚ c').aroots ℂ := Polynomial.mem_aroots.2 ⟨minpoly.ne_zero hint, hx⟩
  let ι' : ℚ⟮c'⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨x, hroot⟩
  obtain ⟨σ, hσ⟩ := hG0.1 ℚ ℚ⟮c'⟯ (ℚ⟮c'⟯).val ι'
  have hσc : σ c' = x := by
    have h1 : σ ((ℚ⟮c'⟯).val (AdjoinSimple.gen ℚ c')) = ι' (AdjoinSimple.gen ℚ c') := by
      exact DFunLike.congr_fun hσ (AdjoinSimple.gen ℚ c')
    have h2 : ι' (AdjoinSimple.gen ℚ c') = x :=
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨x, hroot⟩
    rw [h2] at h1
    simpa using h1
  obtain ⟨N, hN, hm⟩ := (hJ c').1 hc'
  have h2 := hG1b (σ : ℂ →+* ℂ) N c' c' hm
  simp only [RingHom.coe_coe, hσc] at h2
  exact (hJ x).2 ⟨N, hN, h2⟩

theorem rpow_bound {c κ f M : ℝ} (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (hfM : f ≤ M) :
    c * f ^ κ ≤ c * M ^ κ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hfM (by linarith)) (by linarith)

theorem rpow_two_mul (m : ℕ) (κ : ℝ) : ((m : ℝ) ^ 2) ^ κ = (m : ℝ) ^ (2 * κ) := by
  rw [Real.rpow_mul (Nat.cast_nonneg m), Real.rpow_two]

theorem isIntegral_of_mem_algebraicClosure (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) : IsIntegral ℚ z :=
  (mem_algebraicClosure_iff.1 hz).isIntegral

end FieldTowerAndLegendreCurveLemmas

open Polynomial IntermediateField in
theorem largeOrbitOverField_of_given : LargeOrbitOverFieldImplication := by
  intro hBm hC3 hC4 hG0 hG1b hIsCMIffModularRelSelf hLO hC2alg B
  obtain ⟨κ, hκ, hLA⟩ := hLO B
  refine ⟨κ, hκ, fun A hA1 hU => ?_⟩
  obtain ⟨c, hc, hF⟩ := hLA A hA1 hU
  refine ⟨c, hc, fun r t ht m => ⟨?_, ?_⟩⟩
  · intro x y N hxa hya hdx hdy hncm hmod
    classical
    have hfin := hBm A B hA1 hU m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact hncm (FieldTowerAndLegendreCurveLemmas.conj_cm hG0 hG1b hIsCMIffModularRelSelf c' x hc'.1 (FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd hmod (not_modRel_zero _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := hC3 N hN
    have hxy := (hΨ x y).1 hmod
    obtain ⟨a, x', y', hbx', hdx', hdy', hP⟩ := hC4 r t ht m x y hxa hya hdx hdy b hbx
    have hmod' : ModRel N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (FieldTowerAndLegendreCurveLemmas.toMv (Ψ j)) (by
        rw [FieldTowerAndLegendreCurveLemmas.aeval_toMv]
        simpa using hxy j)
      rw [FieldTowerAndLegendreCurveLemmas.aeval_toMv] at h1
      simpa using h1
    have hncm' : ¬ IsCMValue (x' : ℂ) := by
      intro hcm
      apply hbx'
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨hcm, x'.2, hdx'⟩
    have hix := FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure (x' : ℂ) x'.2
    have hiy := FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional hiy
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) hncm' hmod'
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank hiy]
      exact Nat.mul_le_mul hdx' hdy'
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← FieldTowerAndLegendreCurveLemmas.rpow_two_mul]
    refine FieldTowerAndLegendreCurveLemmas.rpow_bound hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx hcm
    obtain ⟨N0, hN0, hm0⟩ := (hIsCMIffModularRelSelf x).1 hcm
    have hxQb : x ∈ algebraicClosure ℚ ℂ := hC2alg N0 hN0 x hm0
    have hdq := algebraicDegreeSpecialisation_of_specialisation hC4 r t ht m x hxQb hdx
    have hix := FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure x hxQb
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, hNb, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) hcm
    refine ⟨N, hN2, hNb.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have hd1 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hd1.trans hdq
    refine (FieldTowerAndLegendreCurveLemmas.rpow_bound (M := (m : ℝ)) hc hκ (by exact_mod_cast hd1)
      (by exact_mod_cast hdq)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by linarith)

end

end ZilberPinkModularCurves.C
