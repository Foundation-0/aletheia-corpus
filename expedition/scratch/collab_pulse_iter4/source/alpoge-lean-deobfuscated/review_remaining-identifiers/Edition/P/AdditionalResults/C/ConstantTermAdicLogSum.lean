/- Reading edition
Combines adic bounds for polynomial evaluations with a finite place estimate for a nonzero
integer constant term to bound a normalized logarithmic sum.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.L.LocalAndGlobalPolynomialHeightBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.AdicAbsAndLogBounds

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E

noncomputable section

lemma adicAbs_le_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : w.valuation F x ≤ 1) : Core.adicAbs2 w x ≤ 1 := by
  have h1 : Core.adicAbs2 w x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (w.valuation F x) : ℝ) := rfl
  have h2 : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x)) ≤ 1 := by
    have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h
    simpa using this
  rw [h1]; exact_mod_cast h2

lemma adicAbs_mul2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adicAbs2 w (a * b) = Core.adicAbs2 w a * Core.adicAbs2 w b := AbsoluteValue.map_mul _ _ _

lemma adicAbs_pow {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.adicAbs2 w (a ^ n) = Core.adicAbs2 w a ^ n := AbsoluteValue.map_pow _ _ _

lemma adic_abs_aeval_le_one2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (ξ : Fin 10 → F) (hξ : ∀ i, Core.adicAbs2 w (ξ i) ≤ 1) (P : TenVarPoly) : Core.adicAbs2 w (aeval ξ P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact HeightOneSpectrum.adicAbv_intCast_le_one F w a
  | add p q hp hq =>
    rw [map_add]
    exact (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, adicAbs_mul2]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp (hξ i) (by positivity) zero_le_one
      _ = 1 := one_mul 1

lemma adicAbs_sum_le {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Finset ι) (g : ι → F) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i ∈ s, Core.adicAbs2 w (g i) ≤ B) :
    Core.adicAbs2 w (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hg a (by simp)) ?_)
    exact ih (fun i hi => hg i (by simp [hi]))

lemma sum_log_inv_finite_places_int_le {F : Type} [Field F] [NumberField F] (S' : Finset (FinitePlace F)) (n0 : ℤ)
    (hnNonneg : n0 ≠ 0) :
    ∑ v ∈ S', Real.log (v (n0 : F))⁻¹ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := by
  classical
  have hnZeroNe : (n0 : F) ≠ 0 := by exact_mod_cast hnNonneg
  have hpos : ∀ v : FinitePlace F, 0 < v (n0 : F) := fun v => by
    have := v.pos_iff.mpr hnZeroNe; exact this
  have hle : ∀ v : FinitePlace F, 1 ≤ (v (n0 : F))⁻¹ := fun v =>
    (one_le_inv₀ (hpos v)).mpr (CyclicIsogenyBounds.G.HeightEstimates12.finitePlace_intCast_le_one v n0)
  set f : FinitePlace F → ℝ := fun v => if v ∈ S' then (v (n0 : F))⁻¹ else 1 with hf
  have hInvFiniteMulSupport : Function.HasFiniteMulSupport (fun v : FinitePlace F => (v (n0 : F))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport hnZeroNe).inv
  have h1 : ∏ᶠ v, f v ≤ ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ :=
    CyclicIsogenyBounds.G.HeightEstimates12.finprod_mono_of_one_le (fun v => by
      simp only [hf]; split_ifs
      · exact hle v
      · exact le_refl 1) (fun v => by
      simp only [hf]; split_ifs
      · exact le_refl _
      · exact hle v) hInvFiniteMulSupport
  have h2 : ∏ᶠ v, f v = ∏ v ∈ S', (v (n0 : F))⁻¹ := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := S')]
    · exact Finset.prod_congr rfl (fun v hWitness => by simp [hf, hWitness])
    · intro v hWitness
      by_contra h
      rw [Finset.mem_coe] at h
      exact hWitness (by simp [hf, h])
  have h3 : ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ = |(n0 : ℝ)| ^ Module.finrank ℚ F := by
    rw [finprod_inv_distrib, CyclicIsogenyBounds.G.HeightEstimates12.finprod_finitePlace_intCast n0 hnNonneg, inv_inv]
  rw [← Real.log_prod (fun v _ => (inv_pos.mpr (hpos v)).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos (fun v _ => inv_pos.mpr (hpos v)))
  rw [← h2, ← h3]; exact h1

end

end CyclicIsogenyBounds.X.AdicAbsAndLogBounds

namespace CyclicIsogenyBounds.X

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E

theorem constant_term_adic_sum_bound : ConstantTermAdicSumBound := by
  intro F _ _ S ξ t N n0 hnNonneg hNCondition hS
  classical
  have hnZeroNe : (n0 : F) ≠ 0 := by exact_mod_cast hnNonneg
  have key : ∀ w ∈ S, Core.adicAbs2 w (n0 : F) ≤ Core.adicAbs2 w t := by
    intro w hw
    obtain ⟨hξ, hTCondition, hNLocal⟩ := hS w hw
    have hAdicAbsXiLeOne : ∀ i, Core.adicAbs2 w (ξ i) ≤ 1 := fun i => AdicAbsAndLogBounds.adicAbs_le_one w _ (hξ i)
    have hMapDegreeLtSucc : (N.map (ev ξ)).natDegree < N.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
    rw [Polynomial.eval_eq_sum_range' hMapDegreeLtSucc, Finset.sum_range_succ'] at hNLocal
    set R := ∑ i ∈ Finset.range N.natDegree, (N.map (ev ξ)).coeff (i + 1) * t ^ (i + 1) with hR
    have hc0 : (N.map (ev ξ)).coeff 0 * t ^ 0 = (n0 : F) := by
      rw [Polynomial.coeff_map, hNCondition, pow_zero, mul_one]
      simp [ev]
    rw [hc0] at hNLocal
    have hAdicAbsRLeT : Core.adicAbs2 w R ≤ Core.adicAbs2 w t := by
      apply AdicAbsAndLogBounds.adicAbs_sum_le w _ _ _ (by positivity)
      intro i _
      rw [AdicAbsAndLogBounds.adicAbs_mul2, AdicAbsAndLogBounds.adicAbs_pow, Polynomial.coeff_map]
      have ha : Core.adicAbs2 w (ev ξ (N.coeff (i + 1))) ≤ 1 := AdicAbsAndLogBounds.adic_abs_aeval_le_one2 w ξ hAdicAbsXiLeOne _
      have htp : Core.adicAbs2 w t ^ (i + 1) ≤ Core.adicAbs2 w t := by
        calc Core.adicAbs2 w t ^ (i + 1) ≤ Core.adicAbs2 w t ^ 1 :=
              pow_le_pow_of_le_one (by positivity) hTCondition.le (by omega)
          _ = _ := pow_one _
      calc _ ≤ 1 * Core.adicAbs2 w t := mul_le_mul ha htp (by positivity) zero_le_one
        _ = _ := one_mul _
    have he : (n0 : F) = (R + n0) + (-R) := by ring
    rw [he]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hNLocal ?_)
    rw [AbsoluteValue.map_neg]; exact hAdicAbsRLeT
  have step : ∀ w ∈ S, Real.log (Core.adicAbs2 w t)⁻¹ ≤ Real.log (Core.adicAbs2 w (n0 : F))⁻¹ := by
    intro w hw
    have hp : 0 < Core.adicAbs2 w (n0 : F) := AbsoluteValue.pos _ hnZeroNe
    have := key w hw
    exact Real.log_le_log (inv_pos.mpr (hp.trans_le this)) (inv_anti₀ hp this)
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [← Finset.sum_div, div_le_iff₀ hd]
  calc ∑ w ∈ S, Real.log (Core.adicAbs2 w t)⁻¹ ≤ ∑ w ∈ S, Real.log (Core.adicAbs2 w (n0 : F))⁻¹ :=
        Finset.sum_le_sum step
    _ = ∑ v ∈ S.map ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.mp h⟩,
          Real.log (v (n0 : F))⁻¹ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        show _ = Real.log ((FinitePlace.mk w) (n0 : F))⁻¹
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
    _ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := AdicAbsAndLogBounds.sum_log_inv_finite_places_int_le _ n0 hnNonneg
    _ = _ := mul_comm _ _

end CyclicIsogenyBounds.X
