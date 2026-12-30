import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.ShearedRelationNorms

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

lemma finitePlaceAbs_le_one_of_val {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : w.valuation F x ≤ 1) : Core.finitePlaceAbs w x ≤ 1 := by
  have h1 : Core.finitePlaceAbs w x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (w.valuation F x) : ℝ) := rfl
  have h2 : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x)) ≤ 1 := by
    have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h
    simpa using this
  rw [h1]; exact_mod_cast h2

lemma finitePlaceAbs_mul {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finitePlaceAbs w (a * b) = Core.finitePlaceAbs w a * Core.finitePlaceAbs w b := AbsoluteValue.map_mul _ _ _

lemma finitePlaceAbs_pow {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.finitePlaceAbs w (a ^ n) = Core.finitePlaceAbs w a ^ n := AbsoluteValue.map_pow _ _ _

lemma finitePlaceAbs_aeval_le_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (ξ : Fin 10 → F) (hξ : ∀ i, Core.finitePlaceAbs w (ξ i) ≤ 1) (P : IntPolynomialTenVariables) : Core.finitePlaceAbs w (aeval ξ P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact HeightOneSpectrum.adicAbv_intCast_le_one F w a
  | add p q hp hq =>
    rw [map_add]
    exact (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, finitePlaceAbs_mul]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp (hξ i) (by positivity) zero_le_one
      _ = 1 := one_mul 1

lemma finitePlaceAbs_sum_le {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Finset ι) (g : ι → F) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i ∈ s, Core.finitePlaceAbs w (g i) ≤ B) :
    Core.finitePlaceAbs w (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hg a (by simp)) ?_)
    exact ih (fun i hi => hg i (by simp [hi]))

lemma sum_log_inv_int_le {F : Type} [Field F] [NumberField F] (S' : Finset (FinitePlace F)) (n0 : ℤ)
    (hn0 : n0 ≠ 0) :
    ∑ v ∈ S', Real.log (v (n0 : F))⁻¹ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := by
  classical
  have hn0' : (n0 : F) ≠ 0 := by exact_mod_cast hn0
  have hpos : ∀ v : FinitePlace F, 0 < v (n0 : F) := fun v => by
    have := v.pos_iff.mpr hn0'; exact this
  have hle : ∀ v : FinitePlace F, 1 ≤ (v (n0 : F))⁻¹ := fun v =>
    (one_le_inv₀ (hpos v)).mpr (IsogenyEstimate.G.PolynomialHeightBounds.fin_int_le v n0)
  set f : FinitePlace F → ℝ := fun v => if v ∈ S' then (v (n0 : F))⁻¹ else 1 with hf
  have hfs : Function.HasFiniteMulSupport (fun v : FinitePlace F => (v (n0 : F))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport hn0').inv
  have h1 : ∏ᶠ v, f v ≤ ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ :=
    IsogenyEstimate.G.PolynomialHeightBounds.finprod_le_of_one_le (fun v => by
      simp only [hf]; split_ifs
      · exact hle v
      · exact le_refl 1) (fun v => by
      simp only [hf]; split_ifs
      · exact le_refl _
      · exact hle v) hfs
  have h2 : ∏ᶠ v, f v = ∏ v ∈ S', (v (n0 : F))⁻¹ := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := S')]
    · exact Finset.prod_congr rfl (fun v hv => by simp [hf, hv])
    · intro v hv
      by_contra h
      rw [Finset.mem_coe] at h
      exact hv (by simp [hf, h])
  have h3 : ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ = |(n0 : ℝ)| ^ Module.finrank ℚ F := by
    rw [finprod_inv_distrib, IsogenyEstimate.G.PolynomialHeightBounds.finprod_int n0 hn0, inv_inv]
  rw [← Real.log_prod (fun v _ => (inv_pos.mpr (hpos v)).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos (fun v _ => inv_pos.mpr (hpos v)))
  rw [← h2, ← h3]; exact h1

end

end IsogenyEstimate.X.ShearedRelationNorms

namespace IsogenyEstimate.X

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

theorem X0b_holds : X0b := by
  intro F _ _ S ξ t N n0 hn0 hN0 hS
  classical
  have hn0' : (n0 : F) ≠ 0 := by exact_mod_cast hn0
  have key : ∀ w ∈ S, Core.finitePlaceAbs w (n0 : F) ≤ Core.finitePlaceAbs w t := by
    intro w hw
    obtain ⟨hξ, ht1, hNt⟩ := hS w hw
    have hξ' : ∀ i, Core.finitePlaceAbs w (ξ i) ≤ 1 := fun i => ShearedRelationNorms.finitePlaceAbs_le_one_of_val w _ (hξ i)
    have hdeg : (N.map (ev ξ)).natDegree < N.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ'] at hNt
    set R := ∑ i ∈ Finset.range N.natDegree, (N.map (ev ξ)).coeff (i + 1) * t ^ (i + 1) with hR
    have hc0 : (N.map (ev ξ)).coeff 0 * t ^ 0 = (n0 : F) := by
      rw [Polynomial.coeff_map, hN0, pow_zero, mul_one]
      simp [ev]
    rw [hc0] at hNt
    have hRle : Core.finitePlaceAbs w R ≤ Core.finitePlaceAbs w t := by
      apply ShearedRelationNorms.finitePlaceAbs_sum_le w _ _ _ (by positivity)
      intro i _
      rw [ShearedRelationNorms.finitePlaceAbs_mul, ShearedRelationNorms.finitePlaceAbs_pow, Polynomial.coeff_map]
      have ha : Core.finitePlaceAbs w (ev ξ (N.coeff (i + 1))) ≤ 1 := ShearedRelationNorms.finitePlaceAbs_aeval_le_one w ξ hξ' _
      have htp : Core.finitePlaceAbs w t ^ (i + 1) ≤ Core.finitePlaceAbs w t := by
        calc Core.finitePlaceAbs w t ^ (i + 1) ≤ Core.finitePlaceAbs w t ^ 1 :=
              pow_le_pow_of_le_one (by positivity) ht1.le (by omega)
          _ = _ := pow_one _
      calc _ ≤ 1 * Core.finitePlaceAbs w t := mul_le_mul ha htp (by positivity) zero_le_one
        _ = _ := one_mul _
    have he : (n0 : F) = (R + n0) + (-R) := by ring
    rw [he]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hNt ?_)
    rw [AbsoluteValue.map_neg]; exact hRle
  have step : ∀ w ∈ S, Real.log (Core.finitePlaceAbs w t)⁻¹ ≤ Real.log (Core.finitePlaceAbs w (n0 : F))⁻¹ := by
    intro w hw
    have hp : 0 < Core.finitePlaceAbs w (n0 : F) := AbsoluteValue.pos _ hn0'
    have := key w hw
    exact Real.log_le_log (inv_pos.mpr (hp.trans_le this)) (inv_anti₀ hp this)
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [← Finset.sum_div, div_le_iff₀ hd]
  calc ∑ w ∈ S, Real.log (Core.finitePlaceAbs w t)⁻¹ ≤ ∑ w ∈ S, Real.log (Core.finitePlaceAbs w (n0 : F))⁻¹ :=
        Finset.sum_le_sum step
    _ = ∑ v ∈ S.map ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.mp h⟩,
          Real.log (v (n0 : F))⁻¹ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        show _ = Real.log ((FinitePlace.mk w) (n0 : F))⁻¹
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
    _ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := ShearedRelationNorms.sum_log_inv_int_le _ n0 hn0
    _ = _ := mul_comm _ _

end IsogenyEstimate.X
