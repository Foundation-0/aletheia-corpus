import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.AssemblyStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G.TaylorEvaluationLemmas

open IsogenyEstimate IsogenyEstimate.G NumberField IsDedekindDomain IntermediateField

theorem projectiveHeightConcatBound_aux : G.ProjectiveHeightConcatBound := by
  intro F _ _ y q
  have hy : projectiveSixVector y ≠ 0 := fun h => by have := congrFun h 0; simp [projectiveSixVector] at this
  have hq : projectiveSixVector q ≠ 0 := fun h => by have := congrFun h 0; simp [projectiveSixVector] at this
  let f : Fin 11 → Fin 6 × Fin 6 :=
    ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(0,2),(0,3),(0,4),(0,5)]
  have hv : Core.v11 y q = (fun a : Fin 6 × Fin 6 => projectiveSixVector y a.1 * projectiveSixVector q a.2) ∘ f := by
    funext i; fin_cases i <;> simp [Core.v11, projectiveSixVector, f]
  rw [hv, ← Height.logHeight_fun_mul_eq hy hq]
  exact Height.logHeight_comp_le f _

theorem logHeight_eq_zero_of_not_isIntegral {F : Type} [Field F] [CharZero F] {x : F} (hx : ¬ IsIntegral ℚ x) : hgt x = 0 := by
  simp [hgt, absLogHeight₁, absMulHeight₁, hx]

theorem heightOneSubAndInv_aux : G.HeightOneSubAndInv := by
  intro F _ _ x
  by_cases hx : IsIntegral ℚ x
  · haveI : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    haveI : NumberField ℚ⟮x⟯ := {}
    have hg : algebraMap ℚ⟮x⟯ F (AdjoinSimple.gen ℚ x) = x := AdjoinSimple.algebraMap_gen ℚ x
    have a1 := absHeightFieldMapInvariant_holds ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)
    have a2 := absHeightFieldMapInvariant_holds ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (1 - AdjoinSimple.gen ℚ x)
    have a3 := absHeightFieldMapInvariant_holds ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)⁻¹
    rw [map_sub, map_one, hg] at a2
    rw [map_inv₀, hg] at a3
    rw [hg] at a1
    have b1 := logHeightEqDegreeMulAbsHeight_holds ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)
    have b2 := logHeightEqDegreeMulAbsHeight_holds ℚ⟮x⟯ (1 - AdjoinSimple.gen ℚ x)
    have b3 := logHeightEqDegreeMulAbsHeight_holds ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)⁻¹
    have c := Height.logHeight₁_sub_le (1 : ℚ⟮x⟯) (AdjoinSimple.gen ℚ x)
    rw [Height.logHeight₁_one, totalWeight_eq_finrank, b1, b2] at c
    rw [Height.logHeight₁_inv, b1] at b3
    have hd : (0 : ℝ) < (Module.finrank ℚ ℚ⟮x⟯ : ℝ) := by exact_mod_cast Module.finrank_pos
    constructor
    · rw [a1, a2]
      have : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * hgt (1 - AdjoinSimple.gen ℚ x) ≤
          (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * (hgt (AdjoinSimple.gen ℚ x) + Real.log 2) := by linarith
      exact le_of_mul_le_mul_left this hd
    · rw [a1, a3]
      exact (mul_left_cancel₀ hd.ne' b3).symm
  · have h1 : ¬ IsIntegral ℚ (1 - x) := fun h => hx (by
      have := (isIntegral_one (R := ℚ) (B := F)).sub h
      simpa using this)
    have h2 : ¬ IsIntegral ℚ x⁻¹ := fun h => hx (by simpa using h.inv)
    rw [logHeight_eq_zero_of_not_isIntegral hx, logHeight_eq_zero_of_not_isIntegral h1, logHeight_eq_zero_of_not_isIntegral h2]
    exact ⟨by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith, rfl⟩

theorem finPlace_proof : G.FinPlace := by
  intro F _ _
  exact ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.1 h,
    fun w x => by rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]⟩

section Ab
variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem ab1 (x : F) : Core.finitePlaceAbs w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.finitePlaceAbs, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_eq_one_iff (w.valuation F x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne'

theorem ab2 (x : F) : Core.finitePlaceAbs w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.finitePlaceAbs, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem ab3 (x : F) (h : Core.finitePlaceAbs w x < 1) : Core.finitePlaceAbs w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    unfold Core.finitePlaceAbs
    rw [map_zero]; positivity
  have hv : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have he : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  rw [Core.finitePlaceAbs, NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ hv] at h ⊢
  push_cast at h ⊢
  have hn := (zpow_lt_one_iff_right₀ he).1 h
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ he.le (by omega)

theorem ab4 (m : ℤ) : Core.finitePlaceAbs w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.finitePlaceAbs w (m : F) < 1) := by
  refine ⟨NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w m, ?_⟩
  have := w.adicAbv_coe_lt_one_iff (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) (m : 𝓞 F)
  rw [map_intCast] at this
  exact this.symm

theorem intCast_mem_asIdeal_iff_dvd (p : ℕ) (hp : p.Prime) (hpw : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) :
    (m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra hnd
    have hc : IsCoprime (p : ℤ) m := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)).2 hnd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * p + b * m : ℤ) : 𝓞 F) ∈ w.asIdeal := by
      push_cast
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hpw) (w.asIdeal.mul_mem_left _ hm)
    rw [hab] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1))
  · rintro ⟨k, rfl⟩
    push_cast
    exact w.asIdeal.mul_mem_right _ hpw

theorem prime_le_absNorm_of_mem (p : ℕ) (hp : p.Prime) (hpw : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  have h1 : ((Ideal.absNorm w.asIdeal : ℤ) : 𝓞 F) ∈ w.asIdeal := by
    have := Ideal.absNorm_mem w.asIdeal
    simpa using this
  have h2 := (intCast_mem_asIdeal_iff_dvd w p hp hpw _).1 h1
  have h3 : p ∣ Ideal.absNorm w.asIdeal := by exact_mod_cast h2
  have h4 : 0 < Ideal.absNorm w.asIdeal := lt_trans one_pos (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  exact_mod_cast Nat.le_of_dvd h4 h3

theorem ab6 : ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.finitePlaceAbs w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.finitePlaceAbs w x = 1) := by
  refine ⟨(w.valuation F).valuationSubring, fun x => ?_⟩
  have he := Valuation.isEquiv_valuation_valuationSubring (w.valuation F)
  exact ⟨by rw [ab2]; exact (he.le_one_iff_le_one).symm, by rw [ab1]; exact (he.eq_one_iff_eq_one).symm⟩

end Ab

theorem finitePlaceAbsFacts_proof : G.FinitePlaceAbsFacts := by
  intro F _ _ w
  exact ⟨ab1 w, ab2 w, ab3 w, ab4 w, fun p hp hpw => ⟨prime_le_absNorm_of_mem w p hp hpw, intCast_mem_asIdeal_iff_dvd w p hp hpw⟩, ab6 w⟩



end IsogenyEstimate.G.TaylorEvaluationLemmas

namespace IsogenyEstimate.G

theorem projectiveHeightConcatBound_holds : ProjectiveHeightConcatBound := TaylorEvaluationLemmas.projectiveHeightConcatBound_aux

theorem heightOneSubAndInv_holds : HeightOneSubAndInv := TaylorEvaluationLemmas.heightOneSubAndInv_aux

theorem FinPlace_holds : FinPlace := TaylorEvaluationLemmas.finPlace_proof

theorem finitePlaceAbsFacts_holds : FinitePlaceAbsFacts := TaylorEvaluationLemmas.finitePlaceAbsFacts_proof

end IsogenyEstimate.G
