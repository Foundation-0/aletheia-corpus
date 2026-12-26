/- Reading edition
Collects monotonicity of ideal height bounds and elementary logarithmic and scaled norm
inequalities, then combines place, descent and ideal inputs to prove the frame height
bounds over number fields.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.F.FormHeightBaseChangeInvariance
public import P.AbelianHeights.E.EmbeddingAveragesInTowers
public import P.AbelianHeights.D.DifferentialModelBaseChange
public import P.AbelianHeights.A.ArchimedeanLogNormFormula

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Module NumberField IsDedekindDomain Neron2
open scoped NNReal ENNReal nonZeroDivisors

namespace HeightComparison3

theorem exists_common_number_field_lift {K L₁ : Type} [Field K] [NumberField K] [Field L₁] [NumberField L₁] (a : K →+* AlgebraicNumbers3)
    (e : L₁ →+* AlgebraicNumbers3) (c : AlgebraicNumbers3) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (a₂ : L₂ →+* AlgebraicNumbers3)
      (i : K →+* L₂) (i₁ : L₁ →+* L₂) (c₀ : L₂), a₂.comp i = a ∧ a₂.comp i₁ = e ∧ a₂ c₀ = c := by
  let aQ := a.toRatAlgHom
  let ratAlgHom := e.toRatAlgHom
  haveI : FiniteDimensional ℚ aQ.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField aQ).toLinearEquiv
  haveI : FiniteDimensional ℚ ratAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ratAlgHom).toLinearEquiv
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  let F := aQ.fieldRange ⊔ ratAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ {c}
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance, algebraMap F AlgebraicNumbers3,
    a.codRestrict F.toSubfield fun x => (le_sup_left.trans le_sup_left : aQ.fieldRange ≤ F) ⟨x, rfl⟩,
    e.codRestrict F.toSubfield fun x => (le_sup_right.trans le_sup_left : ratAlgHom.fieldRange ≤ F) ⟨x, rfl⟩,
    ⟨c, (le_sup_right : IntermediateField.adjoin ℚ {c} ≤ F) (IntermediateField.mem_adjoin_simple_self ℚ c)⟩,
    ?_, ?_, rfl⟩
  · ext x; rfl
  · ext x; rfl

theorem formIdealHeightBound_mono {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : ImportedTopFormModel L K g} {H₁ H₂ : ℝ} (h : formIdealHeightBound m H₁) (hH : H₁ ≤ H₂) : formIdealHeightBound m H₂ := by
  obtain ⟨L₁, _, _, a, h⟩ := h
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, hI, hIs, hle⟩ := h L' K' b hb
  exact ⟨I, hI, hIs, hle.trans hH⟩

theorem log_bound_of_sq_mul_le_pow {x : ℝ≥0} {A A' : ℝ≥0∞} {r : ℕ} (hx : 0 < x) (hA : 0 < A) (hA' : A < ⊤) (hB : 0 < A')
    (hB' : A' < ⊤) (h : (x : ℝ≥0∞) ^ 2 * A' ≤ A ^ r) :
    2 * Real.log x + Real.log A'.toReal ≤ r * Real.log A.toReal := by
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top hA'.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h'
  have hAPos : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hA'.ne
  have hAPrimePos : 0 < A'.toReal := ENNReal.toReal_pos hB.ne' hB'.ne
  have hxpos : (0 : ℝ) < x := hx
  have hLogLe := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) hAPrimePos.ne', Real.log_pow, Real.log_pow] at hLogLe
  push_cast at hLogLe
  linarith

theorem one_le_scaled_norm_pow {x y : ℝ≥0} {N N' : ℝ≥0∞} {r : ℕ} (hx : x ≠ 0) (h1 : 1 ≤ (y : ℝ≥0∞) * N')
    (h : (x : ℝ≥0∞) * N' ≤ N ^ r) : 1 ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by
  have hxy : x⁻¹ * y * x = y := by rw [mul_comm x⁻¹ y, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  calc (1 : ℝ≥0∞) ≤ (y : ℝ≥0∞) * N' := h1
    _ = ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N') := by
      rw [← mul_assoc, ← ENNReal.coe_mul, hxy]
    _ ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by gcongr

end HeightComparison3

public theorem frame_height_bounds : FrameHeightBoundCriterion := by
  intro hEmb hLevel hNormAux hBase hGSize hIdealHeightBound K E F _ _ _ _ _ _ a ψ hClosed L E' F' _ _ _ _ _ _ b ψ' hClosure
    g g' r m m' c H hr hc hreg hRegular9 hRegular48 hloc hLocBound hbelow
  classical
  obtain ⟨L₁, _, _, a₁, hm'⟩ := hbelow
  obtain ⟨e₁, he₁⟩ := (hEmb L b).2.2.2 L₁ a₁
  obtain ⟨L₂, _, _, a₂, iK, i₁, c₀, hCompat, hi₁, hc₀⟩ := HeightComparison3.exists_common_number_field_lift a e₁ c
  obtain ⟨⟨K₂, _, _, _, hK₂⟩, hψ₂⟩ := (hLevel K E F a ψ hClosed).2 L₂ iK a₂ hCompat
  obtain ⟨ψ₂, hPsiSpec, hPsi2Comp, -⟩ := hψ₂ K₂ hK₂
  letI : Algebra K L₂ := iK.toAlgebra
  obtain ⟨m₂, hx₂, hf₂, ha₂⟩ := differential_model_base_change g K L₂ E K₂ (algebraMap E K₂) hK₂ m
  obtain ⟨hDescent, hGalois⟩ := formHeight_baseChange_invariant g K L₂ E K₂ (algebraMap E K₂) m m₂ hK₂ hx₂ hf₂ ha₂
  have hj : a₂.comp (i₁.comp a₁) = b := by rw [← RingHom.comp_assoc, hi₁, he₁]
  obtain ⟨⟨LExt, _, _, _, hExt4⟩, hUniv⟩ := (hLevel L E' F' b ψ' hClosure).2 L₂ (i₁.comp a₁) a₂ hj
  obtain ⟨psiExt, hPsiExt, hPsiExtEq, -⟩ := hUniv LExt hExt4
  obtain ⟨I, hI0, hISpec, hIProp⟩ := hm' L₂ LExt i₁ hExt4
  have hPsiPrimeAlg : ∀ e, psiExt (algebraMap E' LExt e) = ψ' e := fun e => congrArg (· e) hPsiExtEq
  have hPsiTwoAlg : ∀ e, ψ₂ (algebraMap E K₂ e) = ψ e := fun e => congrArg (· e) hPsi2Comp
  have hcZeroNe : c₀ ≠ 0 := by rintro rfl; exact hc (by rw [← hc₀, map_zero])
  have hCoordIndep : IsFiniteTranscendenceBasis2 L₂ (algebraMap E' LExt ∘ fun j => (m'.coord j : E')) := by
    rw [(hBase L₂ LExt F' a₂ psiExt hPsiExt g' 0 _).1]
    have h := (hBase L E' F' b ψ' hClosure g' 0 (fun j => (m'.coord j : E'))).1.mp ((hNormAux L E' g').1 m').1
    convert h using 1
    funext j
    simp [hPsiPrimeAlg]
  have hN := hGSize L₂ LExt F' a₂ psiExt hPsiExt g' (algebraMap E' LExt m'.coeff)
    (algebraMap E' LExt ∘ fun j => (m'.coord j : E')) I hCoordIndep hI0 (by rw [hISpec]; rfl)
  set J : FractionalIdeal (𝓞 L₂)⁰ L₂ := FractionalIdeal.spanSingleton (𝓞 L₂)⁰ c₀⁻¹ * I with hJDef2
  have hJNe : J ≠ 0 :=
    mul_ne_zero ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr (inv_ne_zero hcZeroNe)) hI0
  have hCover13 : ∀ s : FinitePlace5, ∃ d ∈ J, 1 ≤ s.v (a₂ d) *
      localFormNorm s (ψ₂ m₂.coeff) (fun j => ψ₂ (m₂.coord j)) ^ r := by
    intro s
    obtain ⟨c', hcMem, h1⟩ := hN s
    refine ⟨c₀⁻¹ * c', FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hcMem, ?_⟩
    have hx : s.v c ≠ 0 := (Valuation.ne_zero_iff s.v).mpr hc
    have hl := hloc s
    simp only [Function.comp_def, hPsiPrimeAlg] at h1
    simp only [hf₂, hx₂, hPsiTwoAlg]
    rw [map_mul, map_inv₀, hc₀, map_mul, map_inv₀]
    exact HeightComparison3.one_le_scaled_norm_pow hx h1 hl
  have hD := hIdealHeightBound L₂ K₂ F a₂ ψ₂ hPsiSpec g m₂ J r hJNe hr (hDescent.mpr hRegular48) hCover13
  refine HeightComparison3.formIdealHeightBound_mono (hGalois _ hD) ?_
  have hσ : ∀ σ : L₂ →+* ℂ, 2 * Real.log ‖σ c₀‖ +
      Real.log (m'.archSqNorm2 (σ.comp (i₁.comp a₁))).toReal ≤ r * Real.log (m.archSqNorm2 (σ.comp iK)).toReal := by
    intro σ
    obtain ⟨τ, hτ⟩ := (hEmb L₂ a₂).2.2.1 σ
    have h := hLocBound τ
    have hb : τ.comp b = σ.comp (i₁.comp a₁) := by rw [← hj, ← RingHom.comp_assoc, hτ]
    have ha : τ.comp a = σ.comp iK := by rw [← hCompat, ← RingHom.comp_assoc, hτ]
    have hcc : τ c = σ c₀ := by rw [← hc₀, ← hτ]; rfl
    rw [hb, ha, hcc] at h
    have hx : 0 < ‖σ c₀‖₊ := nnnorm_pos.mpr ((map_ne_zero σ).mpr hcZeroNe)
    have h' := HeightComparison3.log_bound_of_sq_mul_le_pow hx (hreg _).1 (hreg _).2 (hRegular9 _).1 (hRegular9 _).2 h
    rwa [coe_nnnorm] at h'
  have hsum : 2 * (∑ σ : L₂ →+* ℂ, Real.log ‖σ c₀‖) +
      ∑ σ : L₂ →+* ℂ, Real.log (m'.archSqNorm2 (σ.comp (i₁.comp a₁))).toReal ≤
      r * ∑ σ : L₂ →+* ℂ, Real.log (m.archSqNorm2 (σ.comp iK)).toReal := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hσ σ
  rw [arch_product_formula L₂ c₀ hcZeroNe] at hsum
  have hHeightEq : (∑ σ : L₂ →+* ℂ, Real.log (m'.archSqNorm2 (σ.comp (i₁.comp a₁))).toReal) / finrank ℚ L₂ =
      (∑ t : L →+* ℂ, Real.log (m'.archSqNorm2 t).toReal) / finrank ℚ L := by
    letI : Algebra L L₂ := (i₁.comp a₁).toAlgebra
    haveI : IsScalarTower ℚ L L₂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
    exact formHeightBaseChangeInvariant.avg_sum_embeddings_comp_eq (K := L) (L := L₂) fun t => Real.log (m'.archSqNorm2 t).toReal
  have hNormNe : (Algebra.norm ℚ c₀ : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hcZeroNe
  have hAbsNormNe : (FractionalIdeal.absNorm I : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
  have hLogNorm : Real.log (FractionalIdeal.absNorm J) =
      -Real.log |(Algebra.norm ℚ c₀ : ℝ)| + Real.log (FractionalIdeal.absNorm I) := by
    have hinv : Algebra.norm ℚ c₀⁻¹ = (Algebra.norm ℚ c₀)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ hcZeroNe, map_one])
    rw [hJDef2, map_mul, FractionalIdeal.absNorm_span_singleton, hinv, abs_inv, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_abs, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr hNormNe)) hAbsNormNe, Real.log_inv]
  have hArchComp : ∀ σ : L₂ →+* ℂ, m₂.archSqNorm2 σ = m.archSqNorm2 (σ.comp iK) := fun σ => ha₂ σ
  beta_reduce at hIProp
  rw [← Finset.sum_div] at hIProp
  simp only [hArchComp]
  rw [hLogNorm, ← Finset.sum_div]
  have hn₂ : (0 : ℝ) < finrank ℚ L₂ := by exact_mod_cast Module.finrank_pos
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hrPos : (0 : ℝ) < r := by exact_mod_cast hr
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m.archSqNorm2 (σ.comp iK)).toReal) = S at hsum ⊢
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m'.archSqNorm2 (σ.comp (i₁.comp a₁))).toReal) = T₂ at hsum hHeightEq
  generalize (∑ t : L →+* ℂ, Real.log (m'.archSqNorm2 t).toReal) = T at hHeightEq hIProp
  generalize Real.log |(Algebra.norm ℚ c₀ : ℝ)| = N₂ at hsum ⊢
  generalize Real.log (FractionalIdeal.absNorm I : ℝ) = logShift at hIProp ⊢
  generalize (finrank ℚ L₂ : ℝ) = n₂ at hn₂ hHeightEq hIProp ⊢
  generalize (finrank ℚ L : ℝ) = scaleRatio2 at hDegPos hHeightEq hIProp
  generalize (r : ℝ) = rr at hrPos hsum ⊢
  have hT : T₂ = n₂ * (T / scaleRatio2) := by rw [← hHeightEq]; field_simp
  have key : -((-N₂ + logShift) / rr + S / 2) / n₂ ≤ -(logShift / n₂ + T / 2 / scaleRatio2) / rr := by
    rw [div_le_div_iff₀ hn₂ hrPos]
    have e1 : ((-N₂ + logShift) / rr + S / 2) * rr = -N₂ + logShift + rr * S / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hrPos.ne']; ring
    have e2 : (logShift / n₂ + T / 2 / scaleRatio2) * n₂ = logShift + T₂ / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hn₂.ne', hT]; ring
    rw [neg_mul, neg_mul, e1, e2]
    linarith
  have h2 := div_le_div_of_nonneg_right hIProp hrPos.le
  linarith

end ArithmeticCore.AbelianHeights2.Dual
