/- Reading edition
Constructs prime-indexed profiles bounded by three with a prescribed scaled excess on
supported primes and a single layer approximation error of 700/S.
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.C.CongruenceAndMonotonicityOfBoundPredicate
public import P.AuxiliaryBounds.S.SingleLayerHasFromIndependentPair
public import P.AuxiliaryBounds.S.ShearedPairEstimateAssembly
public import P.AuxiliaryBounds.S.ShiftedLiftResidueApproximation
public import P.AuxiliaryBounds.N.NormalizedAsymmetricTentWeight
public import P.AuxiliaryBounds.C.CutOutEnergyIdentity
public import P.AuxiliaryBounds.D.DigitFiltrationSplittingAtPrimes
public import P.AuxiliaryBounds.S.ScaledCutProfileIdentity
public import P.AuxiliaryBounds.S.SampleShearConfiguration

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.Locality ZeroEstimates.Field

set_option maxHeartbeats 800000 in
theorem Setup2.exists_bounded_single_layer_profiles (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 2 ≤ xVal2 → Real.log S ≤ xVal2 → (∀ P ∈ ω.S, Real.log P ≤ xVal2) →
    xVal2 ^ c ≤ S → 100 * xVal2 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ xVal2 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) β (fun _ => q₁) (l * xVal2 ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * normalizedTent η (μ / l)).toNNReal) ∧
      w.Has2 ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) β (fun _ => q₁) (l * xVal2 ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := Setup2.exists_two_shear_estimate L c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω β S G xVal2 l η q₁ _ U hreg hcLarge hL hSL hPL hLc hLogLeS hSl hGScale hScaleLower hScaleUpper2 hη hEtaAux hEtaL hl hP hPrimePowLeQ hMeasSet hStepLe hStepAux h
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hlPos : (0 : ℝ) < l := by linarith
  have hSNonempty : ω.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ω.weightSum3
    rw [hemp, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀, hPrimeMax⟩ := ω.S.exists_max_image (fun P => (P : ℕ)) hSNonempty
  set scaleCeil : ℕ := ⌈4 * ((P₀ : ℕ) : ℝ) * S ^ 20⌉₊ with hSecondDenomLower
  have hScaleLeCeil : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ scaleCeil := by
    intro P hP'
    have h1 : ((P : ℕ) : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast hPrimeMax P hP'
    have hSPowBound2 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h2 : 4 * ((P : ℕ) : ℝ) * S ^ 20 ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 := by
      apply mul_le_mul_of_nonneg_right _ hSPowBound2
      linarith
    exact h2.trans (Nat.le_ceil _)
  have hScaleCeilPos : 0 < scaleCeil := by
    have := hScaleLeCeil P₀ hP₀
    have hSevenLeMaxPrime : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hP P₀ hP₀).1
    have : (0 : ℝ) < scaleCeil := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  haveI : NeZero scaleCeil := ⟨hScaleCeilPos.ne'⟩
  have hCeilMulPowLeQ : (scaleCeil : ℝ) * S ^ 40 ≤ q₁ := by
    have h1 : (scaleCeil : ℝ) ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := hPrimePowLeQ P₀ hP₀
    have hP1 : (1 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P₀ hP₀).1; omega : 1 ≤ (P₀ : ℕ))
    have hOneLeSPowForty : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
    have hSPowBound2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    calc (scaleCeil : ℝ) * S ^ 40 ≤ (4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1) * S ^ 40 := by gcongr
      _ = 4 * (((P₀ : ℕ) : ℝ) * S ^ 60) + S ^ 40 := by ring
      _ ≤ 100 * ((P₀ : ℕ) : ℝ) * S ^ 60 := by
        have hSPowSixtyLower : S ^ 40 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hPowLePrimeMulPow : S ^ 60 ≤ ((P₀ : ℕ) : ℝ) * S ^ 60 := le_mul_of_one_le_left (by positivity) hP1
        nlinarith
      _ ≤ q₁ := h2
  obtain ⟨X, Y, hXY, hXYAux⟩ := exists_nondegenerate_local_pair (D := w.D) q₁ scaleCeil
  have hExistsGammaPair : ∀ P ∈ ω.S, ∃ weight10 γ₂ : ℝ → ℝ≥0, Measurable weight10 ∧ Measurable γ₂ ∧ (∀ μ, (weight10 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), weight10 μ - PrimeCoordinates.doubleLowerThreshold η l = PrimeCoordinates.energy η l μ) ∧
      ∀ e₁ e₂ : SampleDomain → ZMod (P : ℕ), Uniform2 (pair2 e₁ e₂) →
        hDataZ (P : ℕ) (fun i => ((interpolationNodes i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.toBase5.digitCone P U fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.toBase5.residueDigitFiltration P weight10 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.toBase5.residueDigitFiltration P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.toBase5.exists_digit_filtration_split (hP P hP').1 (w.toBase5.uniform_zilber_pink_of_reduction.1 P) hη hEtaAux hl (hP P hP').2 hMeasSet hStepLe hStepAux
  choose! weight10 γ₂ hγ using hExistsGammaPair
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => cut2 (P : ℕ) (weight10 P) μ / l.toNNReal) else 0
    with hF4
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => cut2 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with hgDef
  have hTransformMeasurable : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (cut2 (P : ℕ) γ) := by
    intro P γ hGammaMeasurable2
    unfold cut2
    rw [w.toBase5.uniform_zilber_pink_of_reduction.1 P]
    exact hGammaMeasurable2.indicator measurableSet_Ioo
  have hTransformBound : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, (∀ μ, (γ μ : ℝ) ≤ 3 * l) → ∀ μ,
      ((cut2 (P : ℕ) γ μ / l.toNNReal : ℝ≥0) : ℝ) ≤ 3 := by
    intro P γ hGammaBounded μ
    have hc : (cut2 (P : ℕ) γ μ : ℝ) ≤ 3 * l := by
      unfold cut2
      by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hGammaBounded μ
      · rw [Set.indicator_of_notMem h]; simp; linarith
    rw [NNReal.coe_div, Real.coe_toNNReal _ hlPos.le, div_le_iff₀ hlPos]
    linarith
  have hfm : ∀ P, Measurable (f P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [hF4, hP', if_true]
      exact ((hTransformMeasurable P _ (hγ P hP').1).div_const _)
    · simp only [hF4, hP', if_false]
      exact measurable_const
  have hgm : ∀ P, Measurable (g P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [hgDef, hP', if_true]
      exact ((hTransformMeasurable P _ (hγ P hP').2.1).div_const _)
    · simp only [hgDef, hP', if_false]
      exact measurable_const
  have hfb : ∀ P μ, (f P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [hF4, hP', if_true]
      exact hTransformBound P _ (hγ P hP').2.2.1 μ
    · simp only [hF4, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hgb : ∀ P μ, (g P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [hgDef, hP', if_true]
      exact hTransformBound P _ (hγ P hP').2.2.2.1 μ
    · simp only [hgDef, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * normalizedTent η (μ / l)).toNNReal := by
    intro P hP' μ
    simp only [hF4, hP', if_true]
    exact cut_out_div_sub_eq_energy_profile (w.toBase5.uniform_zilber_pink_of_reduction.1 P) hη hEtaAux hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
  refine ⟨f, hfm, hfb, hf, ?_⟩
  have hTransformProperties : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → (∀ μ, (γ μ : ℝ) ≤ 3 * l) →
      isAdmissibleWeight (P : ℕ) γ ∧ isAdmissibleWeight (P : ℕ) (cut2 (P : ℕ) γ) := by
    intro P γ hGammaMeasurable2 hGammaBounded
    have hb : ∀ μ, γ μ ≤ (3 * l).toNNReal := fun μ => (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hGammaBounded μ)
    have hcb : ∀ μ, cut2 (P : ℕ) γ μ ≤ (3 * l).toNNReal := by
      intro μ
      unfold cut2
      by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hb μ
      · rw [Set.indicator_of_notMem h]; exact zero_le
    exact ⟨⟨hGammaMeasurable2, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩,
      ⟨hTransformMeasurable P γ hGammaMeasurable2, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hcb μ⟩⟩⟩
  have hln : ∀ P : Nat.Primes, ∀ (e₁ e₂ : SampleDomain → ZMod (P : ℕ)) (c : ℕ), Uniform2 (pair2 e₁ e₂) →
      Uniform2 (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) := by
    intro P e₁ e₂ c he
    haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
    have h2 : (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) = AuxiliaryTheory.PrimeCoordinates.scaledCombination e₁ e₂ (c : ℤ) := by
      funext ω
      simp [AuxiliaryTheory.PrimeCoordinates.scaledCombination]
    rw [h2]
    exact Branch2.nondegenerate_line_point_pair he _
  have hfg : ∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : SampleDomain → ZMod (P : ℕ), Uniform2 (pair2 e₁ e₂) →
        hDataZ (P : ℕ) (fun i => ((interpolationNodes i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.toBase5.digitCone P U fun ω => e₁ ω + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.toBase5.digitCone P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.toBase5.digitCone P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨hGammaOneMeas, hGammaTwoMeas, hGammaOneBound, h2b, -, hReduction⟩ := hγ P hP'
    obtain ⟨pOne, hFirstTransformAux⟩ := hTransformProperties P _ hGammaOneMeas hGammaOneBound
    obtain ⟨p2, hSecondTransformAux⟩ := hTransformProperties P _ hGammaTwoMeas h2b
    have hNondegenerateSix : Uniform2 (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have hNondegenerateTwo : Uniform2 (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [hF4, hgDef, hP', if_true]
    rw [smul_box, w.toBase5.rescale_cut_eq (hP P hP').1 (w.toBase5.uniform_zilber_pink_of_reduction.1 P) hlPos pOne hFirstTransformAux hNondegenerateSix,
      w.toBase5.rescale_cut_eq (hP P hP').1 (w.toBase5.uniform_zilber_pink_of_reduction.1 P) hlPos p2 hSecondTransformAux hNondegenerateTwo]
    exact hReduction e₁ e₂ he
  have hLPowCTwoLeS : xVal2 ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have hCTwoResult := hc₂ w ω β S G xVal2 l η q₁ scaleCeil U X Y f g hreg hcLarge hL hSL hPL hLPowCTwoLeS hLogLeS hSl hGScale hScaleLower hScaleUpper2 hη hEtaAux hl hP
    hPrimePowLeQ hScaleLeCeil hCeilMulPowLeQ hXY hMeasSet hStepLe hfg h
  have hLLeS : xVal2 ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have hLogPLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans hLLeS
  have hSizeParams : w.SizeParams ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨hScaleUpper2, fun P hP' => ?_⟩
    have := hPrimePowLeQ P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have hSPowBound2 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have hDataZ : Uniform2 (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o) := nondegenerate_shift_mul (w.galoisConjugateBasis β) hXY 6
  have hV₂ : Loc (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 2 * w.galoisIntegerLift β Y o)) := loc_lift_shift_mul (w.galoisConjugateBasis β) hXYAux 2
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hBase : ∀ h : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (h P)) → (∀ P μ, (h P μ : ℝ) ≤ 3) →
      HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (h P)) := by
    intro h hm hb
    refine ⟨fun P _ => ⟨fun _ => isDecreasingProfile_singleLayer (hm P) ⟨3, fun μ => ?_⟩, fun _ m μ => ?_⟩, ?_,
      fun P hP' => by simpa using hLogPLeS P hP'⟩
    · have := hb P μ
      exact_mod_cast this
    · show ((singleLayerProfile (h P) m μ : ℝ≥0) : ℝ) ≤ S
      by_cases hm0 : m = 0
      · simp only [singleLayerProfile, hm0, if_true]
        linarith [hb P μ]
      · simp only [singleLayerProfile, hm0, if_false, Pi.zero_apply, NNReal.coe_zero]
        linarith
    · simp only [Fintype.card_unit, Nat.cast_one]
      exact hS1
  have hBaseF : HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) := hBase f hfm hfb
  have hBaseG : HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (g P)) := hBase g hgm hgb
  have hst : HasUniformProfileBounds ω S 1
      (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P))) := by
    refine ⟨fun P hP' => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP' => by simpa using hLogPLeS P hP'⟩
    · cases α with
      | inl a => exact (hBaseF.1 P hP').1 a
      | inr a => exact (hBaseG.1 P hP').1 a
    · cases α with
      | inl a => exact (hBaseF.1 P hP').2 a m μ
      | inr a => exact (hBaseG.1 P hP').2 a m μ
    · simp; linarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1)),
      w.Bounds5 P 1 (tau2 S) (Sum.elim E E')
        (Sum.elim (fun _ => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o))
          (fun _ => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 2 * w.galoisIntegerLift β Y o))) ∧
        Indep (fun o α => E' α o)
          (pair2 (fun o (_ : Unit) => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o) o) (fun o α => E α o)) := by
    intro P hP'
    have hSp : P ∈ w.SubFamily := hreg.2.1 hP'
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨by simpa using P.2.ne_zero⟩
    have hm₁ : (P : ℕ) ^ 1 ≤ q₁ := by
      have h := hPrimePowLeQ P hP'
      have hSPowSixtyLower : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ q₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ q₁)
    have hPrimePowOneLeCeil : (P : ℕ) ^ 1 ≤ scaleCeil := by
      have h := hScaleLeCeil P hP'
      have hSPowBound2 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ scaleCeil := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ scaleCeil)
    set ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ 1) := w.reduction_exists P hSp 1 with hRhoDef
    have hrd : ∀ a, w.primePowerReduction P 1 a = ρ a := fun a => w.prime_power_reduction_eq_of_mem hSp 1 a
    have hρ : ∃ j, IsUnit (ρ (w.galoisConjugateBasis β j)) := by
      obtain ⟨j, hj⟩ := w.exists_is_unit_basis_image hSp β 1
      exact ⟨j, by rw [← hrd]; exact hj⟩
    obtain ⟨E₆, E', hu, hi, hESixProp, hEPrimeProp⟩ := exists_residue_approx_shift_six (w.galoisConjugateBasis β) hXY ρ hρ hm₁ hPrimePowOneLeCeil
    have hQRealPos : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hScaleCeilRealPos : (0 : ℝ) < scaleCeil := by exact_mod_cast hScaleCeilPos
    have hSPowTwentyPos : (0 : ℝ) < S ^ 20 := by positivity
    have ht : tau2 S = (S ^ 20)⁻¹ := by unfold tau2; rw [inv_pow]
    have hPrimePowOneCast : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have b₁ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 100 := by
      rw [hPrimePowOneCast, div_le_iff₀ hQRealPos]
      have h := hPrimePowLeQ P hP'
      have hOneLeSPowForty : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
      have hInvPowPrimeProduct : (S ^ 20)⁻¹ / 100 * (100 * ((P : ℕ) : ℝ) * S ^ 60) = ((P : ℕ) : ℝ) * S ^ 40 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 100)
      have hPrimeLePrimeMulPow : ((P : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) * S ^ 40 := le_mul_of_one_le_right (by linarith) hOneLeSPowForty
      linarith
    have b₂ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / scaleCeil ≤ (S ^ 20)⁻¹ / 4 := by
      rw [hPrimePowOneCast, div_le_iff₀ hScaleCeilRealPos]
      have h := hScaleLeCeil P hP'
      have hSPowTwentyIdentity : (S ^ 20)⁻¹ / 4 * (4 * ((P : ℕ) : ℝ) * S ^ 20) = ((P : ℕ) : ℝ) := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 4)
      linarith
    have b₃ : 12 * (Fintype.card w.D : ℝ) * (scaleCeil : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ hQRealPos]
      have hd : (Fintype.card w.D : ℝ) ≤ S := hreg.card_le_pow_two_of_fixed_squares
      have hInvPowCeilProduct : (S ^ 20)⁻¹ / 2 * ((scaleCeil : ℝ) * S ^ 40) = (scaleCeil : ℝ) * S ^ 20 / 2 := by
        field_simp
      have hTwentyFourLeSPow : (24 : ℝ) ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have hSPowTwentyIdentity : S ^ 20 = S * S ^ 19 := by ring
      have hTwentyFourSLeSPow : 24 * S ≤ S ^ 20 := by rw [hSPowTwentyIdentity]; nlinarith
      have := mul_le_mul_of_nonneg_left hCeilMulPowLeQ (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      calc 12 * (Fintype.card w.D : ℝ) * (scaleCeil : ℝ) ≤ 12 * S * scaleCeil := by gcongr
        _ ≤ (scaleCeil : ℝ) * S ^ 20 / 2 := by nlinarith
        _ ≤ (S ^ 20)⁻¹ / 2 * q₁ := by rw [← hInvPowCeilProduct]; exact this
    have hτ : prob (fun ω => E₆ ω ≠ ρ (lift2 (w.galoisConjugateBasis β) (shiftByElement (w.galoisConjugateBasis β) (X ω) (6 * lift2 (w.galoisConjugateBasis β) (Y ω))))) +
        prob (fun ω => E' ω ≠ ρ (lift2 (w.galoisConjugateBasis β) (Y ω))) + 12 * Fintype.card w.D * (scaleCeil : ℝ) / q₁ ≤ tau2 S := by
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    obtain ⟨hH, hI⟩ := residueApprox_two_with_indep (w.galoisConjugateBasis β) hXY (hP P hP').1 ρ hu hi hτ
    have h2 : (((2 : ℕ) : ℤ) : 𝓞 L) = 2 := by norm_num
    simp only [h2] at hH
    refine ⟨fun _ => E₆, fun _ o => E₆ o - 4 * E' o, ?_, hI⟩
    unfold Setup2.Bounds5
    refine ⟨hH.1, fun α => ?_⟩
    simp only [hrd]
    cases α with
    | inl a => exact hH.2 (Sum.inl a)
    | inr a => exact hH.2 (Sum.inr a)
  have hGNonneg : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have hOneLeLPowCTwo : (1 : ℝ) ≤ xVal2 ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * xVal2 ^ c₂ ≤ G := by
    have h1 : l * xVal2 ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left hLPowCTwoLeS hlPos.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hSl
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 hlPos.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have hRegularityResult := Setup2.has_of_two_component_approx hreg hSizeParams hDataZ hV₂ hBaseF hst hind hB he hCTwoResult
  refine hRegularityResult.mono ?_ ?_
  · have hSPowThirtyLeL : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * xVal2 ^ c₂ := le_trans hSPowThirtyLeL (le_mul_of_one_le_right hlPos.le hOneLeLPowCTwo)
    have h2 : l * xVal2 ^ c₂ * 2 ≤ l * xVal2 ^ c₂ * xVal2 := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * xVal2 ^ (c₂ + 1) = l * xVal2 ^ c₂ * xVal2 := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end ZeroEstimates.Field.Quantitative2
