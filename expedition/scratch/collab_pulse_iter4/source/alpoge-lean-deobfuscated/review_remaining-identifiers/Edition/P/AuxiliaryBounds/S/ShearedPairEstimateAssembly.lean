/- Reading edition
Verifies arithmetic error bounds and properties of three sample shear matrices, then
combines them to prove an estimate for profiles evaluated on sheared pairs X + 6Y and X +
2Y.
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
public import P.AuxiliaryBounds.S.SixfoldShearProfileEstimate
public import P.AuxiliaryBounds.N.NumberFieldShearResidueBounds
public import P.AuxiliaryBounds.A.ApproximationErrorAmplification
public import P.AuxiliaryBounds.N.NumberFieldRationalApproximation
public import P.AuxiliaryBounds.M.MatrixSupportFiberApproximation
public import P.AuxiliaryBounds.F.FieldIntegerStepRescaling
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.S.ShiftedLiftResidueApproximation
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.S.SamplingParameterEstimates
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

attribute [-instance] AuxiliaryTheory.GrowthScaleModels.instFactPrimeValNat_p

set_option maxHeartbeats 800000


private theorem sum_errors_le_tau {S p a b q₁ modBound d : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (hDPos8 : 0 < modBound)
    (ha : a ≤ p / q₁) (hb : b ≤ p / modBound) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (hSecondDenomLower : 4 * p * S ^ 20 ≤ modBound)
    (hQLarge3 : modBound * S ^ 40 ≤ q₁) (hPowDvdPow : 0 ≤ d) (hd : d ≤ S) : a + b + 12 * d * modBound / q₁ ≤ tau2 S := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hu0 : 0 < S ^ 20 := by positivity
  have hQ1Pos : 0 < q₁ := lt_of_lt_of_le (by positivity) hQLarge3
  have hTauEq : tau2 S = 1 / S ^ 20 := by unfold tau2; rw [inv_pow, one_div]
  have hS20LeS60 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ hS1 (by norm_num)
  have h1 : p / q₁ ≤ 1 / (100 * S ^ 20) := by
    rw [div_le_div_iff₀ hQ1Pos (by positivity)]
    have : 100 * p * S ^ 20 ≤ 100 * p * S ^ 60 := mul_le_mul_of_nonneg_left hS20LeS60 (by positivity)
    linarith
  have h2 : p / modBound ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ hDPos8 (by positivity)]
    linarith
  have hFortyEightLe : 48 ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num : (19 : ℕ) ≠ 0))
  have h3 : 12 * d * modBound / q₁ ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ hQ1Pos (by positivity)]
    have hS40Eq : S ^ 40 = S * S ^ 19 * S ^ 20 := by ring
    have hMainLe : 48 * d * S ^ 20 ≤ S * S ^ 19 * S ^ 20 := by
      have : 48 * d ≤ S * S ^ 19 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hu0.le
    have hMulLe : modBound * (48 * d * S ^ 20) ≤ modBound * S ^ 40 := by
      rw [hS40Eq]; exact mul_le_mul_of_nonneg_left hMainLe hDPos8.le
    nlinarith
  have h4 : 1 / (100 * S ^ 20) + 1 / (4 * S ^ 20) + 1 / (4 * S ^ 20) ≤ 1 / S ^ 20 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) hu0]
    nlinarith
  rw [hTauEq]
  linarith

private theorem three_shear_cost_le {xVal2 l R supportedSet : ℝ} {c₀ : ℕ} (hL : 2 ≤ xVal2) (hl : 2 ≤ l)
    (hLogLe38 : Real.log l ≤ xVal2) (hSizePos2 : 0 ≤ R) (hR : R ≤ 41 * xVal2) (hc0 : 0 ≤ supportedSet) (hc : supportedSet ≤ xVal2) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * xVal2 ^ c₀) +
      4 * supportedSet * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * xVal2 ^ (c₀ + 41) := by
  have h := ZeroEstimates.SamplingBounds.weighted_sum_le_pow_succ (c₀ := c₀) hL hl hLogLe38 hSizePos2 hR
  set A : ℝ := ∑ _v : Fin 3, l * (l * xVal2 ^ c₀) with hA
  set X : ℝ := (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))
    with hX
  have hlPos2 : 0 < l := by linarith
  have hANonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hXNonneg : 0 ≤ X := by
    refine mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)
    push_cast
    nlinarith
  have hOneLeL4 : 1 ≤ xVal2 := by linarith
  have e1 : 4 * supportedSet * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4 * supportedSet * X := by rw [hX]; ring
  have e2 : 4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4000 * X := by rw [hX]; ring
  rw [e2] at h
  rw [e1]
  have hk : (0 : ℝ) ≤ (l⁻¹.toNNReal : ℝ) := NNReal.coe_nonneg _
  have hb : A + 4 * supportedSet * X ≤ xVal2 * (A + 4000 * X) := by nlinarith
  calc (l⁻¹.toNNReal : ℝ) * (A + 4 * supportedSet * X) ≤ (l⁻¹.toNNReal : ℝ) * (xVal2 * (A + 4000 * X)) :=
        mul_le_mul_of_nonneg_left hb hk
    _ = xVal2 * ((l⁻¹.toNNReal : ℝ) * (A + 4000 * X)) := by ring
    _ ≤ xVal2 * (l * xVal2 ^ (c₀ + 40)) := mul_le_mul_of_nonneg_left h (by linarith)
    _ = l * xVal2 ^ (c₀ + 41) := by ring

private theorem sample_shears_properties2 (L : Type) [Field L] [NumberField L] :
    (∀ v : Fin 3, ((ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 =>
        (ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L) 0 0 *
            (ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v')).map (Int.cast : ℤ → 𝓞 L) 0 1 -
          (ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L) 0 1 *
            (ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v')).map (Int.cast : ℤ → 𝓞 L) 0 0 ≠ 0) ∧
      (∀ (v : Fin 3) (i j : Fin 2),
        NumberField.house ((((ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L) i j : 𝓞 L)) : L) ≤
          ((6 : ℕ) : ℝ)) ∧
      (∀ v : Fin 3, (ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L) 0 0 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : 𝓞 L) +
        (ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L) 0 1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : 𝓞 L) ≠ 0) := by
  obtain ⟨hDetOne5, hap, hH, -, hoff, -⟩ := ZeroEstimates.ShearApproximation2.sample_shears_properties
  refine ⟨fun v => ?_, fun v v' hRel => ?_, fun v i j => ?_, fun v => ?_⟩
  · rw [show (ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L) =
      (Int.castRingHom (𝓞 L)).mapMatrix (ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v)) from rfl, ← RingHom.map_det, hDetOne5 v, map_one]
  · have h := hap hRel
    simp only [Matrix.map_apply]
    exact_mod_cast h
  · simp only [Matrix.map_apply]
    rw [show (((ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v) i j : ℤ) : 𝓞 L) : L) = ((ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v) i j : ℤ) : L) by
      push_cast; rfl, NumberField.house_intCast]
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [ZeroEstimates.ShearApproximation2.shearMatrix5, interpolationNodes] <;> norm_num
  · have h := hoff v
    simp only [Matrix.map_apply]
    exact_mod_cast h

theorem Setup2.exists_two_shear_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 l η : ℝ) (q₁ modBound : ℕ)
    [NeZero q₁] [NeZero modBound] (U : ℝ → ℝ≥0) (X : SampleDomain → ResidueVector w.D q₁) (Y : SampleDomain → ResidueVector w.D modBound)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 2 ≤ xVal2 → Real.log S ≤ xVal2 → (∀ P ∈ ω.S, Real.log P ≤ xVal2) →
    xVal2 ^ c ≤ S → 100 * xVal2 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ modBound) →
    (modBound : ℝ) * S ^ 40 ≤ q₁ → Uniform2 (pair2 X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : SampleDomain → ZMod (P : ℕ), Uniform2 (pair2 e₁ e₂) →
        hDataZ (P : ℕ) (fun i => ((interpolationNodes i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.toBase5.digitCone P U fun o => e₁ o + ((interpolationNodes v : ℕ) : ZMod (P : ℕ)) * e₂ o) 6 =
          l.toNNReal • (w.toBase5.digitCone P (f P) (fun o => e₁ o + 6 * e₂ o) ⊞₂
            w.toBase5.digitCone P (g P) (fun o => e₁ o + 2 * e₂ o))) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) β (fun _ => q₁) (l * xVal2 ^ c₀) (200 / S) →
    w.HasWeightedApprox ω S 1 (fun P => Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
      (Sum.elim (fun _ => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o))
        (fun _ => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 2 * w.galoisIntegerLift β Y o)))
      (l * xVal2 ^ c) (650 / S) := by
  refine ⟨c₀ + 41, ?_⟩
  intro w ω β S G xVal2 l η q₁ modBound _ _ U X Y f g hreg hcLarge hL2 hLogSLe hLogP hLc hLogLeS hSl hGScale hScaleLower hScaleUpper hEta hEtaEstimate hLogTwo hPIn
    hq₁ hSecondDenomLower hGammaLe15 hXY hUMeasurable hUnitNondegenerate hfg hLocal39
  obtain ⟨hHundredLeS, hSLeG, hLogLe, hGPowLeLambda⟩ := id hreg.1
  have hω : w.Support2 ω := hreg.2.1
  have hDimLeS : w.supportedSet ≤ S := Setup2.GrowthScale.scale_le_S w hreg
  have hCardLeS : (Fintype.card w.D : ℝ) ≤ S := Setup2.GrowthScale.card_le_pow_two_of_fixed_squares w hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hlPos2 : 0 < l := by linarith
  have hOneLeL4 : 1 ≤ xVal2 := by linarith
  have hSqrtSLeS : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have hBoundLeS : xVal2 ≤ S := by linarith
  have hFortyThousandLeS : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have hSLeS60 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have hSLeL : S ≤ l := hSLeS60.trans hSl
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have hLogLe38 : Real.log l ≤ xVal2 := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(hPIn P₀ hP₀).2]
    exact (Real.log_le_log hlPos2 h1).trans (hLogP P₀ hP₀)
  have hLogPLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (hLogP P hP).trans hBoundLeS
  have hn3 : ∀ v : Fin 3, interpolationNodes v ≤ 6 := by
    intro v; fin_cases v <;> simp [interpolationNodes]
  have hPrimeData : ∀ P : Nat.Primes, ∃ E₆ E' : SampleDomain → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → Uniform2 (pair2 E₆ E') ∧
      Indep E' (pair2 (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o)) E₆) ∧
      prob (fun o => E₆ o ≠ w.primePowerReduction P 1 (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o) o)) +
        prob (fun o => E' o ≠ w.primePowerReduction P 1 (w.galoisIntegerLift β Y o)) + 12 * Fintype.card w.D * (modBound : ℝ) / q₁ ≤ tau2 S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have hSp : P ∈ w.SubFamily := hω hP
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have hPNonneg : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have hOneLeS60 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have hOneLeS20 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have hPLeQ1 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have hPLeQ : (P : ℕ) ^ 1 ≤ modBound := by
        have h1 := hSecondDenomLower P hP
        have h2 : (P : ℝ) ≤ modBound := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨j, hj⟩ := w.exists_is_unit_basis_image hSp β 1
      obtain ⟨fieldElem, A', hu, hi, hFieldProp, h'⟩ := ZeroEstimates.Field.exists_residue_approx_shift_six (w.galoisConjugateBasis β) hXY (w.reduction_exists P hSp 1)
        ⟨j, by rw [← w.prime_power_reduction_eq_of_mem hSp]; exact hj⟩ hPLeQ1 hPLeQ
      have hDPos8 : (0 : ℝ) < modBound := by
        have : (0 : ℕ) < modBound := Nat.pos_of_ne_zero (NeZero.ne modBound)
        exact_mod_cast this
      refine ⟨fieldElem, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at hFieldProp h'
      simp only [← w.prime_power_reduction_eq_of_mem hSp] at hFieldProp h'
      exact sum_errors_le_tau hHundredLeS hPNonneg hDPos8 hFieldProp h' (hq₁ P hP) (hSecondDenomLower P hP) hGammaLe15 (by positivity) hCardLeS
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using hPrimeData
  have hRegular : HasUniformProfileBounds ω S 1 fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U :=
    ZeroEstimates.ShearApproximation2.isBoundedBy_singleLayer (γ := fun _ => U) hS1 hS1 hLogPLeS fun _ _ => ⟨hUMeasurable, fun μ => by exact_mod_cast hUnitNondegenerate μ⟩
  have hTriple : ∀ v : Fin 3, ∃ (y : w.W.M.F) (degree5 : Nat.Primes → ℝ),
      w.IsRat y (20 * √xVal2 * √(1 + Real.log (√xVal2 * S)) + 2) (l * xVal2 ^ c₀) ∧ (∀ P, 0 ≤ degree5 P) ∧
      ∑ P ∈ ω.S, ω.w P * degree5 P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1),
        w.Bounds5 P 1 (tau2 S) E (fun _ => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => (((interpolationNodes v : ℕ) : ℤ) : 𝓞 L) * w.galoisIntegerLift β Y o)) →
        dist (w.reduce2 P y) (w.toBase5.coneSum2 P 1 (fun (_ : Unit) => singleLayerProfile U) E) ≤ degree5 P := by
    intro v
    have hV := hLocal39 (fun _ => w.shiftByIntegralVector β X fun o => (((interpolationNodes v : ℕ) : ℤ) : 𝓞 L) * w.galoisIntegerLift β Y o)
      (ZeroEstimates.ShearApproximation2.nondegenerate_const_index (ShearApproximation2.nondegenerate_shear hXY _))
    have ht : w.ShiftChainCondition ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U)
        (fun _ => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => (((interpolationNodes v : ℕ) : ℤ) : 𝓞 L) * w.galoisIntegerLift β Y o)) :=
      ShearApproximation2.shift_chain_of_primewise_bounds hRegular (fun _ => ShearApproximation2.loc_integer_lift_shear hXY.1 _) fun P hP =>
        ⟨_, ShearApproximation2.shear_bounds_of_six hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (interpolationNodes v) (hn3 v)⟩
    have hNondegPrime : ∀ P ∈ ω.S, ∀ E : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1), (Uniform2 fun o α => E α o) →
        norm2 (w.toBase5.coneSum2 P 1 ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) P) E) ≤ √xVal2 := by
      intro P hP E hENondeg
      have h := w.toBase5.norm_cone_sum_le P (hPIn P hP).1 (fun _ => isDecreasingProfile_singleLayer hUMeasurable ⟨1, hUnitNondegenerate⟩) (ϱ := 1)
        (fun _ μ _ => by simp [singleLayerProfile, hUnitNondegenerate μ]) hENondeg
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (hLogP P hP)
    have hν : 1 ≤ √xVal2 := Real.one_le_sqrt.mpr hOneLeL4
    have hSqrtLeS2 : √xVal2 ≤ S ^ 2 := by
      have h1 : √xVal2 ≤ xVal2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.truncate2 hreg ht he hν hSqrtLeS2 hNondegPrime
  choose y degree5 hyR hErrorNonneg19 hfe hfd using hTriple
  obtain ⟨radius, hR'⟩ := ZeroEstimates.SamplingBounds.sqrt_log_radius_bounds (S := S) hL2 hS1 hLogSLe
  set R' : ℝ := 20 * √xVal2 * √(1 + Real.log (√xVal2 * S)) + 2 with hRPrimeDef2
  have hRatY : ∀ v, w.IsRat (l.toNNReal • y v) (l * R') (l * (l * xVal2 ^ c₀)) := by
    intro v
    have h := IsRat.smul4 (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ hlPos2.le] at h
  obtain ⟨hDetOne5, hap, hH, hoff⟩ := sample_shears_properties2 L
  obtain ⟨-, -, -, hp, -, hLast⟩ := ZeroEstimates.ShearApproximation2.sample_shears_properties
  have hSLeG2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans hSLeG
  have hHundredLeG : 100 ≤ G := by linarith
  have hDimLeG : w.supportedSet ≤ G := hDimLeS.trans hSLeG2
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans hSLeG)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have hLogSixLeG : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have hL4Eq : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) hlPos2.le
    push_cast
    nlinarith
  have hPowLeL : xVal2 ^ c₀ ≤ l := (pow_le_pow_right₀ hOneLeL4 (by omega : c₀ ≤ c₀ + 41)).trans (hLc.trans hSLeL)
  have hB : ∑ _v : Fin 3, l * (l * xVal2 ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * xVal2 ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowLeL hlPos2.le) hlPos2.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ hOneLeG (by norm_num)).trans hGPowLeLambda
  obtain ⟨w₀, hw₀, hM⟩ := dist_reduce_supportFiberLimit_le w ω hHundredLeG hω hDimLeG hδ hδ1
    (fun v => (ZeroEstimates.ShearApproximation2.shearMatrix5 (interpolationNodes v)).map (Int.cast : ℤ → 𝓞 L)) hDetOne5 hap hH hp hoff (by norm_num) hLogSixLeG hLast
    hRatY hρ hB hΛ
  have hyw : w.IsRat (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * xVal2 ^ (c₀ + 41)) := by
    have h := IsRat.smul4 hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (three_shear_cost_le hL2 hLogTwo hLogLe38 radius hR'
      (by linarith [w.card_slotIndex, w.card_index_le_scale]) hcLarge)⟩
  have hFieldBound := ZeroEstimates.SamplingBounds.scaled_radius_le_pow_seven (l := l) hHundredLeS hBoundLeS (by linarith) hR'
  have hEstimate : ∀ τ, tau2 S ≤ τ → ∀ P ∈ ω.S,
      w.Bounds5 P 1 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
        (Sum.elim (fun (_ : Unit) => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o))
          (fun (_ : Unit) => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 2 * w.galoisIntegerLift β Y o))) := by
    intro τ hτ P hP
    have h := (ShearApproximation2.shear_two_bounds_and_indep hXY (hPIn P hP).1 (hω hP) (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
    exact h
  have hst : HasUniformProfileBounds ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using hLogPLeS P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact isDecreasingProfile_singleLayer (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact isDecreasingProfile_singleLayer (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, singleLayerProfile] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : w.ShiftChainCondition ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
      (Sum.elim (fun (_ : Unit) => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 6 * w.galoisIntegerLift β Y o))
        (fun (_ : Unit) => w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => 2 * w.galoisIntegerLift β Y o))) :=
    ShearApproximation2.shift_chain_of_primewise_bounds hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · simpa using ShearApproximation2.loc_integer_lift_shear (β := β) hXY.1 6
      · simpa using ShearApproximation2.loc_integer_lift_shear (β := β) hXY.1 2) fun P hP => ⟨_, hEstimate _ le_rfl P hP⟩
  have hTauLe4Tau : tau2 S ≤ 4 * tau2 S := by
    have : 0 ≤ tau2 S := by unfold tau2; positivity
    linarith
  have hWeightedSumLe : ∑ P ∈ ω.S, ω.w P * ∑ v, degree5 v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * degree5 v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have hErrLe : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := hSl
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ hlPos2]
    have hMulLeSeven : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have hEqSeven : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have hClose : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P => dist (w.reduce2 P (l⁻¹.toNNReal • w₀))
      (w.toBase5.coneSum2 P 1 (Sum.elim (fun (_ : Unit) => singleLayerProfile (f P)) (fun (_ : Unit) => singleLayerProfile (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))) ≤
        ∑ v, degree5 v P + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hM le_rfl fun P hP hQ => ?_
    have h := SamplingBounds.cone_pair_reduction_bound w (hω hP) (hPIn P hP).1 hLogTwo hUMeasurable hUnitNondegenerate (hfg P hP).1 (hfg P hP).2.1
      (hfg P hP).2.2.1 (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => degree5 v P)
      (fun v => hfd v P hP _ (ShearApproximation2.shear_bounds_of_six hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (interpolationNodes v) (hn3 v)))
      (hQ (hω hP))
    linarith
  have hfin := w.rational_approx_of_local_closeness hreg ht hyw hFieldBound
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
    (fun P hP => hEstimate _ hTauLe4Tau P hP) (g := fun P => ∑ v, degree5 v P)
    (fun P => Finset.sum_nonneg fun v _ => hErrorNonneg19 v P) he hWeightedSumLe hClose
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end ZeroEstimates.Field.Quantitative2
