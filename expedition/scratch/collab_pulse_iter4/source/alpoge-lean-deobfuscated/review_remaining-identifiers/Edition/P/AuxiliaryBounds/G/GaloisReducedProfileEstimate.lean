/- Reading edition
Galois-twisted version showing a bounded measurable profile can be replaced by its
k-reduced version while preserving the estimate, with explicit height and error
corrections.
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.T.TruncatedProfileSplitBound
public import P.AuxiliaryBounds.N.NearResidueBoundTransfer
public import P.ZeroEstimates.E.ElementaryScaleInequalities
public import P.AuxiliaryBounds.N.NumberFieldRationalApproximation
public import P.AuxiliaryBounds.A.ApproximationErrorAmplification
public import P.AuxiliaryBounds.W.WeightedApproxDropAndExtract
public import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics
public import P.AuxiliaryBounds.S.SplitDigitResidueApproximation
public import P.ZeroEstimates.P.PowerAndLogarithmBounds
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field


set_option maxHeartbeats 800000 in
theorem exists_reduced_profile_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 l B e : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (f : ℝ → ℝ≥0),
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 2 ≤ xVal2 → xVal2 ^ c ≤ S → Real.log S ≤ xVal2 → (∀ P ∈ ω.S, Real.log P ≤ xVal2) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ xVal2 ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * xVal2 → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → e ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => f μ / l.toNNReal) β (fun _ => q₀) B e →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => reduceProfile k f μ / l.toNNReal) β (fun _ => q)
      (B + Real.log (Nat.sqrt q) * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * xVal2 ^ c)
      (e + 10 / S) := by
  obtain ⟨weightBound, hW⟩ := exists_uniform_split_support_approx L
  refine ⟨weightBound + 1, ?_⟩
  intro w ω β S G xVal2 l B e k b q q₀ _ _ f hreg hCLarge hL2 hLc hLogSLe hLogP hLogSixMulNonneg hLogTwo hfm hfl hfμ hFAux hPl hKCube hKLe hBData
    hLogLe2 hbq hLogQBound hB he hq₀ hUniform11 L' hL'
  set a₀ : ℝ → ℝ≥0 := fun μ => f μ / l.toNNReal with ha₀
  set a₁ : ℝ → ℝ≥0 := fun μ => reduceProfile k f μ / l.toNNReal with ha₁
  set a₂ : ℝ → ℝ≥0 := fun μ => (f μ - reduceProfile k f μ) / l.toNNReal with ha₂
  set Q : ℕ := Nat.sqrt q with hQ
  have hS : 100 ≤ S := hreg.1.1
  have hω : w.Support2 ω := hreg.2.1
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 w.card_slotIndex
  have hOneLeD : 1 ≤ d := by
    have := w.card_slotIndex
    rw [hd]
    exact_mod_cast this
  have hDLeBound : d ≤ w.supportedSet := w.card_index_le_scale
  have hLogLeS : xVal2 ≤ S := le_trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero weightBound)) hLc
  have hDLeS : d ≤ S := by linarith
  have hSNonempty : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.weightSum3
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hSNonempty
  have hOneLeL : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hLogSixMulNonneg
  have hb2 : 2 ≤ b := by
    have h1 := hBData P₀ hP₀
    have h2 : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have h7 : (7 : ℝ) ≤ P₀ := by
      have h1 := hPl P₀ hP₀
      have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
        calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
          _ ≤ (S ^ 60) ^ 2 := by gcongr
          _ ≤ l ^ 2 := by gcongr
      have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
      linarith
    have h3 : (2 : ℝ) ≤ b := by nlinarith
    exact_mod_cast h3
  have hOneLeQ : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hbq
  have hbAndQDivSqrt : 2 ≤ b ∧ 1 ≤ q / Nat.sqrt q := by
    refine ⟨hb2, ?_⟩
    exact Nat.div_pos (Nat.sqrt_le_self q) (Nat.sqrt_pos.2 (by omega))
  haveI : NeZero (q / Nat.sqrt q) := ⟨by have := hbAndQDivSqrt.2; omega⟩
  have hSevenLePrimes : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := hPl P hP
    have h2 : (100 : ℝ) ^ 120 ≤ l ^ 2 := by
      calc (100 : ℝ) ^ 120 = ((100 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ (S ^ 60) ^ 2 := by gcongr
        _ ≤ l ^ 2 := by gcongr
    have h3 : (7 : ℝ) ≤ 100 ^ 120 := by norm_num
    exact_mod_cast (by linarith : (7 : ℝ) ≤ P)
  have hMeasAZero : Measurable a₀ := hfm.div_const _
  have hAZeroLeOne : ∀ μ, a₀ μ ≤ 1 := fun μ =>
    div_le_one_of_le₀ ((Real.le_toNNReal_iff_coe_le (by linarith)).2 (hfl μ)) bot_le
  set unitMap : SampleDomain → ResidueVector w.D q := L' ()
  have hUnitMapNondeg : Uniform2 unitMap := nondegenerate_comp_equiv hL' (Equiv.funUnique Unit (ResidueVector w.D q))
  obtain ⟨X, Y, hXY, hm⟩ := exists_split_lift_residue_approx (w.galoisConjugateBasis β) (k := k) (q₀ := q₀) (q' := q / Nat.sqrt q) hbAndQDivSqrt.1 hbq
    hq₀ rfl hUnitMapNondeg
  have hXUnitNondeg : Uniform2 fun o (_ : Unit) => X o := nondegenerate_comp_equiv (nondegenerate_fst_of_pair hXY) (Equiv.funUnique Unit (ResidueVector w.D q₀)).symm
  have hXUnitData := hUniform11 (fun _ => X) hXUnitNondeg
  obtain ⟨y, f₀, hy, hf₀, hRatProp, hRatBound⟩ : ∃ (y : w.W.M.F) (f₀ : Nat.Primes → ℝ), w.IsRat y (100 * xVal2 ^ 2) B ∧
      (∀ P, 0 ≤ f₀ P) ∧ ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : SampleDomain → ZMod ((P : ℕ) ^ 1), w.nearResidues P 1 (tau2 S) E (w.galoisIntegerLift β X) →
        dist (w.reduce2 P y) (w.toBase5.digitCone P a₀ (slotCompression (P : ℕ) 0 ∘ E)) ≤ f₀ P := by
    have hAZeroCond : HasUniformProfileBounds ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₀) := by
      refine ⟨fun P _ => ⟨fun _ => isDecreasingProfile_singleLayer hMeasAZero ⟨1, hAZeroLeOne⟩, fun _ m μ => ?_⟩, ?_, fun P hP => ?_⟩
      · by_cases hm0 : m = 0
        · simp only [singleLayerProfile, hm0, if_true]
          have h1 : (a₀ μ : ℝ) ≤ 1 := by exact_mod_cast hAZeroLeOne μ
          linarith
        · simp only [singleLayerProfile, hm0, if_false]
          simp; linarith
      · simp; linarith
      · have := hLogP P hP
        simp only [Nat.cast_one, one_mul]
        linarith
    have hUnitCondition : w.SizeParams ω S 1 (fun (_ : Unit) => q₀) := by
      have hbLeQZero : b ≤ q₀ := by
        rw [hq₀]
        exact Nat.le_mul_of_pos_left b (Nat.sqrt_pos.2 (by omega))
      have hqZeroLeQSq : q₀ ≤ q * q := by
        rw [hq₀]
        exact Nat.mul_le_mul (Nat.sqrt_le_self q) (le_trans (Nat.le_self_pow (by norm_num) b) hbq)
      intro _
      refine ⟨?_, fun P hP => ?_⟩
      · have hqZeroPos : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
        have h1 : Real.log q₀ ≤ Real.log   ((q : ℝ) * q) :=
          Real.log_le_log hqZeroPos (by exact_mod_cast hqZeroLeQSq)
        rw [Real.log_mul (by positivity)   (by positivity)] at h1
        have h0 : 0 ≤ Real.log q₀ := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₀))
        have h2 : Real.log q₀ ≤ 2 * S ^    (1 / 4 : ℝ) := by linarith
        have h3 := ScaleInequalities.mul_two_rpow_quarter_le         hS (le_trans hOneLeD hDLeBound) hreg.2.2
        have h4 : d * Real.log q₀ ≤ w.supportedSet * (2 * S ^ (1 / 4 : ℝ)) :=
          mul_le_mul hDLeBound h2 h0 (by linarith)
        rw [← hd]
        linarith
      · have h1 := hBData P hP
        have h2 : (b : ℝ) ≤ q₀ := by exact_mod_cast hbLeQZero
        have h3 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : (0 : ℝ) ≤ P := by positivity
        simp only [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
    have hXUnitEstimate := shift_chain_of_integer_lifts w (β := β) (by linarith) hω hAZeroCond hUnitCondition hXUnitNondeg
    have hTruncated := Setup2.HasWeightedApprox.truncate2 hreg hXUnitEstimate (le_trans he (le_trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by norm_num))) hXUnitData (ν := Real.sqrt xVal2)
      (Real.one_le_sqrt.2 (by linarith))
      ((Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ S) (by norm_num : 1 ≤ 4)]⟩)
      (fun P hP E hE => by
        rw [ZeroEstimates.Setup2.multiSum_unit]
        have hENondeg : Uniform2 (E ()) := nondegenerate_comp_equiv hE (Equiv.funUnique Unit _)
        rw [w.toBase5.cone_singleLayer_eq_weightedSupport (hSevenLePrimes P hP) hMeasAZero ⟨1, hAZeroLeOne⟩ hENondeg]
        exact le_trans (w.norm_weightedSupport_le_sqrt_log P hMeasAZero hAZeroLeOne (DigitPartitionGeometry.nondegenerate_slot_pair hENondeg Nat.one_pos))
          (Real.sqrt_le_sqrt (hLogP P hP)))
    obtain ⟨y, f₀, hy, hf₀, hRatProp, hRatBound⟩ := hTruncated.mono (PowerAndLogBounds.sqrt_log_bound_le hS hL2 hLogSLe) le_rfl le_rfl
    refine ⟨y, f₀, hy, hf₀, hRatProp, fun P hP E hE => ?_⟩
    have h := hRatBound P hP (fun _ => E) (bounds_unit hE)
    rw [ZeroEstimates.Setup2.multiSum_unit] at h
    dsimp only at h
    rwa [w.toBase5.cone_singleLayer_eq_weightedSupport (hSevenLePrimes P hP) hMeasAZero ⟨1, hAZeroLeOne⟩ hE.1] at h
  have hExistsPairNondeg : ∀ P ∈ ω.S, ∃ E E₀ : SampleDomain → ZMod ((P : ℕ) ^ 1), Uniform2 (pair2 E E₀) ∧
      Indep E₀ (pair2 unitMap E) ∧ w.nearResidues P 1 (tau2 S) E (w.galoisIntegerLift β unitMap) ∧ w.nearResidues P 1 (tau2 S) E₀ (w.galoisIntegerLift β Y) ∧
      ∀ v : ℕ, v < k → w.nearResidues P 1 (tau2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => -(v : 𝓞 L) * w.galoisIntegerLift β Y o)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.SubFamily := hω hP
    have hrd : ∀ a : 𝓞 L, w.primePowerReduction P 1 a = w.reduction_exists P hSp 1 a := fun a => w.prime_power_reduction_eq_of_mem hSp 1 a
    have hPb := hBData P hP
    have hOneLeSPow : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ (by linarith)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hmb : (P : ℕ) ^ 1 ≤ b := by
      have : (P : ℝ) ≤ b := by nlinarith
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ b)
    obtain ⟨E, E₀, h1, h2, h3, h4, h5⟩ := hm ((P : ℕ) ^ 1) hmb (w.reduction_exists P hSp 1)
    have hkLeP : (k : ℝ) ≤ P := by
      have h1 := hPl P hP
      have h2 : xVal2 ^ 2 ≤ l ^ 2 := by
        have : xVal2 ≤ l := le_trans hLogLeS (le_trans (le_self_pow₀ (by linarith) (by norm_num)) hLogSixMulNonneg)
        gcongr
      nlinarith [hKLe, h1, h2, sq_nonneg l]
    have hqb : (b : ℝ) ≤ q := by exact_mod_cast le_trans (Nat.le_self_pow (by norm_num) b) hbq
    have hm1 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
    have hDNonneg : (0 : ℝ) ≤ d := by linarith
    refine ⟨E, E₀, h1, h2, ⟨nondegenerate_fst_of_pair h1, ?_⟩, ⟨nondegenerate_snd_of_pair h1, ?_⟩, fun v hv => ⟨?_, ?_⟩⟩
    · simp only [hrd]
      refine le_trans h3 ?_
      rw [hm1, ← hd]
      exact ScaleInequalities.mul_div_le_inv_pow (by linarith) hP0 (le_trans hPb hqb) hDNonneg hDLeS hP0.le (by linarith)
    · simp only [hrd]
      refine le_trans h4 ?_
      rw [hm1, ← hd]
      have h := ScaleInequalities.mul_div_le_inv_pow (x := 3 * (P : ℝ)) (by linarith) hP0 hPb hDNonneg hDLeS (by linarith)
        (by linarith)
      calc 3 * d * (P : ℝ) / b = d * (3 * (P : ℝ)) / b := by ring
        _ ≤ tau2 S := h
    · set c : ZMod ((P : ℕ) ^ 1) := ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1))
      let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) :=
        ⟨fun x => (x.1 - c * x.2, x.2), fun x => (x.1 + c * x.2, x.2), fun x => by simp, fun x => by simp⟩
      exact nondegenerate_fst_of_pair (nondegenerate_comp_equiv h1 e)
    · simp only [hrd]
      have hVEstimate := h5 v hv.le
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast] at hVEstimate
      refine le_trans hVEstimate ?_
      rw [hm1, ← hd]
      exact ScaleInequalities.mul_div_le_inv_pow (by linarith) hP0 hPb hDNonneg hDLeS (by positivity) (by linarith)
  obtain ⟨u, g, hu, hg, hUGEstimate, hgm⟩ := hW w ω β S G xVal2 l B (e + 1 / S) (100 * xVal2 ^ 2) k q₀ (q / Nat.sqrt q) Q f X Y
    y f₀ hreg hCLarge hL2 (PowerAndLogBounds.pow_le_of_succ_pow_le (by linarith) hLc) hLogSLe hLogP hLogSixMulNonneg hLogTwo hfm hfl hfμ hFAux hPl
    hKCube hKLe (Nat.sqrt_pos.2 (by omega))
    (le_trans (Real.log_le_log (by exact_mod_cast Nat.sqrt_pos.2 (by omega)) (by exact_mod_cast Nat.sqrt_le_self q))
      hLogQBound)
    hB (by have := PowerAndLogBounds.one_div_le_rpow_neg_half (S := S) (by linarith); linarith)
    hXY hy le_rfl hf₀ hRatProp hRatBound (fun P hP => by
      obtain ⟨E, E₀, h1, -, -, -, h5⟩ := hExistsPairNondeg P hP
      exact ⟨E, E₀, h1, h5⟩)
  have hLocUnitMap : Loc (w.galoisIntegerLift β unitMap) := w.loc_galoisIntegerLift (β := β) hUnitMapNondeg.1
  have hLocY : Loc (w.galoisIntegerLift β Y) := w.loc_galoisIntegerLift (β := β) (nondegenerate_snd_of_pair hXY).1
  have hAdjFLeF : ∀ μ, reduceProfile k f μ ≤ f μ := fun μ => max_le tsub_le_self (half_le_self bot_le)
  have hMeasAdjF : Measurable (reduceProfile k f) :=
    (hfm.sub (measurable_id.real_toNNReal.div_const _)).max (hfm.div_const _)
  have hMeasAOne : Measurable a₁ := hMeasAdjF.div_const _
  have hMeasATwo : Measurable a₂ := (hfm.sub hMeasAdjF).div_const _
  have hAOneLeOne : ∀ μ, a₁ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right (hAdjFLeF μ) bot_le) (hAZeroLeOne μ)
  have hATwoLeOne : ∀ μ, a₂ μ ≤ 1 := fun μ => le_trans (div_le_div_of_nonneg_right tsub_le_self bot_le) (hAZeroLeOne μ)
  choose leftWitness secondLift hp1 hp2 hp3 hLeftProp hRightProp using hExistsPairNondeg
  set pairedValues : Unit ⊕ Unit → SampleDomain → 𝓞 L := Sum.elim (fun _ => w.galoisIntegerLift β unitMap) (fun _ => w.galoisIntegerLift β Y) with hV2
  set E2 : (P : Nat.Primes) → Unit ⊕ Unit → SampleDomain → ZMod ((P : ℕ) ^ 1) := fun P =>
    if hP : P ∈ ω.S then Sum.elim (fun _ => leftWitness P hP) (fun _ => secondLift P hP) else fun _ _ => 0 with hEstimate56
  have hWeightsLeS : ∀ γ : ℝ → ℝ≥0, (∀ μ, γ μ ≤ 1) → ∀ m μ, (singleLayerProfile γ m μ : ℝ) ≤ S := fun γ hγ m μ => by
    by_cases hm0 : m = 0
    · simp only [singleLayerProfile, hm0, if_true]
      have : (γ μ : ℝ) ≤ 1 := by exact_mod_cast hγ μ
      linarith
    · simp only [singleLayerProfile, hm0, if_false]
      simp; linarith
  have hSumShiftChain : w.ShiftChainCondition ω S 1 (fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₁) P)
      ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₂) P)) pairedValues := by
    refine ⟨fun α => ?_, ?_, fun P hP => ⟨fun α => ?_, fun α m μ => ?_, ?_, ?_⟩⟩
    · cases α with
      | inl _ => exact hLocUnitMap
      | inr _ => exact hLocY
    · simp; linarith
    · cases α with
      | inl _ => exact isDecreasingProfile_singleLayer hMeasAOne ⟨1, hAOneLeOne⟩
      | inr _ => exact isDecreasingProfile_singleLayer hMeasATwo ⟨1, hATwoLeOne⟩
    · cases α with
      | inl _ => exact hWeightsLeS a₁ hAOneLeOne m μ
      | inr _ => exact hWeightsLeS a₂ hATwoLeOne m μ
    · have := hLogP P hP
      simp only [Nat.cast_one, one_mul]
      linarith
    · exact ⟨Sum.elim (fun _ => leftWitness P hP) (fun _ => secondLift P hP), bounds_pair (hp3 P hP) (hLeftProp P hP) (hp1 P hP)⟩
  have hLeftShiftChain : w.ShiftChainCondition ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₁) (fun _ => w.galoisIntegerLift β unitMap) := by
    refine ⟨fun _ => hLocUnitMap, ?_, fun P hP => ⟨fun _ => isDecreasingProfile_singleLayer hMeasAOne ⟨1, hAOneLeOne⟩, fun _ m μ =>
      hWeightsLeS a₁ hAOneLeOne m μ, ?_, ⟨fun _ => leftWitness P hP, bounds_unit (hp3 P hP)⟩⟩⟩
    · simp; linarith
    · have := hLogP P hP
      simp only [Nat.cast_one, one_mul]
      linarith
  have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
  have hEstimate56 : ∀ P ∈ ω.S, w.Bounds5 P 1 (4 * tau2 S) (E2 P) pairedValues := by
    intro P hP
    have h := bounds_pair (hp3 P hP) (hLeftProp P hP) (hp1 P hP)
    show w.Bounds5 P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => leftWitness P hP) (fun _ => secondLift P hP) else fun _ _ => 0) pairedValues
    rw [dif_pos hP]
    exact ⟨h.1, fun α => le_trans (h.2 α) (by linarith)⟩
  have hDistCondition : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P => dist (w.reduce2 P u)
      (w.toBase5.coneSum2 P 1 ((fun (P : Nat.Primes) => Sum.elim ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₁) P)
        ((fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₂) P)) P) (E2 P)) ≤ g P + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) hgm (by rw [inv_pow]) fun P hP hQ => ?_
    have h := hQ (leftWitness P hP) (secondLift P hP) (hp1 P hP) (hRightProp P hP)
    show dist _ (w.toBase5.coneSum2 P 1 _ (if hP : P ∈ ω.S then Sum.elim (fun _ => leftWitness P hP) (fun _ => secondLift P hP)
      else fun _ _ => 0)) ≤ _
    rw [dif_pos hP, ZeroEstimates.Setup2.multiSum_sum_unit_unit]
    dsimp only [Sum.elim_inl, Sum.elim_inr]
    rw [w.toBase5.cone_singleLayer_eq_weightedSupport (hSevenLePrimes P hP) hMeasAOne ⟨1, hAOneLeOne⟩ (nondegenerate_fst_of_pair (hp1 P hP)),
      w.toBase5.cone_singleLayer_eq_weightedSupport (hSevenLePrimes P hP) hMeasATwo ⟨1, hATwoLeOne⟩ (nondegenerate_snd_of_pair (hp1 P hP)), inv_pow]
    exact h
  have he1 : e ≤ 1 := le_trans he (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hInvSLeTenth : 1 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hSevenDivSLeTenth : 7 / S ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hOneLeQ2 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have hLogQNonneg : 0 ≤ Real.log Q := Real.log_nonneg hOneLeQ2
  have hLogQLeSRpow : Real.log Q ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self q)) hLogQBound
  have hScaleEstimate := PowerAndLogBounds.twice_fourth_root_le_self (S := S) (by linarith)
  have hLogPowLeS : xVal2 ^ weightBound ≤ S := PowerAndLogBounds.pow_le_of_succ_pow_le (by linarith) hLc
  have hOneLeLogPow : 1 ≤ xVal2 ^ weightBound := one_le_pow₀ (by linarith)
  have hSLeL : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hLogSixMulNonneg
  have hIntFNonneg : 0 ≤ ∫ μ, (f μ : ℝ) := integral_nonneg fun μ => (f μ).2
  have hIntAdjFLe : ∫ μ, (reduceProfile k f μ : ℝ) ≤ 2 * l ^ 2 := by
    have hle : ∀ μ, (reduceProfile k f μ : ℝ) ≤ Set.indicator (Set.Icc 1 (2 * l)) (fun _ => l) μ := by
      intro μ
      by_cases hμ : μ ∈ Set.Icc 1 (2 * l)
      · rw [Set.indicator_of_mem hμ]
        exact le_trans (by exact_mod_cast hAdjFLeF μ) (hfl μ)
      · rw [Set.indicator_of_notMem hμ]
        have h0 : f μ = 0 := by
          by_contra h0
          exact hμ (hFAux μ h0)
        have h3 := hAdjFLeF μ
        rw [h0] at h3
        have h2 : reduceProfile k f μ = 0 := le_antisymm h3 bot_le
        simp [h2]
    have hint : Integrable (Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l)) :=
      (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc
    calc ∫ μ, (reduceProfile k f μ : ℝ) ≤ ∫ μ, Set.indicator (Set.Icc 1 (2 * l)) (fun _ : ℝ => l) μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (reduceProfile k f μ).2) hint
            (Filter.Eventually.of_forall hle)
      _ = (2 * l - 1) * l := by
          rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      _ ≤ 2 * l ^ 2 := by nlinarith
  have hIntDiffLe : 2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l ≤ 4 * l := by
    rw [div_sub_div_same, div_le_iff₀ (by linarith)]
    nlinarith
  have hT : Real.log Q * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) ≤ 2 * l * S := by
    have h1 := mul_le_mul_of_nonneg_left hIntDiffLe hLogQNonneg
    have h2 := mul_le_mul_of_nonneg_right hLogQLeSRpow (by linarith : (0 : ℝ) ≤ 4 * l)
    have h3 := mul_le_mul_of_nonneg_left hScaleEstimate (by linarith : (0 : ℝ) ≤ 2 * l)
    nlinarith
  have hIntegralSumLeFourG : B + Real.log Q * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * xVal2 ^ weightBound ≤ 4 * G := by
    have h2 : l * xVal2 ^ weightBound ≤ l * S := mul_le_mul_of_nonneg_left hLogPowLeS (by linarith)
    have h4 : l * S ≤ l * l := mul_le_mul_of_nonneg_left hSLeL (by linarith)
    nlinarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → SampleDomain → ZMod ((P : ℕ) ^ 1)),
      w.Bounds5 P 1 (tau2 S) (Sum.elim E E') (Sum.elim (fun _ => w.galoisIntegerLift β unitMap) (fun _ => w.galoisIntegerLift β Y)) ∧
        Indep (fun o α => E' α o) (pair2 (fun o (_ : Unit) => w.galoisIntegerLift β unitMap o) (fun o α => E α o)) := by
    intro P hP
    refine ⟨fun _ => leftWitness P hP, fun _ => secondLift P hP, bounds_pair (hp3 P hP) (hLeftProp P hP) (hp1 P hP), ?_⟩
    refine (hp2 P hP).mono (fun o o' h => ?_) (fun o o' h => ?_)
    · funext _
      simp only [h]
    · have h1 : unitMap o = unitMap o' := congrArg Prod.fst h
      have h2 : leftWitness P hP o = leftWitness P hP o' := congrArg Prod.snd h
      simp only [pair2, Setup2.galoisIntegerLift, h1, h2]
  have hMerged := w.rational_approx_of_local_closeness hreg hSumShiftChain hu le_rfl E2 hEstimate56 hg (e := e + 1 / S + 7 / S) (by linarith)
    (by linarith) hDistCondition
  have hDropped := Setup2.HasWeightedApprox.drop (a := fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₁)
    (a' := fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile a₂) (V := fun _ => w.galoisIntegerLift β unitMap) (V' := fun _ => w.galoisIntegerLift β Y)
    hreg hSumShiftChain hLeftShiftChain hind hIntegralSumLeFourG (by linarith) hMerged
  have hV : (fun α o => lift2 (w.galoisConjugateBasis β) (L' α o)) = fun (_ : Unit) => w.galoisIntegerLift β unitMap := by
    funext α
    rfl
  rw [hV]
  refine hDropped.mono ?_ ?_
  · have hSPowThirtyLeL : S ^ 30 ≤ l := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 30 ≤ 60)) hLogSixMulNonneg
    have hA : l ≤ l * xVal2 ^ weightBound := le_mul_of_one_le_right (by linarith) hOneLeLogPow
    have hScaledLBound := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ l * xVal2 ^ weightBound)
    rw [pow_succ xVal2 weightBound]
    have hMulLogAssoc : l * (xVal2 ^ weightBound * xVal2) = l * xVal2 ^ weightBound * xVal2 := by ring
    rw [hMulLogAssoc]
    linarith
  · exact le_of_eq (by ring)

end ZeroEstimates.Field.Quantitative2
