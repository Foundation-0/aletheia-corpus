/- Reading edition
Builds expansion data over the ring of integers from integer shear matrices with house
bounds, then derives a lower bound on the squared norm of the generic fiber.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
import P.AuxiliaryBounds.F.FieldReductionNormSandwich
import P.AuxiliaryBounds.R.ReindexedShearInterpolation
import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
import P.AuxiliaryBounds.L.LogMeasureSupportIdentities
import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GenericFiberBound

private theorem exists_int_entry_nat_abs_le4 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperShear2 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperShear2], by omega⟩
  · exact ⟨-c, by simp [upperShear2], by simp⟩
  · exact ⟨0, by simp [upperShear2], by omega⟩
  · exact ⟨1, by simp [upperShear2], by omega⟩

private theorem house_int_cast_eq_nat_abs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def expansionDataOfIntShears (w : Setup2 L) {k : ℕ} (cN : Fin k → ℤ) (D : LocalModels.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.isFiniteBasic (D.z v)) (hk : 1 ≤ k) :
    w.ExpansionData k where
  toData2 := D
  mappedLift v := upperShear2 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upperShear2, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := exists_int_entry_nat_abs_le4 (L := L) (cN v) i l
    rw [hx, house_int_cast_eq_nat_abs]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

private theorem twice_card_mul_div_le_quarter (w : Setup2 L) {ω : PrimeWeights2} {k : ℕ} (E : w.ExpansionData k) {T R B : ℝ} (hT : 100 ≤ T) (hk : 3 ≤ k)
    (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (E.R v : ℝ) ≤ R) (hD : ∀ v, w.negativeDegreeIntegral (E.z v) ≤ B)
    (hHeightLeT : w.supportedSet ≤ T) (hCardLeT4 : (Fintype.card w.D : ℝ) ≤ T) (hHeightLe34 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2))
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * reductionHeightBudget w E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hCardNe2 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hXGeFiveHundred : 500 ≤ X := by rw [hX]; nlinarith only [hCardNe2, hS]
  have hKMulLeX : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have hTLeX : T ≤ X := by
    have := hKMulLeX T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hCardNe2, hT]
  have hKLeX : (k : ℝ) ≤ X := by
    have := hKMulLeX 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have hTotalRadiusNonneg : (0 : ℝ) ≤ (E.degree2 : ℝ) := Nat.cast_nonneg _
  have hTotalRadiusLeX : (E.degree2 : ℝ) ≤ X := by
    have h1 : (E.degree2 : ℝ) ≤ k * R := by
      unfold LocalModels.Data2.degree2
      push_cast
      calc ∑ v, (E.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (hKMulLeX R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have hHeightSumLeX : ∑ v, w.negativeDegreeIntegral (E.z v) ≤ X := by
    have h1 : ∑ v, w.negativeDegreeIntegral (E.z v) ≤ k * B := by
      calc ∑ v, w.negativeDegreeIntegral (E.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (hKMulLeX B hB0 (by linarith only [hR1, hT]))
  have hOneLeH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have hLogHLe : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [hOneLeH]) hHeightLe34
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) hTLeX 2
    linarith only [h1, h2, h3, hKLeX]
  have hLogProductNonneg : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) := by
    rcases eq_or_lt_of_le hTotalRadiusNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.degree2 : ℝ) := by
        have : 0 < E.degree2 := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, hOneLeH])
  have hLogProductLeTwoXSq : Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le hTotalRadiusNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [hOneLeH])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, hLogHLe, hTotalRadiusLeX, hXGeFiveHundred]
  have hXNonneg : 0 ≤ X := by linarith only [hXGeFiveHundred]
  have hRadiusSqLogNonneg : 0 ≤ (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) := by positivity
  have hA : (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hLogProductLeTwoXSq (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hTotalRadiusNonneg hTotalRadiusLeX 2) (by positivity))
  have hScaledRadiusSqLogLe : w.supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right hHeightLeT hRadiusSqLogNonneg
    have h2 := mul_le_mul hTLeX (show (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) hRadiusSqLogNonneg hXNonneg
    linarith only [h1, h2]
  have hI : ∑ v, w.negativeDegreeIntegral (E.z v) + w.supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [hScaledRadiusSqLogLe, hHeightSumLeX]
  have hE : reductionHeightBudget w E = 2 * (E.degree2 : ℝ) * (∑ v, w.negativeDegreeIntegral (E.z v) +
      w.supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ))) := rfl
  have hB1 : reductionHeightBudget w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.degree2 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.degree2 : ℝ) ≤ 2 * X by linarith only [hTotalRadiusLeX])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have hCardNonneg5 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hCardMulBound : (Fintype.card w.D : ℝ) * reductionHeightBudget w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 hCardNonneg5).trans
      (mul_le_mul_of_nonneg_right (hCardLeT4.trans hTLeX) (by positivity))
  have hEightMulLeXPowEight : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have hXCubeLeXPowSeven : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [hXGeFiveHundred]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, hXCubeLeXPowSeven, hXGeFiveHundred]
  have hXPowLeHigherPow : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hXGeFiveHundred]) (by norm_num)
  rw [div_le_iff₀ ω.lambda_pos2]
  linarith only [hCardMulBound, hEightMulLeXPowEight, hXPowLeHigherPow, hΛ]

end GenericFiberBound

variable {w : Setup2 L} {ω : PrimeWeights2} {n : ℕ} {T scale12 supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {component2 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L}
  {cN : Fin k → ℤ} {D : LocalModels.Data2 w.W.M k}

open Classical in
theorem genericFiber_norm_sq_lower_bound2 (hI : TransferHypotheses w ω n T scale12 supportUpper τ gatherBound ε e₁ R B j component2 b k V cN D) :
    (k : ℝ) ^ 2 * selfPairingSum n b - 2 * k * positiveProfileGap n (b (none, component2)) (b (some (.inr j), component2)) -
        shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have hCardNe2 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 ≤ B := le_trans (w.height_nonneg30 (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have hOneLeOptionCard : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have hCardNonneg5 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hCardLeT4 : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, hOneLeOptionCard, hCardNonneg5]
  have hAutCardEqCardD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have hIndexCardLeT : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [hAutCardEqCardD, mul_comm]
    exact hI.hcard
  set E := GenericFiberBound.expansionDataOfIntShears w cN D hI.hg hI.hfin (by omega) with hEDef11
  have hHeightLe34 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (hI.hLogBound28 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have hRatioLeQuarter : 2 * (Fintype.card w.D : ℝ) * reductionHeightBudget w E / ω.Λ ≤ 1 / 4 :=
    GenericFiberBound.twice_card_mul_div_le_quarter w E hT hk (by nlinarith only [hI.hScaledSqLeR]) hB0 hI.hR hI.hD hI.hHeightLeT hCardLeT4 hHeightLe34 hI.hΛ
  have hAllEvents := ω.forMostGoodPrimes_finset_conj (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.hCover18 v
  have hTotalErrorLtOne : ε + ∑ _v : Fin k, ε + 2 * (Fintype.card w.D : ℝ) * reductionHeightBudget w E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, hRatioLeQuarter, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, hRatioLeQuarter, h0]
  obtain ⟨P, hPMem, ⟨hinj, hApproxAll⟩, hPrimeProperty⟩ :=
    PrimeWeights2.ForMostGoodPrimes.exists ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hI.hMostPrimes3 hAllEvents)
      (ZeroEstimates.Field.Quantitative2.reduction_norm_sandwich w ω hI.hω E).2) hTotalErrorLtOne
  have hPMemSub : P ∈ w.SubFamily := hI.hω (Finset.mem_coe.2 hPMem)
  have hPGeSeven : 7 ≤ (P : ℕ) := ω.primeGe P hPMem
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨approxFamily, hApprox⟩ := hI.hExistsApproximation P hPMem
  have hFirstErrorNonneg : 0 ≤ e₁ :=
    le_trans dist_nonneg (hApproxAll ⟨0, by omega⟩ (Finset.mem_univ _) approxFamily hApprox)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hImageEq18
  have hNodeInjective : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hCardNPrime : N'.card = k := by
    rw [hImageEq18, Finset.card_image_of_injective _ hNodeInjective]
    simp
  have hSupportBounds : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.hPrimeCondition3 P hPMem)⟩
  have hShiftSpec := shear_interpolation_estimate_reindex (w.sys P hPGeSeven) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), component2))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)) w.uniform_zilber_pink_of_reduction (by linarith only [hT]) (hI.hn P hPMem)
    (by simp) hIndexCardLeT hI.hb hI.hLowerBound17 hSupportBounds hI.hint (by simp [hImageEq18]) (by rw [hCardNPrime]; exact hk)
    (by rw [hCardNPrime]; exact hI.hEval13) (by linarith only [hI.hScaleLarge]) approxFamily (by convert hApprox.1)
  obtain ⟨hcong, hnorm, hShiftProperty, -⟩ := hShiftSpec
  set x := shearedFieldElement (w.sys P hPGeSeven) n b approxFamily ((none : Option (σ₀ ⊕ σ₁)), component2)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) with hxDef
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (algClosureZMod P) := AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)
  let nd : Fin k → OnePoint (algClosureZMod P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp hNodeInjective
  have hCoordZero : ∀ v, firstRowForm (w.ι P hPMemSub) (E.mappedLift v) (LocalModels.point2 (nd v)) = 0 := by
    intro v
    simp [nd, ρ, AuxiliaryTheory.PrimeCoordinates.embed2, firstRowForm, LocalModels.point2, hEDef11, GenericFiberBound.expansionDataOfIntShears, upperShear2]
  let z : OnePoint (algClosureZMod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.reduce2 P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.reduce2 P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [hImageEq18, Finset.map_eq_image, Finset.image_image]
    rfl
  have hInfinityResult := hPrimeProperty hPMemSub nd hnd hCoordZero z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at hInfinityResult
  let zc : OnePoint (algClosureZMod P) → (w.core P).W'.M.F := fun t => extendByZeroAtInfinity2 x (Function.invFun ρ t)
  let z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun t => (w.core P).shiftIncrement (zc t)
  have hZPrimeShiftEq : ∀ v, z' (nd v) = (w.core P).shiftIncrement (x (cN v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).shiftIncrement (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have hZPrimeEvalEq : ∀ v, z' (nd v) = w.toBase5.coneSum2 P n b (rowShear2 approxFamily ((none : Option (σ₀ ⊕ σ₁)), component2)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [hZPrimeShiftEq, ZeroEstimates.Setup2.conePoint_eq_core_shift w.toBase5 P hPGeSeven]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have hMulSpecNonneg : 0 ≤ scale12 := by linarith only [hI.hScaleLarge]
  have hTNonneg : 0 ≤ T := by linarith only [hT]
  have hx0 : norm2 (x 0) ≤ scale12 * T := by
    have hF : (fun o α => rowShear2 approxFamily ((none : Option (σ₀ ⊕ σ₁)), component2)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => approxFamily α o := by
      funext o α
      simp [rowShear2]
    have h1 := Cone.norm_cone_sum_le (w.sys P hPGeSeven) hI.hb (ϱ := scale12.toNNReal) (F := fun o α => approxFamily α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hMulSpecNonneg).2 (hI.hLowerBound17 α 0 μ)) (by convert hApprox.1)
    have hXZeroEq : x 0 = Cone.coneSum2 (w.sys P hPGeSeven) n b fun o α => approxFamily α o := by
      rw [hxDef, shearedFieldElement, hF]
    rw [hXZeroEq]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ hMulSpecNonneg]
    refine mul_le_mul_of_nonneg_left ?_ hMulSpecNonneg
    have hNMulLogPNonneg : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hIndexCardLeT (hI.hn P hPMem) hNMulLogPNonneg hTNonneg
      _ = T := Real.sqrt_mul_self hTNonneg
  have hxs : ∀ s, norm2 (x s) ≤ scale12 * T := by
    intro s
    have e : norm2 (x s) = norm2 (x 0) :=
      (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have hLimitNormLe : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ≤ k * (scale12 * T) := by
    have h1 := dist_supportFiberLimit_le (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [supportFiberLimit_zero] at h1
    calc norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) = dist (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, scale12 * T := Finset.sum_le_sum fun v _ => by
          rw [hZPrimeShiftEq]
          show norm2 _ ≤ _
          rw [((w.core P).pushforward_gram_and_norm_from_zero (x (cN v)) 0).2]
          exact hxs _
      _ = k * (scale12 * T) := by simp
  have hdist : dist (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := dist_supportFiberLimit_le _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, hZPrimeEvalEq v]
          exact hApproxAll v (Finset.mem_univ _) approxFamily hApprox
      _ = k * e₁ := by simp
  have hLimitNormEq : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) =
      norm2 (AuxiliaryTheory.PrimeCoordinates.fibreInterp (P : ℕ) N' (extendByZeroAtInfinity2 x) OnePoint.infty) := by
    have hhom : supportFiberLimit (P : ℕ) (N'.map ρ) z' s0 = (w.core P).shiftIncrement (supportFiberLimit (P : ℕ) (N'.map ρ) zc s0) :=
      supportFiberLimit_map (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).size2 Unit)
    rw [hhom, ((w.core P).pushforward_gram_and_norm_from_zero _ 0).2]
    rfl
  have hBProperty := (placeSums_eq_of_support (p := (P : ℕ)) w.uniform_zilber_pink_of_reduction b hI.hb hSupportBounds).1
  have hShiftedBProperty := pairSum_eq_of_support (p := (P : ℕ)) w.uniform_zilber_pink_of_reduction (b ((none : Option (σ₀ ⊕ σ₁)), component2))
    (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)) (hI.hb _) (hI.hb _) (hSupportBounds _) (hSupportBounds _)
  have hErrorBoundNonneg : 0 ≤ shearErrorBound scale12 T gatherBound (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold shearErrorBound entropyScale
    positivity
  have hL : (k : ℝ) ^ 2 * selfPairingSum n b - 2 * k * positiveProfileGap n (b ((none : Option (σ₀ ⊕ σ₁)), component2))
      (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), component2)) ≤ norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := hShiftProperty OnePoint.infty
    rw [hCardNPrime, hBProperty, hShiftedBProperty, ← hLimitNormEq] at h
    exact h
  have hLimitNormSqLe : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 + 1 := hInfinityResult
  have ha0 : 0 ≤ norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) := normOf_nonneg _
  have hLimitNormApprox : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ≤ norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) = dist (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) = dist (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) (supportFiberLimit (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have hKMulErrorNonneg : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) hFirstErrorNonneg
  have hsq : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [hLimitNormApprox]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) * (norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z s0))]
  have hLimitNormMulErrorLe : norm2 (supportFiberLimit (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (scale12 * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right hLimitNormLe hKMulErrorNonneg
  have hpos : 0 ≤ (k : ℝ) ^ 2 * scale12 * T * (98 * e₁ + 300) := by positivity
  have hMulSqTNonneg : 0 ≤ scale12 ^ 2 * T := by positivity
  unfold shearErrorBudget
  linarith only [hL, hsq, hLimitNormMulErrorLe, hLimitNormSqLe, hErrorBoundNonneg, hpos, hMulSqTNonneg]

end ZeroEstimates.Field.Quantitative2
