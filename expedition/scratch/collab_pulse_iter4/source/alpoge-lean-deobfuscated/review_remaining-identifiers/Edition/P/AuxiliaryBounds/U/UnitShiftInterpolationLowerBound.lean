/- Reading edition
From an interpolation invariant and a small-height unit avoiding integer values, derives a
lower bound on a filtration value at the shifted unit, combining support and count
estimates.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
import P.AuxiliaryBounds.G.GaloisInvariantHouse
import P.AuxiliaryBounds.E.ExpansionChainRowExtension
import P.AuxiliaryBounds.T.TransferEnergyIncrement
import P.AuxiliaryBounds.F.FieldReductionNormSandwich
import P.AuxiliaryBounds.N.NegativeLabelsAndPrimeNonvanishing
import P.AuxiliaryBounds.S.ScaledPartitionLatticePoint
import P.ZeroEstimates.S.SupportExtensionAndDegreeBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {ω : PrimeWeights2} {n : ℕ} {T scale12 supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {component2 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L}
  {cN : Fin k → ℤ} {D : LocalModels.Data2 w.W.M k}

open Classical in
theorem interp_lower_bound_of_unit_shift (hI : TransferHypotheses w ω n T scale12 supportUpper τ gatherBound ε e₁ R B j component2 b k V cN D)
    (h3 : 3 * τ ≤ gatherBound) (u : 𝓞 L)
    (hu : ∀ v, component2 • u ≠ ((cN v : ℤ) : 𝓞 L)) (hLogHouseLe6 : Real.log (1 + NumberField.house (u : L)) ≤ T ^ 2)
    {t : ℝ} (hOneLe41 : 1 ≤ t) (ht : t ≤ scale12) {Θ : Type} [Fintype Θ] (Z : SampleDomain → Θ) (hDataZ : Uniform2 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : prob (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ gatherBound / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMem3 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, determinedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsIntegerStep y (shearGridSize scale12 T) ∧ dist y (t.toNNReal • partitionValue w.W Z) ≤ 3 ∧
      k * transferCost2 n b j component2 A₀ t - 2 * shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
        D.supportFiltration.truncatedLocalPairing (toF (upperShear2 (component2 • u))) y (shearGridSize scale12 T) := by
  have hT := hI.hT
  have hk := hI.hk
  have hScaleLarge := hI.hScaleLarge
  have hThreeLeKReal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hTPos : (0 : ℝ) < T := by linarith only [hT]
  have hR1 : 1 ≤ R := by nlinarith only [hI.hScaledSqLeR, sq_nonneg (scale12 * T)]
  have hB0 : 0 ≤ B := le_trans (w.height_nonneg30 (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have hOneLeOptionCard : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, hOneLeOptionCard, hCardDNonneg]
  have hHeightLeTwoT : AuxiliaryTheory.PrimeCoordinates.H Z ≤ 2 * T := by
    rw [hDataZ.H]
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · have h1 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast h0
      calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log h1 hΘ
        _ = 2 * T := Real.log_exp _
  have hSqrtTwoTSq : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith only [hT])
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith only [hSqrtTwoTSq, hs0, hT]
  have hSqrtTwoTLeT : √(2 * T) ≤ T := by nlinarith only [hSqrtTwoTSq, hs0, hT]
  have hHeightLeSqrtSq : AuxiliaryTheory.PrimeCoordinates.H Z ≤ √(2 * T) ^ 2 := by rw [hSqrtTwoTSq]; exact hHeightLeTwoT
  have hSqrtMulPos : 0 < √(2 * T) * t := by positivity
  have hLogBound28 : Real.log (√(2 * T) * t) ≤ √(2 * T) * t - 1 := Real.log_le_sub_one_of_pos hSqrtMulPos
  have hceil : scale12 ^ 2 * T ^ 2 ≤ (shearGridSize scale12 T : ℝ) := Nat.le_ceil _
  have hCeilLeR : (shearGridSize scale12 T : ℝ) ≤ R := by
    have := Nat.ceil_lt_add_one (show 0 ≤ scale12 ^ 2 * T ^ 2 by positivity)
    unfold shearGridSize
    linarith only [this, hI.hScaledSqLeR]
  have hR₀ : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) + 3 ≤ (shearGridSize scale12 T : ℝ) := by
    have h1 : t * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * t)) ≤ t * 20 * √(2 * T) * (√(2 * T) * t) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [hLogBound28])
      positivity
    have h2 : t * 20 * √(2 * T) * (√(2 * T) * t) = 40 * t ^ 2 * T := by nlinarith only [hSqrtTwoTSq]
    have h3 : t ^ 2 ≤ scale12 ^ 2 := by nlinarith only [ht, hOneLe41]
    have h4 : 40 * scale12 ^ 2 * T + 3 ≤ scale12 ^ 2 * T ^ 2 := by
      have hFortyTAddOneLeSq : 40 * T + 1 ≤ T ^ 2 := by nlinarith only [hT]
      have hThreeLeScaleSq : 3 ≤ scale12 ^ 2 := by nlinarith only [hScaleLarge]
      have := mul_le_mul_of_nonneg_left hFortyTAddOneLeSq (sq_nonneg scale12)
      nlinarith only [this, hThreeLeScaleSq]
    nlinarith only [h1, h2, h3, h4, hceil, hT]
  obtain ⟨y, hyf, hyI, hyh, hySpec, -, hyEstimate⟩ := exists_integer_step_approx_smul_partition w hDataZ.1 hσ hHeightLeSqrtSq hOneLe41 hR₀
  have hyLeR : w.negativeDegreeIntegral y ≤ R := by
    have hSqrtExprNonneg : 0 ≤ t * √(2 * T) + t + 1 := by positivity
    have h1 : w.supportedSet * (t * √(2 * T) + t + 1) ≤ T * (t * √(2 * T) + t + 1) :=
      mul_le_mul_of_nonneg_right hI.hHeightLeT hSqrtExprNonneg
    have h2 : t * √(2 * T) ≤ scale12 * T := mul_le_mul ht hSqrtTwoTLeT hs0 (by linarith only [hScaleLarge])
    have h3 : T * (t * √(2 * T) + t + 1) ≤ T * (scale12 * T + scale12 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, ht]) hTPos.le
    have h4 : T * (scale12 * T + scale12 + 1) ≤ scale12 ^ 2 * T ^ 2 := by
      have hScaleMulTNonneg : 0 ≤ scale12 * T := by nlinarith only [hT, hScaleLarge]
      have ha := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ scale12 by linarith only [hScaleLarge]) hScaleMulTNonneg
      have hb : scale12 ≤ scale12 * T := by nlinarith only [hT, hScaleLarge]
      have hc : 1 ≤ scale12 * T := by nlinarith only [hT, hScaleLarge]
      have hScaleSumLeSqMulT : scale12 * T + scale12 + 1 ≤ scale12 ^ 2 * T := by nlinarith only [ha, hb, hc]
      have := mul_le_mul_of_nonneg_left hScaleSumLeSqMulT hTPos.le
      nlinarith only [this]
    linarith only [hyh, h1, h3, h4, hI.hScaledSqLeR]
  have hShiftedStep := TransferCost.house_galois_smul_integer_eq component2 u
  obtain ⟨E₁, hZSpec, hlast, hz, hR3, hZAux, hRadius, hErrorBound⟩ := TransferCost.exists_extension_by_row w cN D hI.hg hI.hfin hT hk hR1 hB0
    hI.hR hI.hD hI.hLogBound28 hI.hHeightLeT hCardDLeT hI.hΛ (component2 • u) hu (by rw [hShiftedStep]; exact hLogHouseLe6) y hyf hyI hCeilLeR hyLeR
  have hLogHouseLe : ∀ v, Real.log (1 + NumberField.house (((component2 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤ 2 * T ^ 2 := by
    intro v
    have hHouseUNonneg := NumberField.house_nonneg ((u : L))
    have hc0 : 0 ≤ |(cN v : ℝ)| := abs_nonneg _
    have hle : NumberField.house (((component2 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        NumberField.house (u : L) + |(cN v : ℝ)| := by
      have e : (((component2 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) = ((component2 • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast, Int.cast_neg]
        ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans (le_of_eq ?_)
      rw [hShiftedStep, NumberField.house_intCast]
      push_cast
      rw [abs_neg]
    have hpos : 0 < 1 + NumberField.house (((component2 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) := by
      have := NumberField.house_nonneg (((component2 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)
      linarith only [this]
    have h1 : 1 + NumberField.house (((component2 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) ≤
        (1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|) := by nlinarith only [hle, hHouseUNonneg, hc0]
    calc Real.log (1 + NumberField.house (((component2 • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
        ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) := Real.log_le_log hpos h1
      _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * T ^ 2 := by linarith only [hLogHouseLe6, hI.hLogBound28 v]
  have hcol := ω.forMostGoodPrimes_finset_conj (Finset.univ : Finset (Fin k))
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ) _ fun v _ =>
      gatherAt_ne_zero_for_most_primes w hI.hω (sub_ne_zero.2 (hu v)) (by positivity) (hLogHouseLe v)
  have hAllEvents := ω.forMostGoodPrimes_finset_conj (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.hCover18 v
  have hSumLeEighth : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ ≤ 1 / 8 := by
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
    have hΛ := hI.hΛ
    rw [← hX] at hΛ
    have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
    have hXGeFiveHundred : 500 ≤ X := by rw [hX]; nlinarith only [hThreeLeKReal, hS]
    have hTLeX : T ≤ X := by rw [hX]; nlinarith only [hThreeLeKReal, hS, hR1, hB0, hT]
    have hKLeX : (k : ℝ) ≤ X := by rw [hX]; nlinarith only [hThreeLeKReal, hS]
    have hs : ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ =
        (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) / ω.Λ := by
      simp [mul_div_assoc]
    rw [hs, div_le_iff₀ ω.lambda_pos2]
    have h1 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1)) ≤ X * (2 * X * (3 * X ^ 2)) := by
      have hTwoTSqAddOneLe : 2 * T ^ 2 + 1 ≤ 3 * X ^ 2 := by nlinarith only [hTLeX, hT]
      have hA : 2 * (Fintype.card w.D : ℝ) ≤ 2 * X := by linarith only [hCardDLeT, hTLeX]
      have hB : 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) ≤ 2 * X * (3 * X ^ 2) :=
        mul_le_mul hA hTwoTSqAddOneLe (by positivity) (by positivity)
      exact mul_le_mul hKLeX hB (by positivity) (by positivity)
    have h2 : 8 * (X * (2 * X * (3 * X ^ 2))) ≤ X ^ 90 := by
      have e : 8 * (X * (2 * X * (3 * X ^ 2))) = 48 * X ^ 4 := by ring
      have h5 : X ^ 5 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hXGeFiveHundred]) (by norm_num)
      have h4 : 0 ≤ X ^ 4 := by positivity
      have hXPowFiveFactor : X ^ 5 = X * X ^ 4 := by ring
      rw [e]
      nlinarith only [h5, h4, hXPowFiveFactor, hXGeFiveHundred]
    linarith only [h1, h2, hΛ]
  have hTotalErrorBound : ε + ∑ _v : Fin k, ε + ∑ _v : Fin k, 2 * (Fintype.card w.D : ℝ) * (2 * T ^ 2 + 1) / ω.Λ +
      2 * (Fintype.card w.D : ℝ) * reductionHeightBudget w E₁ / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, hErrorBound, h0, hSumLeEighth]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, hErrorBound, h0, hSumLeEighth]
  obtain ⟨P, hPIn, ⟨⟨hinj, hSurj⟩, hQLe⟩, hPrimeSpec⟩ :=
    PrimeWeights2.ForMostGoodPrimes.exists ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hI.hMostPrimes3 hAllEvents) hcol)
      (ZeroEstimates.Field.Quantitative2.reduction_norm_sandwich w ω hI.hω E₁).2) hTotalErrorBound
  obtain ⟨hSmulMem, hApprox⟩ := hI.hExistsApproximation P hPIn
  have hFirstErrorNonneg : 0 ≤ e₁ := le_trans dist_nonneg (hSurj ⟨0, by omega⟩ (Finset.mem_univ _) hSmulMem hApprox)
  have hApproxEstimate := TransferCost.energy_increment_lower_bound hI h3 hPIn hSmulMem hApprox hinj (fun v => hSurj v (Finset.mem_univ _) hSmulMem hApprox) u
    (fun v => hQLe v (Finset.mem_univ _)) hOneLe41 ht Z hDataZ hΘ κ hκ A₀ hjNotMem3 hA E₁ hZSpec hlast hz
    (by rw [hZAux]; exact hyEstimate P (hI.hω hPIn)) hPrimeSpec
  have hGCastSucc : ∀ v : Fin k, E₁.g v.castSucc = D.g v := fun v => by rw [E₁.cast, hZSpec, hI.hg]
  have hnc := ZeroEstimates.generic_fiber_norm_sq_increment_le D E₁.toData2 hGCastSucc hz hR3 (p := ((0 : L), (1 : L))) (by simp)
  have hgl : E₁.g (Fin.last k) = toF (upperShear2 (component2 • u)) := by rw [E₁.cast, hlast]
  rw [hgl, hZAux, hRadius] at hnc
  have hny : norm2 y ≤ 3 + scale12 * √(2 * T) := by
    have hF0 : 0 ≤ norm2 (partitionValue w.W Z) := MetricCone.normOf_nonneg _
    have hF : norm2 (partitionValue w.W Z) ^ 2 = AuxiliaryTheory.PrimeCoordinates.H Z := normFromZero_partitionElement_sq hDataZ.1
    have hFs : norm2 (partitionValue w.W Z) ≤ √(2 * T) := by
      rw [← Real.sqrt_sq hF0]
      exact Real.sqrt_le_sqrt (by rw [hF]; exact hHeightLeTwoT)
    have htToNNRealCoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith only [hOneLe41])
    have hn : norm2 (t.toNNReal • partitionValue w.W Z) ≤ scale12 * √(2 * T) := by
      rw [MetricCone.normOf_smul, htToNNRealCoe]
      exact mul_le_mul ht hFs hF0 (by linarith only [hScaleLarge])
    have hDistTriangle := dist_triangle y (t.toNNReal • partitionValue w.W Z) 0
    simp only [norm2] at hDistTriangle hn ⊢
    linarith only [hDistTriangle, hn, hySpec]
  have hNormYNonneg : 0 ≤ norm2 y := MetricCone.normOf_nonneg _
  have hNormYSqLe : norm2 y ^ 2 ≤ 18 + 4 * scale12 ^ 2 * T := by
    have h1 : norm2 y ^ 2 ≤ (3 + scale12 * √(2 * T)) ^ 2 := pow_le_pow_left₀ hNormYNonneg hny 2
    have h2 : (3 + scale12 * √(2 * T)) ^ 2 ≤ 2 * 9 + 2 * (scale12 ^ 2 * √(2 * T) ^ 2) := by
      nlinarith only [sq_nonneg (3 - scale12 * √(2 * T))]
    rw [hSqrtTwoTSq] at h2
    linarith only [h1, h2]
  have hErrorBoundNonneg : 0 ≤ shearErrorBound scale12 T gatherBound (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold shearErrorBound entropyScale
    positivity
  have hScaleSqMulTBound : 10 * scale12 ^ 2 * T + 1 ≤ shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold shearErrorBudget
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * scale12 * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [hFirstErrorNonneg]
      have : 0 ≤ scale12 := by linarith only [hScaleLarge]
      positivity
    linarith only [hErrorBoundNonneg, this]
  have hMillionLeScaleSqT : 10 ^ 6 ≤ scale12 ^ 2 * T := by nlinarith only [hScaleLarge, hT]
  have hD : norm2 ((E₁.h w.W.mass).eval2 ((0 : L), (1 : L))) ^ 2 = norm2 (E₁.toData2.supportFiltration.eval2 ((0 : L), (1 : L))) ^ 2 := rfl
  rw [← hD] at hnc
  have hA : (norm2 ((E₁.h w.W.mass).eval2 ((0 : L), (1 : L))) ^ 2 - norm2 (D.supportFiltration.eval2 ((0 : L), (1 : L))) ^ 2) / 2 -
      norm2 y ^ 2 ≤ D.supportFiltration.truncatedLocalPairing (toF (upperShear2 (component2 • u))) y (shearGridSize scale12 T) := hnc
  have hG : 2 * k * transferCost2 n b j component2 A₀ t - shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm2 ((E₁.h w.W.mass).eval2 ((0 : L), (1 : L))) ^ 2 - norm2 (D.supportFiltration.eval2 ((0 : L), (1 : L))) ^ 2 := hApproxEstimate
  refine ⟨y, hyI, hySpec, ?_⟩
  linarith only [hG, hA, hNormYSqLe, hScaleSqMulTBound, hMillionLeScaleSqT]

end ZeroEstimates.Field.Quantitative2
