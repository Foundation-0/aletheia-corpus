/- Reading edition
Proves graded data records are equal when their g, z and R fields agree, and records a
transfer-step estimate comparing squared norms of generic fibres after a lift.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
public import P.AuxiliaryBounds.A.AppendInfinityChartToExpansion
public import P.AuxiliaryBounds.I.InfinityChartApproximant
public import P.AuxiliaryBounds.T.TransferCostEnergyGain
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.TransferStep2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.InfinityChartExtension

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {ω : PrimeWeights2} {n : ℕ} {T scale12 supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {component2 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L}
  {cN : Fin k → ℤ} {D : LocalModels.Data2 w.W.M k}

theorem data_ext_of_fields_eq {K : Type} [Field K] {M : FiniteRankModel.{0} K} {m : ℕ} (D₁ D₂ : LocalModels.Data2 M m) (hg : D₁.g = D₂.g)
    (hz : D₁.z = D₂.z) (hR : D₁.R = D₂.R) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hg; cases hz; cases hR; rfl

open Classical in
theorem le_sq_norm_sub_sq_norm (hI : TransferHypotheses w ω n T scale12 supportUpper τ gatherBound ε e₁ R B j component2 b k V cN D)
    (h3 : 3 * τ ≤ gatherBound)
    {t : ℝ} (hOneLe41 : 1 ≤ t) (ht : t ≤ scale12) {Θ : Type} [Fintype Θ] (Z : SampleDomain → Θ) (hDataZ : Uniform2 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : prob (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ gatherBound / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (hjNotMem3 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, determinedBy (V (some γ)) Z) :
    ∃ y : w.W.M.F, IsIntegerStep y (shearGridSize scale12 T) ∧ dist y (t.toNNReal • partitionValue w.W Z) ≤ 3 ∧
      norm2 y ^ 2 ≤ shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ∧
      ∀ liftData3 : LocalModels.Data2 w.W.M (k + 1), (∀ v : Fin k, liftData3.g v.castSucc = D.g v) →
        (∀ v : Fin k, liftData3.z v.castSucc = D.z v) → (∀ v : Fin k, liftData3.R v.castSucc = D.R v) →
        liftData3.g (Fin.last k) = LocalModels.chartMatrix (OnePoint.infty : OnePoint L) → liftData3.z (Fin.last k) = y →
        liftData3.R (Fin.last k) = shearGridSize scale12 T →
        2 * k * transferCost2 n b j component2 A₀ t -
            shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
          norm2 (liftData3.supportFiltration.eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
  classical
  have hT := hI.hT
  have hkPos : 0 < k := by have := hI.hk; omega
  have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have hEpsLtOne : ε < 1 := by
    by_contra h
    push_neg at h
    have h1 := hI.hε
    nlinarith
  have heOneNonneg : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω (hI.hCover18 ⟨0, hkPos⟩) hEpsLtOne
    obtain ⟨E, hE⟩ := hI.hExistsApproximation P hP
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨y, hyf, hyI, hyh, hdy, hyAux, hny⟩ := exists_infinity_chart_approx w hI.hT hI.hScaleLarge hI.hHeightLeT hOneLe41 ht Z hDataZ hΘ
  have hErrorBoundNonneg : 0 ≤ shearErrorBound scale12 T gatherBound (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold shearErrorBound entropyScale; positivity
  have hAuxNonneg : 0 ≤ scale12 := by linarith [hI.hScaleLarge]
  refine ⟨y, hyI, hdy, ?_, ?_⟩
  · unfold shearErrorBudget
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * scale12 * T := by
      have : 0 ≤ e₁ + 3 := by linarith
      have : (0 : ℝ) ≤ T := by linarith
      positivity
    linarith
  intro liftData3 hEq hDV hConstBound hgl hz2 hRadius
  have hScaledSqLeR := hI.hScaledSqLeR
  have hR1 : 1 ≤ R := by nlinarith [sq_nonneg (scale12 * T)]
  have hB0 : 0 ≤ B := (ZeroEstimates.Field.Ext.height_nonneg30 _ (hI.hfin ⟨0, hkPos⟩)).trans (hI.hD ⟨0, hkPos⟩)
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ T := by
    have h1 := hI.hcard
    have h2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
      exact_mod_cast Fintype.card_pos (α := Option (σ₀ ⊕ σ₁))
    have h3 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hR₁ : (shearGridSize scale12 T : ℝ) ≤ R := by
    unfold shearGridSize
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ scale12 ^ 2 * T ^ 2 by positivity)
    linarith
  have hyLeR : w.negativeDegreeIntegral y ≤ R := by linarith
  obtain ⟨E₁, hMappedLiftCastSucc, hMappedLiftLast, hZCastSucc, hExpansionSpec, hExtensionAux, hExpansionBound, hErrorBound⟩ :=
    exists_append_infinity_expansion w cN D hI.hg hI.hfin hI.hT hI.hk hR1 hB0 hI.hR hI.hD hI.hLogBound28 hI.hHeightLeT hCardDLeT hI.hΛ y hyf hyI hR₁ hyLeR
  obtain ⟨-, hEOneSpec⟩ := reduction_norm_sandwich w ω hI.hω E₁
  have hForMostAll := PrimeWeights2.forMostGoodPrimes_finset_conj ω Finset.univ (fun _ => ε) _ fun v _ => hI.hCover18 v
  have hc := PrimeWeights2.ForMostGoodPrimes.conj2 ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hI.hMostPrimes3 hForMostAll) hEOneSpec
  have hsum : (∑ _v : Fin k, ε) = k * ε := by simp
  obtain ⟨P, hPIn, ⟨hApproxAux, hPointAll⟩, hPrimeSpec⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω hc (by
    rw [hsum]
    have h1 := hI.hε
    have hε0 : 0 ≤ ε := by
      have h := hI.hMostPrimes3
      unfold PrimeWeights2.ForMostGoodPrimes at h
      exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
    nlinarith)
  have hPMem : P ∈ w.SubFamily := hI.hω hPIn
  obtain ⟨eP, heP⟩ := hI.hExistsApproximation P hPIn
  have key := energy_increment_lower_bound2 hI h3 hPIn eP heP hApproxAux (fun v => hPointAll v (Finset.mem_univ v) eP heP) hOneLe41 ht Z
    hDataZ hΘ κ hκ A₀ hjNotMem3 hA E₁ hMappedLiftCastSucc hMappedLiftLast hZCastSucc (by rw [hExtensionAux]; exact hyAux P hPMem)
    (fun hP nd hnd hSpec z hz s p hp => hPrimeSpec hP nd hnd hSpec z hz s p hp)
  have hToDataEq : E₁.toData2 = liftData3 := by
    apply data_ext_of_fields_eq
    · funext v
      induction v using Fin.lastCases with
      | last => rw [E₁.cast, hMappedLiftLast, hgl, toF_infinityChartLift]
      | cast v => rw [E₁.cast, hMappedLiftCastSucc, hEq, hI.hg]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [hExtensionAux, hz2]
      | cast v => rw [hZCastSucc, hDV]
    · funext v
      induction v using Fin.lastCases with
      | last => rw [hExpansionBound, hRadius]
      | cast v => rw [hExpansionSpec, hConstBound]
  have hh : E₁.h w.W.mass = liftData3.supportFiltration := by rw [← hToDataEq]
  rw [hh] at key
  exact key

end ZeroEstimates.Field.Quantitative2.TransferStep2
