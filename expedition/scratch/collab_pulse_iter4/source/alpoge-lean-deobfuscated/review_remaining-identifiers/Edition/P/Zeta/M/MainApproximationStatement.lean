/- Reading edition
States the main approximation property with explicit constants and derives it from the
filter and band hypotheses, using a simple logarithm bound.
-/

module
public import P.Zeta.F.FilterLiftStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.C.ControlledApproximationCore

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

def MainApproximation : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ), kl ≤ i₀ → i₀ + logTwoSteps ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → logTwoSteps = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (CoordIndex2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (gridLiftInt 𝓔 N) ∧
      (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        TransferCertificate.ControlledApprox (simplexFamily (w := w) 𝓔 N ϖ R) (TransferCertificate.reweight (5 * m : ℝ≥0) id (truncatedSimplexFamily 𝓔 N ϖ R)) (PrimePowerApproximation.lowDigitSum sc 6) ∧
        TransferCertificate.AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (PrimePowerApproximation.lowDigitSum sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
            Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
              (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData))
              (C * m ^ 3 * √(ε * κ) + PrimePowerApproximation.lowDigitSum sc 7)) ∧
        ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : GroupedIndex G κ m → ℕ) [∀ α, NeZero (q α)]
          (x : IntegralProjectivePoint → StructuralData w (∀ α, ZMod (q α))) (ρ : IntegralProjectivePoint → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
          S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
          (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
          (∀ v, TransferCertificate.AsympMonotone (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (x v)) (Rx / ϖ) o) →
          (∀ v, Le (liftResidues 𝓔 N) (x v)
            (StructuralData.stack fun _ : G => TransferCertificate.reweight (ρ v : ℝ≥0) id (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) (δ' * √(Fintype.card (GroupedIndex G κ m)))) →
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
            ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : GroupedIndex G κ m, CellStableFamily w sc N₁ (tieredWeight g i₀ kl logTwoSteps (α.1.2, α.2)), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
            Le (liftAdd (q := fun _ => N₁)) (combineNodes ϖ Rx x)
              (TransferCertificate.add (StructuralData.scaledPartitionFamily (5 * m + signedWeightSum fun v => (ρ v : ℝ≥0))) (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)))
              (C₀ * (C * m ^ 3 * √ε + δ' + e + o + PrimePowerApproximation.lowDigitSum sc 7) * √(Fintype.card (GroupedIndex G κ m)))

private theorem log_le_of_mul_log_le {n : ℕ} {Y Θ : ℝ} (hn : 1 ≤ n) (hΘ : 100 ≤ Θ) (h : n * Real.log Y ≤ Θ) :
    Real.log Y ≤ Θ := by
  rcases le_or_gt (Real.log Y) 0 with h0 | h0
  · linarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem mainApproximation_of_hypotheses (hF : FilterStatement) (hH : ZeroEstimates.BandApproximantExists) : MainApproximation := by
  obtain ⟨c₀, hBaseConstant⟩ := filterLift_of_hypotheses hF hH
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨C, c, hOneLeC, hc1, hc⟩ := hBaseConstant ce hce
  obtain ⟨C₀, hu⟩ := controlled_approx_core c₀ ce
  refine ⟨C₀, C, c, ?_⟩
  intro w sc g hR hDense hG hGPowLeLambda he hT ε Θ m κ hε hEpsLeTenth hη hκ hm hmn hMLeTheta hKappaLe hInvEpsLe hY hΘ hThetaLowerAux hThetaLeT ϖ i₀ kl logTwoSteps hKlLeI0 hKH hϖ hLogTwoStepsEq
    hKlEqCeil N _ hN hLogNLe3
  obtain ⟨𝓔, hGridNonempty, hinj, hGridLiftBound, hImportedBound⟩ := hc w sc g hR hDense hG hGPowLeLambda he hT ε Θ m κ hε hEpsLeTenth hη hκ hm hmn hMLeTheta hKappaLe hInvEpsLe hY hΘ
    hThetaLowerAux hThetaLeT ϖ i₀ kl logTwoSteps hKlLeI0 hKH hϖ hLogTwoStepsEq hKlEqCeil N hN hLogNLe3
  refine ⟨𝓔, hGridNonempty, hinj, hGridLiftBound, fun R hR1 hRUpper => ?_⟩
  obtain ⟨hs, hBoundAux, hBoundConclusion⟩ := hImportedBound R hR1 hRUpper
  exact ⟨hs, hBoundAux, hBoundConclusion, hu C c hOneLeC hc1 w sc g hR hDense hG hGPowLeLambda he hT ε Θ m κ hε hEpsLeTenth hη hκ hm hmn hMLeTheta hKappaLe hInvEpsLe (log_le_of_mul_log_le (hm.trans hmn) hΘ hY) hΘ hThetaLowerAux
    hThetaLeT ϖ i₀ kl logTwoSteps hKlLeI0 hKH hϖ hLogTwoStepsEq hKlEqCeil N hN hLogNLe3 𝓔 hGridNonempty hinj hGridLiftBound R hR1 hRUpper hs hBoundAux hBoundConclusion⟩

end ZetaTheory.BlockIndex3
