/- Reading edition
Relates index shifts to exponential rescaling of step profiles and establishes a stage
expansion transport result under compatible scales and degree bounds.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions
public import P.Zeta.L.LocalExpansionStepStatementPart2
public import P.Zeta.C.CombinedApproximantPathBound
public import P.Zeta.L.LogGridStepProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem vanishing_weights_transport_Y {w : Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (J : w.VanishingWeights sc q a) : (e ▸ J).Y = J.Y := by
  subst e
  rfl

theorem shift_indicator_step_eq_rescale (f : ℤ → ℕ) (k' : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (k₀ : ℤ) :
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f (k + k₀) - k') h η =
      WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f k - k') (h * Real.exp (-(k₀ * η))) η := by
  have e1 : (WeightSystem.indicatorBelow fun k => f (k + k₀) - k') = WeightSystem.shift (WeightSystem.indicatorBelow fun k => f k - k') (-k₀) := by
    funext j k
    simp [WeightSystem.shift, WeightSystem.indicatorBelow, sub_neg_eq_add]
  have e2 : h * Real.exp (-(k₀ * η)) = h * Real.exp (((-k₀ : ℤ) : ℝ) * η) := by
    push_cast; ring_nf
  rw [e1, e2, WeightSystem.toBoundedStep_rescale_eq_shift _ hh hη]

theorem transport_shifted_stage_expansion : ∃ c₄ : ℕ, ∀ (A a₄ : ℝ) (ce cS cutBoxAtSix : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ cutBoxAtSix → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : Setup2) (sc sc' : InfiniteDepthScaling) (h : ℝ) (k₀ : ℤ), FinitePlace2 cutBoxAtSix B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → PrimePowerApproximation.isAdmissible2 sc' →
      ProfileScaleHypotheses ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → UniformGoodModuli w sc' (h * Real.exp (-(k₀ * η))) η cS →
      (∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), IsDecreasingProfile n p → ∀ J : w.VanishingWeights sc q p,
        ∃ J' : w.VanishingWeights sc' q p, J'.Y = J.Y) →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ stages cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → UnitIntervalModel η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ stages → (2 : ℝ) ^ stages ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      stageDegreeBound2 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (plateauExponents e₀ stages) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      StageExpansion w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (plateauExponents e₀ stages) E ρ o ε →
      ∀ J : ∀ α : Fin N × Fin n × Fin M',
          w.VanishingWeights sc q (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => g α.1 (k + k₀) - α.2.1) h η),
        w.CombinedApproxBound J R D (x ^ (-A)) := by
  obtain ⟨c₀, hS⟩ := LocalExpansionStep2.localExpansionStep_holds
  refine ⟨c₀, fun A a₄ ce cS cutBoxAtSix hce hcS B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS c₀ le_rfl A a₄ ce cS cutBoxAtSix hce hcS B
  refine ⟨x₀, fun x hx η hη hHalf n hn hnx w sc sc' h k₀ hProdCompat hk₀ hScaleAux hn' hT' hY' hEBound2 hScaleOk hSE hSup hBound q _ hQLower hTwoLe
    r N M' g e₀ stages cF E ρ o ε D R hr1 hr hN hM' he₀ hNM hGrowth28 hg hLogBound28 hDyadicLower hDyadicUpper hENonneg hEBound hRhoSign hStepBound20 hONonneg hInvScaleEq hε0 hEpsLeNegPow hD hR st J
    X hX => ?_⟩
  obtain ⟨hlq, hStepValid, hsup, D₁, R₁, o₁, ε₁, hDBound, hR₁, hSumLe, ⟨s⟩⟩ :=
    hx₀ x hx η hη hHalf n hn hnx w sc sc' h k₀ hProdCompat hk₀ hScaleAux hn' hT' hY' hEBound2 hScaleOk hSE hSup q hQLower hTwoLe
      r N M' g e₀ stages cF E ρ o ε D R hr1 hr hN hM' he₀ hNM hGrowth28 hg hLogBound28 hDyadicLower hDyadicUpper hENonneg hEBound hRhoSign hStepBound20 hONonneg hInvScaleEq hε0 hEpsLeNegPow hD hR st
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith [sc.hundred_le_T]) _) hProdCompat.hPowLeH
  have hT := fun α : Fin N × Fin n × Fin M' => hBound q _ (hStepValid α) (J α)
  choose J' hJ' using hT
  let weights : ∀ α : Fin N × Fin n × Fin M',
      w.VanishingWeights sc' q ((WeightSystem.indicatorBelow fun k => g α.1 k - α.2.1).toBoundedStep (h * Real.exp (-(k₀ * η))) η) :=
    fun α => shift_indicator_step_eq_rescale (g α.1) α.2.1 hh hη k₀ ▸ J' α
  have hWeightsYEq : ∀ α, (weights α).Y = (J α).Y := fun α => (vanishing_weights_transport_Y _ _).trans (hJ' α)
  have key := LocalExpansionStep2.combined_approximant_holds s hScaleOk hlq hsup hDBound hR₁ weights X hX
  have hJEqWeights : w.combinedApproximant J X = w.combinedApproximant weights X := by
    unfold Setup2.combinedApproximant
    congr 1
    funext α
    rw [hWeightsYEq α]
  rw [hJEqWeights]
  exact Setup2.PathApproximation.mono _ key le_rfl le_rfl hSumLe

end ZetaTheory.ProfileFamilyConstruction
