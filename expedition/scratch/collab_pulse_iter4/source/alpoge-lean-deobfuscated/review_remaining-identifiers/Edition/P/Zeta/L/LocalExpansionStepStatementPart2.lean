/- Reading edition
States and proves an expansion step producing local product expansions indexed by Fin N ×
Fin n × Fin M', using an equivalence that splits Fin n into two ranges.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions
public import P.Zeta.L.LocalExpansionStepStatement
public import P.Zeta.R.ReducedExpansionStatement
public import P.Zeta.Z.ZeroCellExtension

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.ProfileFamilyConstruction

def localExpansionStep : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS cutBoxAtSix : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ cutBoxAtSix → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : Setup2) (sc sc' : InfiniteDepthScaling) (h : ℝ) (k₀ : ℤ), FinitePlace2 cutBoxAtSix B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → PrimePowerApproximation.isAdmissible2 sc' →
      ProfileScaleHypotheses ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → UniformGoodModuli w sc' (h * Real.exp (-(k₀ * η))) η cS →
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
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', IsDecreasingProfile n ((WeightSystem.indicatorBelow fun k => g α.1 (k + k₀) - α.2.1).toBoundedStep h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.VanishingWeights sc' Q ((WeightSystem.indicatorBelow fun k => g α.1 k - α.2.1).toBoundedStep (h * Real.exp (-(k₀ * η))) η))) ∧
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧
        o₁ + ε₁ * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) + 2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤ x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (HasLocalProductExpansion w sc' (h * Real.exp (-(k₀ * η))) η
          (fun α : Fin N × Fin n × Fin M' => WeightSystem.indicatorBelow fun k => g α.1 k - α.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

def finSplitProdEquiv (N r n M' : ℕ) (hr : r ≤ n) :
    (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin (n - r) × Fin M') ≃ Fin N × Fin n × Fin M' where
  toFun := Sum.elim (fun a => (a.1, ⟨a.2.1, by have := a.2.1.2; omega⟩, a.2.2))
    (fun b => (b.1, ⟨r + b.2.1, by have := b.2.1.2; omega⟩, b.2.2))
  invFun := fun c => if hc : (c.2.1 : ℕ) < r then Sum.inl (c.1, ⟨c.2.1, hc⟩, c.2.2)
    else Sum.inr (c.1, ⟨c.2.1 - r, by have := c.2.1.2; omega⟩, c.2.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, j, u⟩)
    · simp [k.2]
    · have hj : ¬ (r + (j : ℕ) < r) := by omega
      simp [hj]
  right_inv := by
    rintro ⟨t, k, u⟩
    by_cases hc : (k : ℕ) < r
    · simp [hc]
    · simp only [hc, dite_false, Sum.elim_inr]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
      simp only
      omega

theorem localExpansionStep_holds : localExpansionStep := by
  obtain ⟨c₁, hF⟩ := localStepStatement_holds
  obtain ⟨c₂, hM⟩ := reducedExpansion_holds
  refine ⟨max c₁ c₂, fun c₄ hc₄ A a₄ ce cS cutBoxAtSix hce hScaleAux B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF c₄ (le_of_max_le_left hc₄) A a₄ ce cS cutBoxAtSix hce hScaleAux B
  obtain ⟨x₂, hx₂⟩ := hM c₄ (le_of_max_le_right hc₄) A a₄ ce cS cutBoxAtSix hce hScaleAux B
  refine ⟨max x₁ x₂, fun x hx η hη hHalf n hn hnx w sc sc' h k₀ hProdCompat hk₀ hKBound hn' hT' hY' hEBound2 hScaleOk hSE hSup q _ hQLower
    hQAuxBound r N M' g e₀ stages cF E ρ o ε D R hr1 hr hN hM' he₀ hNM hGrowth28 hg hLogBound28 hDyadicLower hDyadicUpper hENonneg hEBound hRhoSign hStepBound20 hONonneg hInvScaleEq hε0 hEpsLeNegPow hD
    hR st => ?_⟩
  obtain ⟨hlq, hQAux, hCellAux, hcell⟩ := hx₁ x (le_of_max_le_left hx) η hη hHalf n hn hnx w sc sc' h k₀ hProdCompat hk₀ hKBound
    hn' hT' hY' hEBound2 hScaleOk hSE hSup q hQLower hQAuxBound r N M' g e₀ stages cF E ρ o ε D R hr1 hr hN hM' he₀ hNM hGrowth28 hg hLogBound28 hDyadicLower
    hDyadicUpper hENonneg hEBound hRhoSign hStepBound20 hONonneg hInvScaleEq hε0 hEpsLeNegPow hD hR st
  obtain ⟨D₁, R₁, o₁, ε₁, hDBound, hR₁, hε₁, hSumLe, ⟨s⟩⟩ := hx₂ x (le_of_max_le_right hx) η hη hHalf n hn hnx w sc sc' h k₀
    hProdCompat hk₀ hKBound hn' hT' hY' hEBound2 hScaleOk hSE hSup q hQLower hQAuxBound r N M' g e₀ stages cF E ρ o ε D R hr1 hr hN hM' he₀ hNM hGrowth28 hg
    hLogBound28 hDyadicLower hDyadicUpper hENonneg hEBound hRhoSign hStepBound20 hONonneg hInvScaleEq hε0 hEpsLeNegPow hD hR st
  have hBlockIndices : ∀ (b : Fin N × Fin (n - r) × Fin M') (j : ℕ) (k : ℤ),
      (WeightSystem.indicatorBelow fun k => g (finSplitProdEquiv N r n M' hr (Sum.inr b)).1 k -
        ((finSplitProdEquiv N r n M' hr (Sum.inr b)).2.1 : ℕ)) j k = 0 := by
    intro b j k
    have := hg b.1 k
    show (if j < g b.1 k - (r + (b.2.1 : ℕ)) then (1 : ℝ≥0) else 0) = 0
    rw [if_neg (by omega)]
  refine ⟨hlq, hQAux, hCellAux, D₁, R₁, o₁,
    ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T, hDBound, hR₁, hSumLe, ?_⟩
  exact zeroCellExtension_holds (finSplitProdEquiv N r n M' hr)
    (P := fun α : Fin N × Fin n × Fin M' => WeightSystem.indicatorBelow fun k => g α.1 k - α.2.1) hScaleOk hlq hε₁ hBlockIndices
    (fun b => hcell _ (Nat.le_add_right r _)) s

end ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
