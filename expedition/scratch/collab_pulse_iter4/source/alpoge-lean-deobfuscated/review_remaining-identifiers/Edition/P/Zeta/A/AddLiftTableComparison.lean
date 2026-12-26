/- Reading edition
Shows that the shift action by an integer table relates the pullback of a family to the
table family within the fifth error level, assuming small shifts relative to the moduli
and logarithmic size bounds.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.S.ShearPairApproximation
public import P.Zeta.C.CarryWraparoundCounting
public import P.Zeta.A.ApproximationErrorBudgetPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.AddLiftTableComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem addLift_pullback_table_le {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : StructuralData w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => addLift Z (T γ)) (pushNodeFamily q' v ρ₀ Y) (tableFamily r v ρ₀ T) (PrimePowerApproximation.lowDigitSum sc 5) := by
  have hR : ShearPairBounds.TransformedCarryBounds v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) :=
    ⟨Real.rpow_nonneg (le_trans (by positivity) hScaled8.1) _, CarryWraparoundCounting.card_nonzero_prefix_product_le hScaled8 v T hT hnm,
      CarryWraparoundCounting.log_card_prefix_image_le hScaled8 v T hq hΓ⟩
  have h1 := ShearPairBounds.shearPair_le_pairedFamily (w := w) (q' := q') v ρ₀ Y T (fun i => prefixRows v i) (fun _ x => x)
    (fun _ _ => rfl) hR
  have hN : ControlledApprox (add (BlockIndex3.ChainApproximation.chainPartialSum (fun i => BlockIndex3.ChainApproximation.fibreReweight 1 fun γ => prefixRows v i (T γ)) r)
      (BlockIndex3.ChainApproximation.fibreReweight ρ₀ T)) (tableFamily (w := w) r v ρ₀ T) 0 := by
    have := ShearPairBounds.controlled_trans
      (ControlledApprox.add (ShearPairBounds.controlled_approx_symm (BlockIndex3.ChainApproximation.filterFamily_controlled_by_chain r v T))
        (ShearPairBounds.controlled_approx_of_eq (y := BlockIndex3.ChainApproximation.fibreReweight ρ₀ T) fun _ _ => rfl))
      (ShearPairBounds.controlled_approx_of_eq (y' := tableFamily (w := w) r v ρ₀ T) fun X _ => by
        simp only [add, StructuralData.addFamily, BlockIndex3.ChainApproximation.fibreReweight_Y]
        rfl)
    simpa using this
  have h0 : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => addLift Z (T γ) := fun γ => by
    rw [← Finite.injective_iff_bijective]
    intro Z₁ Z₂ h
    funext α
    have := congrFun h α
    simpa [addLift] using this
  have h3 := le_push_left (actPair := fun Z γ => addLift Z (T γ)) h0 (fun _ _ => rfl) (le_of_close_right h1 hN)
  refine le_mono_error2 h3 ?_
  have := ApproximationErrorBudget.scaled_approx_error_le_level_five hScaled8 hρ
  linarith

end ZetaTheory.GradedFlag.AddLiftTableComparison
