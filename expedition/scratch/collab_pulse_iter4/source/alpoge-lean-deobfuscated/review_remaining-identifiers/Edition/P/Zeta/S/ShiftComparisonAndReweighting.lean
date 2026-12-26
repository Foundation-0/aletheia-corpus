/- Reading edition
Proves bijectivity of digit shift maps, that the comparison relation survives reweighting
by an action-invariant function, and assembles a comparison between the lifted shifted box
and a truncated power span.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.T.ThresholdCutApproximatesResidual
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.ShiftComparison

open ZetaTheory.Base ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3

theorem shift_bijective {σ : Type} {N N₁ : ℕ} (d : σ → ZMod N₁) :
    Function.Bijective fun a : σ → ZMod N => liftAdd (Q := fun _ => N) (q := fun _ => N₁) a d := by
  refine ⟨fun a b hab => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod N), ?_⟩⟩
  · funext α
    have := congrFun hab α
    simpa [liftAdd] using this
  · funext α
    simp [liftAdd]

theorem weighted_simplex_shift_bijective {κ m : ℕ} {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {N N₁ : ℕ} (d : CoordIndex2 κ m → ZMod N₁) :
    Function.Bijective fun x : weightedSimplex 𝓔 N => residualShiftAct x d := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · simp only [residualShiftAct, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 ((shift_bijective (N := N) d).1 hxy.2)
  · obtain ⟨b, hb⟩ := (shift_bijective (N := N) d).2 y.2
    exact ⟨(y.1, b), Prod.ext rfl hb⟩

theorem le_reweight_of_invariant {w : ZeroEstimates.Setup2} {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
    {act : Γ → Δ → Γ} {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ)
    (hφ : ∀ a d, φ (act a d) = φ a) : Le act (reweight ρ φ ξ) y δ := by
  have h1 := add_le_two_pow h (le_reweight_zero (w := w) hact ρ φ (fun _ : Δ => ()) (fun _ t => t) (fun _ _ _ h => h) hφ)
  have hn : ControlledApprox (add ξ (reweight ρ φ (topPath : StructuralData w Γ))) (reweight ρ φ ξ) 0 := by
    intro X _
    simp [add, reweight, topPath, StructuralData.addFamily, zero_box]
  have hn' : ControlledApprox (add y (reweight ρ (fun _ : Δ => ()) (topPath : StructuralData w Δ))) y 0 := by
    intro X _
    simp [add, reweight, topPath, StructuralData.addFamily, partitionElement_const]
  simpa using le_of_close_right (le_of_close_left h1 hn) hn'

theorem shifted_box_le_truncated_span (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ cSize2 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling)
    (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N], ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet cSize2 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (CoordIndex2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc Q ((bandBlockWeight η m α.2).toBoundedStep h η),
          Le (addLiftMod 𝓔 N Q) (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R)
            (δ * Real.sqrt (Fintype.card (CoordIndex2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * sc.T ^ cs ≤ N →
          ((cSize2 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight hS.baseGridPoint kl kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
          Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)) e₁) →
      AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) S Λ e → HasUniformPathApproximation (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) R' D o →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * sc.T ^ cs ≤ N →
          ((cSize2 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight hS.baseGridPoint kl kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
            Le liftAdd (projectedBaseFamily (w := w) 𝓔 N (twoFifths h) R) (StructuralData.stack fun α => (ζ α).toStructuralData) (e₁ + PrimePowerApproximation.lowDigitSum sc 9)) := by
  refine ⟨0, fun ce _ cSize2 cs => ⟨0, 0, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS 𝓔 hEps4 U δ e₁ S Λ e R' D o
    _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ affine_height_linear_forms_le_add_const _ _ N₁ _ hN hN₁ ζ hζ
  have hm : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hS.m_pos
  have hc1 : (1 : ℝ≥0) ≤ (5 * m : ℝ≥0) := le_trans hm (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hc0 : (5 * m : ℝ≥0) ≠ 0 := (lt_of_lt_of_le one_pos hc1).ne'
  haveI : Nonempty ↥𝓔 := ⟨⟨_, hEps4.1.choose_spec⟩⟩
  have hU := affine_height_linear_forms_le_add_const N₁ hN hN₁ ζ hζ
  have h2 := le_reweight_of_invariant hU (fun d => weighted_simplex_shift_bijective (N := N) d) (5 * m : ℝ≥0) Prod.fst
    (fun _ _ => rfl)
  have h3 := le_comap_equiv_left h2 (Equiv.prodComm (CoordIndex2 κ m → ZMod N) ↥𝓔)
  have h4 := le_push_left (Φ := ↥𝓔) (actPair := liftAdd (Q := fun _ => N) (q := fun _ => N₁))
    (fun d => shift_bijective d) (fun _ _ => rfl) h3
  have h5 := le_smul h4 (5 * m : ℝ≥0)⁻¹
  have hn : ControlledApprox (StructuralData.smul (5 * m : ℝ≥0)⁻¹ (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)))
      (StructuralData.stack fun α => (ζ α).toStructuralData) 0 := by
    intro X _
    show dist ((5 * m : ℝ≥0)⁻¹ • (5 * m : ℝ≥0) • (StructuralData.stack fun α => (ζ α).toStructuralData).Y X)
      ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, dist_self]
  have hStep := le_of_close_right h5 hn
  refine le_mono_error2 hStep ?_
  have hT : 0 ≤ sc.T := le_trans (by positivity) hS.prime_power_scale_of_bounds.1
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := Real.rpow_nonneg hT _
  have hinv : (((5 * m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast inv_le_one_of_one_le₀ hc1
  linarith [mul_le_mul_of_nonneg_right hinv he₁]

end ZetaTheory.Base.ShiftComparison
