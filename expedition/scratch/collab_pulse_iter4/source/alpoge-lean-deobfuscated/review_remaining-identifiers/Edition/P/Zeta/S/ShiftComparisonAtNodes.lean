/- Reading edition
Shows that the comparison relation transfers along zero-error approximations, then proves
that residual shifts satisfy the comparison relation at every node for large constants.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.C.ChainedFilterApproximation
public import P.Zeta.R.RowTransformLinearity
public import P.Zeta.A.ActionShiftDistanceBound
public import P.Zeta.C.CarryCounting
public import P.Zeta.E.ErrorSumLevelBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SmallModulusShift.ShiftLe

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.BlockIndex3.ChainApproximation

theorem le_of_zero_approx {w : ZeroEstimates.Setup2} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ xiApprox2 : StructuralData w Γ} {y yApprox : StructuralData w Δ} {δ : ℝ} (h : Le act xiApprox2 yApprox δ) (h₁ : ControlledApprox ξ xiApprox2 0) (h₂ : ControlledApprox y yApprox 0) :
    Le act ξ y δ := by
  have h₁' : ControlledApprox xiApprox2 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : ControlledApprox yApprox y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := le_of_close_right (le_of_close_left h h₁') h₂'
  simpa using this

theorem exists_shift_le : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ) (C : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ∀ v : IntegralProjectivePoint,
      Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (filterFamily (w := w) m v (gridLiftInt 𝓔 N)) (StructuralData.scaledPartitionFamily (m : ℝ≥0)) (PrimePowerApproximation.lowDigitSum sc 5) := by
  refine ⟨3000, fun c hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps C hS 𝓔 _ radius9 _ _ N₁ _ hN₁ v => ?_⟩
  have hT := hE.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.theta_ge_hundred
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hKappaMulSuccLeThetaCube : (κ : ℝ) * (m + 1) ≤ Θ ^ 3 := by
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
    have hm1 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith [hS.theta_ge_hundred]
    calc (κ : ℝ) * (m + 1) ≤ Θ * Θ ^ 2 := mul_le_mul hS.kappaLe hm1 (by positivity) hThetaNonneg
      _ = Θ ^ 3 := by ring
  have hThetaCubeLeTPow : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta hc) hS.baseLe2
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast Θ 3000, ← Real.rpow_mul hThetaNonneg, ← Real.rpow_natCast Θ 3]
      norm_num
    rw [h3] at h2
    exact h2
  have hκ := hKappaMulSuccLeThetaCube.trans hThetaCubeLeTPow
  have hNOneTFourLeN : (N₁ : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (Nat.cast_nonneg _)) hN₁
  have hNOneLeN : N₁ ≤ N := by
    have : (N₁ : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT)) hNOneTFourLeN
    exact_mod_cast this
  have hsum := ErrorSum.sum_approx_error_le_level_five hT hNPos (Nat.cast_nonneg N₁) hNOneTFourLeN hκ
  have hact : ∀ D : CoordIndex2 κ m → ZMod N₁, Function.Bijective fun x : weightedSimplex 𝓔 N => residualShiftAct x D :=
    fun D => CarryCounting.weighted_simplex_shift_bijective3 𝓔 D
  have hScaledRatioNonneg : 0 ≤ (κ : ℝ) * (m + 1) * N₁ / N := by positivity
  have hτ := CarryCounting.card_nonzero_carry_le (𝓔 := 𝓔) (N := N) (N₁ := N₁)
  have hh : Real.log (Fintype.piFinset fun _ : CoordIndex2 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have hLeForAll : ∀ i : ℕ, Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁))
      (fibreReweight (w := w) 1 fun a => prefixRows v i (gridLiftInt 𝓔 N a))
      (fibreReweight 1 (id : (CoordIndex2 κ m → ZMod N₁) → CoordIndex2 κ m → ZMod N₁))
      (2 * hKBound6 ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro i
    refine ⟨hact, fun A X hX2 => ?_⟩
    simp only [fibreReweight_Y, one_smul]
    refine ZetaTheory.BlockIndex3.ActionShift.dist_action_shift_le hact (fun a => prefixRows v i (gridLiftInt 𝓔 N a)) id
      (CarryCounting.carryQuotient 𝓔 N)
      (fun e u x => x + prefixRows v i (fun α => ((e α).val : ℤ)) - prefixRows v i ((N : ℤ) • u))
      (fun e u x y hxy => by simpa using hxy) (fun a d => ?_) 0 _
      (fun a d => CarryCounting.carry_mem_unit_box hNOneLeN a d) hScaledRatioNonneg hτ hh A X hX2
    simp only [CarryCounting.gridLift_shift_eq, ZetaTheory.BlockIndex3.RowTransformLinear.prefixRows_sub, ZetaTheory.BlockIndex3.RowTransformLinear.prefixRows_add, id]
  have hright : ControlledApprox (StructuralData.scaledPartitionFamily (w := w) (m : ℝ≥0) : StructuralData w (CoordIndex2 κ m → ZMod N₁))
      (chainPartialSum (fun _ => fibreReweight (w := w) 1 (id : (CoordIndex2 κ m → ZMod N₁) → CoordIndex2 κ m → ZMod N₁)) m) 0 := by
    intro X hX
    have h := shifted_filter_controlled (w := w) (Nat.zero_le m) (0 : ℤ)
      (fun (_ : CoordIndex2 κ m → ZMod N₁) (_ : Unit × Fin (0 + 1)) => (0 : ℤ)) X hX
    simp only [Nat.not_lt_zero, ↓reduceIte] at h
    convert h using 2
    simp [StructuralData.scaledPartitionFamily, reweight, filterFamily, filterSum]
  refine le_mono_error2 (le_of_zero_approx (le_compose_of_mostly_eq hact m
    (t := fun i => fibreReweight (w := w) 1 fun a => prefixRows v i (gridLiftInt 𝓔 N a))
    (y := fun _ => fibreReweight (w := w) 1 (id : (CoordIndex2 κ m → ZMod N₁) → CoordIndex2 κ m → ZMod N₁))
    (δ := fun _ => 2 * hKBound6 ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3))
    (fun i _ => hLeForAll i)) (filterFamily_controlled_by_chain m v _) hright) hsum

end ZetaTheory.Filter.SmallModulusShift.ShiftLe

end
