/- Reading edition
Bounds unselected factors, approximant norms by 2T^{1/2000}, and truncated span norms,
then combines them to show the low digit sum times the window family size is at most one.
-/

module

public import P.Zeta.W.WindowFamilyDefinitions
public import P.Zeta.G.GridLiftAndFamilyNormLemmas
public import P.Zeta.B.BasicNormBounds
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowFamilyDefs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridFamilyBounds


section Bounds

variable {w : ZeroEstimates.Setup2}

private lemma unselectedFactor_le {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ X : SampleDomain → Γ, Uniform2 X → norm2 (y.Y X) ≤ B) : TransferCertificate.familyNorm y ≤ B := by
  by_cases hX : ∃ X : SampleDomain → Γ, Uniform2 X
  · obtain ⟨X, hXNondeg7⟩ := hX
    rw [TransferCertificate.unselectedFactor_eq_normFromZero y X hXNondeg7]
    exact h X hXNondeg7
  · simp [TransferCertificate.familyNorm, hX, hB]

private lemma approx_norm_le_root {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : PrimePowerApproximation.isAdmissible2 sc)
    (J : w.VanishingWeights sc q a) {X : SampleDomain → ZMod q} (hX : Uniform2 X) : norm2 (J.Y X) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
  have h := PrimePowerApproximation.DigitLift.norm_sq_lift_le hT J hX
  have hTNonneg : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hs : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTNonneg]
    norm_num
  have h0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hTNonneg _
  nlinarith [normOf_nonneg (J.Y X)]

private lemma norm_product_smul_le_card_mul {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {B M : ℝ} (F : ∀ α, StructuralData w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hF : ∀ α (Z : SampleDomain → Γ α), Uniform2 Z → norm2 ((F α).Y Z) ≤ B) (X : SampleDomain → ∀ α, Γ α) (hX : Uniform2 X) :
    norm2 ((StructuralData.stack fun α => StructuralData.smul (c α) (F α)).Y X) ≤ Fintype.card σ * (M * B) := by
  show norm2 (coneSum Finset.univ fun α => (c α) • (F α).Y fun o => X o α) ≤ _
  refine (norm_finset_box_sum_le_sum_norm _ _).trans ?_
  have hXComponentSpec := ((nondegenerate_family_iff (E := fun α o => X o α)).mp hX).1
  calc ∑ α, norm2 (c α • (F α).Y fun o => X o α) ≤ ∑ _α : σ, M * B := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [normOf_smul]
        exact mul_le_mul (hc α) (hF α _ (hXComponentSpec α)) (normOf_nonneg _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * B) := by simp

private lemma coe_nnreal_tsub_le2 (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private lemma node_residue_box_estimate {sc : InfiniteDepthScaling} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (hT : PrimePowerApproximation.isAdmissible2 sc) (J : ∀ i, w.VanishingWeights sc (Q i) a) (v : IntegralProjectivePoint)
    (X : SampleDomain → ResidueBox (κ := κ) Q) (hX : Uniform2 X) :
    norm2 ((placeModFamily (κ := κ) J v).Y X) ≤ (Fintype.card (CoordIndex2 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ))) := by
  cases v with
  | some b =>
    exact norm_product_smul_le_card_mul (fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => coe_nnreal_tsub_le2 m α.2) (fun α Z hDataZ => approx_norm_le_root hT (J α.2) hDataZ) (fun o => binomialShift b (X o))
      (TransferCertificate.nondegenerate_comp_balanced (is_balanced_map_of_bijective (binomial_shear_bijective b)) X hX)
  | none =>
    exact norm_product_smul_le_card_mul (fun α : CoordIndex2 κ m => (J (Fin.rev α.2)).toRationalApproximantFamily.toStructuralData)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => coe_nnreal_tsub_le2 m α.2)
      (fun α Z hDataZ => approx_norm_le_root hT (J (Fin.rev α.2)) hDataZ) (fun o => revModVector (X o))
      (TransferCertificate.nondegenerate_comp_balanced (is_balanced_map_of_bijective revModVector_bijective) X hX)

private lemma truncated_span_norm_le {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0}
    {i₀ kl logTwoSteps C c : ℕ} (hS : FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps) (hFortyLeVarpi : (40 : ℝ) ≤ ϖ)
    (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (hinj : Function.Injective (gridLiftInt 𝓔 N)) {radius9 : ℝ}
    (hEntryBound14 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (hLogBound28 : Real.log radius9 ≤ Θ ^ 2) (R : ℕ)
    (X : SampleDomain → weightedSimplex 𝓔 N) (hXNondeg7 : Uniform2 X) : norm2 ((truncatedSimplexFamily (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
  have hΘ := hS.theta_ge_hundred
  have hVarpiPos2 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hKappaGeOne : 1 ≤ κ := by
    rw [hS.hKeyEq]
    exact Nat.one_le_iff_ne_zero.mpr (by
      have := hS.ε_pos
      exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hAbsBoundNonneg : 0 ≤ radius9 :=
    le_trans (abs_nonneg _) (hEntryBound14 (X (Classical.arbitrary SampleDomain)) (⟨0, hKappaGeOne⟩, 0))
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappaLe
  have hLogLeTwoThetaSq : Real.log (2 * radius9 + 1) ≤ 2 * Θ ^ 2 := by
    rcases le_or_gt radius9 1 with h1 | h1
    · have : Real.log (2 * radius9 + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
    · have h3 : Real.log (2 * radius9 + 1) ≤ Real.log 3 + Real.log radius9 := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h4 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
  have hIndexCardPos : (0 : ℝ) < Fintype.card (weightedSimplex 𝓔 N) := by
    have : Nonempty (weightedSimplex 𝓔 N) := ⟨X (Classical.arbitrary SampleDomain)⟩
    exact_mod_cast Fintype.card_pos
  have hL : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ 4 * Θ ^ 4 := by
    have hc := card_le_of_injective_bounded_coordinates 𝓔 hinj hEntryBound14 hAbsBoundNonneg
    have h1 : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * radius9 + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hIndexCardPos hc
    have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
      push_cast
      nlinarith
    have h3 : 0 ≤ Real.log (2 * radius9 + 1) := Real.log_nonneg (by linarith)
    calc Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * radius9 + 1) := h1
      _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 hLogLeTwoThetaSq h3 (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hsq : √(Real.log (Fintype.card (weightedSimplex 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hF : ∀ v (Y : SampleDomain → weightedSimplex 𝓔 N), Uniform2 Y → norm2 ((filterFamily (w := w) m v (gridLiftInt 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
    intro v Y hY
    refine (norm_node_table_eval_bound v (gridLiftInt 𝓔 N) Y hY).trans ?_
    calc (m : ℝ) * √(Real.log (Fintype.card (weightedSimplex 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
          mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
      _ = 2 * Θ ^ 3 := by ring
  have hH := norm_combined_family_eval_le hVarpiPos2 R (fun v => filterFamily (w := w) m v (gridLiftInt 𝓔 N)) hF X hXNondeg7
  have hNormComparison : norm2 ((truncatedSimplexFamily (w := w) 𝓔 N ϖ R).Y X) ≤ norm2 ((simplexFamily (w := w) 𝓔 N ϖ R).Y X) :=
    norm_cut_out_in_weight_le _ hXNondeg7.1 ((simplexFamily (w := w) 𝓔 N ϖ R).fix X hXNondeg7)
  have hb : norm2 ((truncatedSimplexFamily (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
    have hFractionSumLeOne : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
      rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
      linarith
    have : norm2 ((simplexFamily (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
    have hThetaCubeGeOne : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
    have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
    linarith
  exact hb

private lemma lowDigitSum_mul_le_one {sc : InfiniteDepthScaling} {Θ a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) (hΘ : 100 ≤ Θ)
    (hThetaPowLe6 : Θ ^ 2916 ≤ sc.T) (ha : a ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2) (hb : b ≤ Θ ^ 4) :
    PrimePowerApproximation.lowDigitSum sc 5 * (1 + a + b) ≤ 1 := by
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hThetaLeTInvPow : Θ ≤ sc.T ^ (1 / 2916 : ℝ) := by
    have h1 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) ≤ sc.T ^ (1 / 2916 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hThetaPowLe6 (by norm_num)
    have h2 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) = Θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaNonneg]
      norm_num
    linarith
  have hThetaPowLeTRpow : ∀ k : ℕ, Θ ^ k ≤ sc.T ^ ((k : ℝ) / 2916) := by
    intro k
    have h1 : Θ ^ k ≤ (sc.T ^ (1 / 2916 : ℝ)) ^ k := pow_le_pow_left₀ hThetaNonneg hThetaLeTInvPow k
    have h2 : (sc.T ^ (1 / 2916 : ℝ)) ^ k = sc.T ^ ((k : ℝ) / 2916) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
      congr 1
      ring
    linarith
  set x := sc.T ^ (1 / 486 : ℝ) with hx
  have h3 : Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
    have h1 := hThetaPowLeTRpow 3
    have h2 : sc.T ^ (((3 : ℕ) : ℝ) / 2916) * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
      rw [← Real.rpow_add hTPos]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have h4 : Θ ^ 4 ≤ x :=
    le_trans (hThetaPowLeTRpow 4) (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have hXGeFiftyTwo : (52 : ℝ) ≤ x := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) ≤ x := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) = (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (10 : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_natCast] at h3
    linarith
  have hxx : x * x = sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    rw [hx, ← Real.rpow_add hTPos]
    norm_num
  have hFifthTermEqInvSq : PrimePowerApproximation.lowDigitSum sc 5 = (x * x)⁻¹ := by
    rw [hxx]
    unfold PrimePowerApproximation.lowDigitSum
    rw [Real.rpow_neg hTPos.le]
  have hx0 : 0 < x := by linarith
  have hsum : 1 + a + b ≤ x * x := by nlinarith
  rw [hFifthTermEqInvSq, inv_mul_le_iff₀ (by positivity)]
  linarith

end Bounds

theorem exists_window_family_small (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, radius9 * (g.β * sc.T) ^ c ≤ Q' i) →
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) → (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      isModuliDominated ((g.β * sc.T) ^ c) Q' →
    ∀ hVanishingWeights2 : ∀ i, w.VanishingWeights sc (Q' i) (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1)),
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    PrimePowerApproximation.lowDigitSum sc 5 * (1 + TransferCertificate.familyNorm (windowFamily (κ := κ) hVanishingWeights2 ϖ R') + TransferCertificate.familyNorm (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)) ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hEntryBound14 hLogBound28 Q' _ _ _ _ _ hVanishingWeights2 R _ _ R' _ _
  have hT := hE.prime_power_scale_of_bounds
  have hΘ := hS.theta_ge_hundred
  have hβ : (100 : ℝ) ≤ g.β := by
    have hw := hE.width_params_exist.2.2.2.1
    have := sc.hundred_le_T
    have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hFortyLeVarpi : (40 : ℝ) ≤ ϖ := by
    rw [hS.varpiEq]
    have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos; positivity)
    nlinarith
  have hVarpiPos2 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.kappaLe
  have hs0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hF : ∀ v (Y : SampleDomain → ResidueBox (κ := κ) Q'), Uniform2 Y →
      norm2 ((placeModFamily (κ := κ) hVanishingWeights2 v).Y Y) ≤ 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by
    intro v Y hY
    refine (node_residue_box_estimate hT hVanishingWeights2 v Y hY).trans ?_
    have hK : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
      simp only [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith
    have hM : (m : ℝ) * (2 * sc.T ^ (1 / 2000 : ℝ)) ≤ Θ * (2 * sc.T ^ (1 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    calc (Fintype.card (CoordIndex2 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ)))
        ≤ 2 * Θ ^ 2 * (Θ * (2 * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hK hM (by positivity) (by positivity)
      _ = 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by ring
  have hxi : TransferCertificate.familyNorm (windowFamily (κ := κ) hVanishingWeights2 ϖ R') ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2 := by
    refine unselectedFactor_le _ (by positivity) fun X hX => ?_
    have h1 := norm_combined_family_eval_le hVarpiPos2 R' (placeModFamily (κ := κ) hVanishingWeights2) hF X hX
    have h2 : norm2 ((windowFamily (κ := κ) hVanishingWeights2 ϖ R').Y X) ≤ norm2 ((combineNodes ϖ R' (placeModFamily (κ := κ) hVanishingWeights2)).Y X) :=
      norm_cut_out_in_weight_le _ hX.1 ((combineNodes ϖ R' (placeModFamily (κ := κ) hVanishingWeights2)).fix X hX)
    have h3 : (72 : ℝ) / ϖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 3 * ((4 * (4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ)) + 2 / ϖ) + 22 / ϖ) =
        48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 72 / ϖ := by ring
    linarith
  have hum : TransferCertificate.familyNorm (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) ≤ Θ ^ 4 :=
    unselectedFactor_le _ (by positivity) fun X hX => truncated_span_norm_le hS hFortyLeVarpi 𝓔 hinj hEntryBound14 hLogBound28 R X hX
  exact lowDigitSum_mul_le_one hT.1 hΘ hS.baseLe2 hxi hum

end ZetaTheory.Filter.WindowFamilyDefs
