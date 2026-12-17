/- Reading edition
Assuming band approximants exist, shows there are thresholds beyond which a family of
moduli bounded by given caps admits a common supporting larger modulus for
window-indicator families.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.L.LevelModVectorApproximationBound
public import P.Zeta.W.WindowIndicatorAndPrimeEstimates
public import P.Zeta.W.WindowIndicatorFamilyProperties
public import P.Zeta.L.LargerScaleExistence
public import P.Zeta.E.EntropyErrorArithmetic
public import P.ZeroEstimates.C.CATZeroMidpointAndLayeredSumDistance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.CommonSupportRefinement

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_common_support (hH : BandApproximantExists) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ moduli5 : Fin (m + 1) → ℕ, (∀ i, Real.log (moduli5 i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∃ (Q₂ : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q₂ i)) (K : ∀ α : CoordIndex2 κ m, StructuralData w (ZMod (Q₂ α.2))),
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) → (∀ i, Q i ≤ moduli5 i) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (B : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N) (D : SampleDomain → ResidueBox (κ := κ) Q₂),
      Uniform2 (fun o => (B o, X o, D o)) →
      dist ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B o) (X o)) ⊞₂
          partitionValue w.A.toEquivariantModel D)
        ((StructuralData.stack K).Y (fun o => shiftModVector 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          partitionValue w.A.toEquivariantModel D) ≤ (sc.T ^ c₁)⁻¹ := by

  classical
  obtain ⟨cL, hL⟩ := LargerScaleExistence.exists_improved_parameters hH (c₁ + 2)
  refine ⟨0, cL + 4 * c₁ + 40, ?_⟩
  intro C c _ hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 _ radius9 hAbsBound _ moduli5 hQMap
  obtain ⟨hR, hESecond, -, -⟩ := hE
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hR.2.2.2.1
  have hSmallExponentLeC : cL ≤ c := by omega
  have hHarmonicBalance : ScaleConditions2 cL sc g := ScaleConditions2.mono hSmallExponentLeC hR
  have hBetaTPowLe4 : (g.β * sc.T) ^ cL ≤ sc.G :=
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hOneLeT) hSmallExponentLeC).trans hESecond
  have hHalfTPowLeHalfT : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    linarith
  have hMaxQNeZero : ∀ i, NeZero (max (moduli5 i) 1) := fun i => ⟨(Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)).ne'⟩
  have hLogMaxQLeHalfT : ∀ i, Real.log ((max (moduli5 i) 1 : ℕ) : ℝ) ≤ sc.T / 2 := by
    intro i
    rcases le_total (moduli5 i) 1 with h | h
    · rw [max_eq_right h, Nat.cast_one, Real.log_one]; linarith
    · rw [max_eq_left h]; exact (hQMap i).trans hHalfTPowLeHalfT
  have hex := fun i => @hL w sc g hHarmonicBalance hBetaTPowLe4 (max (moduli5 i) 1) (hMaxQNeZero i) (hLogMaxQLeHalfT i)
  choose hG he Q₂ hQ₂ h4 hLogSecond hWidthPos3 using hex
  haveI : ∀ i, NeZero (Q₂ i) := hQ₂
  haveI : ∀ α : CoordIndex2 κ m, NeZero (Q₂ α.2) := fun α => hQ₂ α.2
  set sc' : InfiniteDepthScaling := ZetaTheory.ProductCompatibleRescaling.CoarsenedPushforwardFamily.quadrupleScale sc (c₁ + 2) (hG 0) (he 0) with hSwapAux
  have hst : ∀ α : CoordIndex2 κ m, IsDecreasingProfile sc.n (windowIndicatorSum g i₀ kl logTwoSteps α) := fun α =>
    ZeroEstimates.Cone.StageBounds.is_decreasing_profile_mono9 (ZetaTheory.ShiftEstimates3.isDecreasingProfile_windowIndicator g i₀ kl logTwoSteps α) (hS.mLeR.trans hS.r_le_n)
  have hon : ∀ α : CoordIndex2 κ m, g.IsBandConstant (windowIndicatorSum g i₀ kl logTwoSteps α) := fun α =>
    ZetaTheory.ShiftEstimates3.isBandConstant_windowIndicator i₀ kl logTwoSteps hS.indexLe α
  have hle : ∀ α : CoordIndex2 κ m, ∀ j μ, windowIndicatorSum g i₀ kl logTwoSteps α j μ ≤ 1 := fun α j μ =>
    ZetaTheory.Filter.WindowIndicatorFamilies.windowIndicatorSum_le_one i₀ kl logTwoSteps α j μ
  have hWeightsNonempty : ∀ α : CoordIndex2 κ m, Nonempty (w.VanishingWeights sc' (Q₂ α.2) (windowIndicatorSum g i₀ kl logTwoSteps α)) := fun α =>
    hWidthPos3 α.2 (windowIndicatorSum g i₀ kl logTwoSteps α) (hst α) (hon α) (hle α)
  have J₂ : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc' (Q₂ α.2) (windowIndicatorSum g i₀ kl logTwoSteps α) := fun α => (hWeightsNonempty α).some
  refine ⟨Q₂, hQ₂, fun α => (J₂ α).toRationalApproximantFamily.toStructuralData, ?_⟩
  intro Q _ hQ hQBounds J B X D hU
  have hJ' : ∀ α : CoordIndex2 κ m, ∃ J' : w.VanishingWeights sc' (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α), J'.Y = (J α).Y := fun α =>
    ZeroEstimates.Setup2.VanishingWeights.of_le_params w (J α) (sc' := sc') rfl rfl rfl rfl (by show sc.T ≤ 4 * sc.T; linarith)
      (by show sc.e ≤ ((4 * sc.T) ^ (c₁ + 2 + 1))⁻¹; linarith [sc.tPowInvPos, he 0]) le_rfl le_rfl (J α).hat
  choose J' hYUnchanged using hJ'
  have hTPowPos : (0 : ℝ) < sc.T ^ c := by positivity
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have hQPos : ∀ i, (0 : ℝ) < Q i := fun i => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have hRatioLeT : ∀ i, radius9 / Q i ≤ t := by
    intro i
    rw [div_le_iff₀ (hQPos i), ht]
    calc radius9 = radius9 * sc.T ^ c * (sc.T ^ c)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hTPowPos.ne', mul_one]
      _ ≤ Q i * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right  (hQ i) (inv_nonneg.2 hTPowPos.le)
      _ = (sc.T ^ c)⁻¹ * Q i := mul_comm _ _
  have hc3 : 3 ≤ c := by omega
  have hFourLeTPow : (4 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ hOneLeT (by omega))
  have hTLeQuarter : t ≤ 1 / 4 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) hFourLeTPow
  have hFourQLeTauQTwo : ∀ α : CoordIndex2 κ m, 4 * (Q α.2 : ℝ) ≤ sc'.τ * Q₂ α.2 := by
    intro α
    have h1 : (Q α.2 : ℝ) ≤ ((max (moduli5 α.2) 1 : ℕ) : ℝ) := by
      exact_mod_cast (hQBounds α.2).trans (le_max_left _ _)
    calc 4 * (Q α.2 : ℝ) ≤ 4 * ((max (moduli5 α.2) 1 : ℕ) : ℝ) := by linarith
      _ ≤ sc.τ * Q₂ α.2 := h4 α.2
  have hcard : ∀ α : CoordIndex2 κ m, (Q₂ α.2 : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α.2))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (by show Real.log (Q₂ α.2) ≤ 4 * sc.T; linarith [hLogSecond α.2])
  have hU' : Uniform2 (pair2 D (pair2 B X)) :=
    Uniform2.comp hU (f := fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N × ResidueBox (κ := κ) Q₂ => (p.2.2, (p.1, p.2.1)))
      (uniform_fibers_equiv
        { toFun := fun p => (p.2.2, (p.1, p.2.1)), invFun := fun q => (q.2.1, q.2.2, q.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  have hWeightsComparison := ZetaTheory.ShiftEstimates3.levelMod_vanishingWeights_bound J' (Q₂ := fun α : CoordIndex2 κ m => Q₂ α.2) J₂ hFourQLeTauQTwo hcard hAbsBound hRatioLeT hTLeQuarter B X D hU'
  have hFamilyYEq : (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B o) (X o)) =
      (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B o) (X o)) := by
    show StructuralData.lowerProfile _ _ = StructuralData.lowerProfile _ _
    unfold StructuralData.lowerProfile
    congr 1
    funext α
    exact congrFun (hYUnchanged α).symm _
  have hR1 : (fun o => shiftModVector 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) =
      (fun o α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2)) +
        ((gridLiftInt 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α.2))) := by
    funext o α
    simp [shiftModVector]
  rw [hFamilyYEq, hR1]
  refine hWeightsComparison.trans ?_
  have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hThetaCubeLeT : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.baseLe2
  have hM : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T := by
    have hPlaneNormCard : (Fintype.card (CoordIndex2 κ m) : ℝ) = (κ : ℝ) * (m + 1) := by
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [hPlaneNormCard]
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.mLeR).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.kappaLe
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have hTauLeT : sc.τ ≤ t := by
    have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos]; exact hOneLeT)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.tPowInvPos.le hOneLeT
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.tPowInvPos.le hTPos.le) (h1.trans he1) (by norm_num)
    exact sc.tauBound2.trans (h2.trans (h1.trans hR.1.1))
  have hf := EntropyErrorArithmetic2.combined_error_le_inv_pow hT (b := c₁ + 2) (c := c) (by omega) (inv_nonneg.2 hTPowPos.le) le_rfl
    sc.tauPos.le hTauLeT
  have hSqrtNonneg : 0 ≤ entropyScale (2 * t + 2 * sc.τ) (4 * sc.T) := Real.sqrt_nonneg _
  exact EntropyErrorArithmetic2.sqrt_add_linear_error_le_inv_pow hT (Nat.cast_nonneg _) hM c₁ hSqrtNonneg hf

end ZetaTheory.Filter.CommonSupportRefinement
