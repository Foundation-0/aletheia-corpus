/- Reading edition
Compares gathered points with approximants at another scale and with sums of rational
approximants over field automorphisms, including explicit residue and entropy errors.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.Zeta.G.GatheredPointComponentEstimate
public import P.Zeta.S.ScaleBudget
public import P.ZeroEstimates.P.PermutationEncodingToleranceShift
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem dist_approximant_gather_le {scales2 : InfiniteDepthScaling} (hω : scales2.ω = sc.ω) (hlo : scales2.lo = sc.lo) (hY : scales2.Y = sc.Y) {m q : ℕ}
    [NeZero q] (hm : scales2.n ≤ m) (he : scales2.e ≤ sc.e / sc.T ^ 2)
    (hd : (Fintype.card w.D : ℝ) ≤ scales2.τ * sc.lo) {a : GaloisWeightFamily L}
    (J : w.VanishingWeightsFamily scales2 q a) (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    dist (w.sumVanishingWeights J X) (R.evalOrZero a q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have hOneLeLo := GatheredComponentEstimates.one_le_lo ha
  obtain ⟨g, hGood13, -, -⟩ := ha.2.2
  have hPowLeT5 : w.supportedSet ^ 10 ≤ sc.T := hGood13.2.2.2
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hc1 : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD2.trans hdc
  have hCLogTNonneg : w.supportedSet ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans hPowLeT5
  have hT := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have hETLeOne := sc.power_bound
  have he0 := scales2.tPowInvPos
  have hScaleTBound := scales2.hundred_le_T
  have hScaleAux := scales2.threshold_le_half
  have hScaleLower11 := scales2.power_bound
  have hTPos : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := hETLeOne.trans (by rw [div_le_one hTPos]; linarith)
  have hELeOne : scales2.e ≤ 1 := hScaleLower11.trans (by rw [div_le_one (by linarith)]; linarith)
  have hExistsZetaForAut : ∀ τ : L ≃ₐ[ℚ] L, ∃ ζ : w.RationalApproximantFamily sc.ω τ q scales2.n (a τ) scales2.G scales2.G scales2.e scales2.τ scales2.e,
      ζ.Y = (J τ).Y := by
    intro τ
    rw [← hω]
    exact ⟨(J τ).toRationalApproximantFamily, rfl⟩
  choose ζ hζ using hExistsZetaForAut
  have hEqBoxSumY : w.sumVanishingWeights J X = coneSum Finset.univ fun τ => (ζ τ).Y X := by
    simp only [ZeroEstimates.Field.Quantitative2.Setup2.sumVanishingWeights, hζ]
  rw [hEqBoxSumY]
  obtain ⟨M, hMDef⟩ : ∃ M : ℝ, M = max (scales2.G / scales2.e) (sc.G / sc.e) := ⟨_, rfl⟩
  have hInnerGDivELeM : scales2.G / scales2.e ≤ M := hMDef ▸ le_max_left _ _
  have hM₁ : sc.G / sc.e ≤ M := hMDef ▸ le_max_right _ _
  have hGLeDivE : scales2.G ≤ scales2.G / scales2.e := le_div_self (by linarith) he0 hELeOne
  have hGLeM3 : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) hep he1
  have hHundredLeM : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := by
    rcases le_total (scales2.G / scales2.e) (sc.G / sc.e) with h | h
    · rw [hMDef, max_eq_right h]; exact sc.lambdaLe
    · rw [hMDef, max_eq_left h, ← hω]; exact scales2.lambdaLe
  have hOneLeEMCube : 1 ≤ scales2.e * M ^ 3 := by
    have h1 : 1 ≤ M := by linarith
    have h2 : M ≤ M ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h3 : scales2.e * (scales2.G / scales2.e) = scales2.G := by field_simp
    have h4 : scales2.e * M ≤ scales2.e * M ^ 3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h5 : scales2.e * (scales2.G / scales2.e) ≤ scales2.e * M := mul_le_mul_of_nonneg_left hInnerGDivELeM he0.le
    linarith
  have hSmallBound3 : 1 ≤ sc.e * M := by
    have h5 : sc.e * (sc.G / sc.e) ≤ sc.e * M := mul_le_mul_of_nonneg_left hM₁ hep.le
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    linarith
  have hcM : w.supportedSet ≤ M := by linarith
  have hInnerGLeM : scales2.G ≤ M := by linarith
  have hGLeM : sc.G ≤ M := by linarith
  obtain ⟨hCubicErrorLeLambda, hTotalErrorBound3⟩ := ScaleBudget2.budget_bounds_of_scale (firstScale3 := scales2.G) (secondScale3 := scales2.G) (e₁ := scales2.e) (e := sc.e) (G := sc.G)
    hOneLeCardD2 hdc hcM (by linarith) hInnerGLeM (by linarith) hInnerGLeM he0 hELeOne hOneLeEMCube hep he1 hSmallBound3 (by linarith) hGLeM hHundredLeM hΛ
    rfl rfl rfl
  have hCardLeT7 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans hCLogTNonneg
  have hde : (Fintype.card w.D : ℝ) * scales2.e ≤ sc.e / sc.T := by
    calc (Fintype.card w.D : ℝ) * scales2.e ≤ sc.T * (sc.e / sc.T ^ 2) := mul_le_mul hCardLeT7 he he0.le hTPos.le
      _ = sc.e / sc.T := by field_simp
  have hEDivTLeEDivHundred : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left hep.le (by norm_num) hT
  have hε : (Fintype.card w.D : ℝ) * scales2.e ≤ 1 / 20 := by linarith
  have hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ scales2.τ := by
    rw [div_le_iff₀ (by linarith)]; exact hd
  have hApprox38 := GatheredComponentEstimates.dist_box_sum_components_gather_at_le R hc ha hq hm hX (fun τ => (ζ τ).Y X)
    (fun τ => ((ζ τ).outputNode X hX).mean2) (fun τ => (ζ τ).approx X hX) (fun τ => (ζ τ).names X hX)
    (fun τ => (J τ).toBoundedStep) (by linarith) (by linarith) he0 hELeOne he0.le he0.le hε hτ rfl rfl rfl hCubicErrorLeLambda hTotalErrorBound3
  have hTSqGe : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hEMulBound := mul_le_mul_of_nonneg_left hTSqGe hep.le
  linarith

theorem dist_rational_box_sum_gather_le {m q n : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    (hn : n ≤ m) {firstScale3 secondScale3 e₁ τ₁ ε₁ : ℝ} (J : ∀ τ : L ≃ₐ[ℚ] L, w.RationalApproximantFamily sc.ω τ q n (a τ) firstScale3 secondScale3 e₁ τ₁ ε₁)
    (hst : ∀ τ, IsDecreasingProfile n (a τ)) (he₁ : e₁ ≤ 1)
    (hR : firstScale3 ≤ sc.G) (hSecondScaleLeG : secondScale3 ≤ sc.G) (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : SampleDomain → ResidueVector w.D q}
    (hX : Uniform2 X)
    (hExistsApprox2 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n), w.nearResidues P n τ₁ E (w.galoisIntegerLift τ X)) :
    dist (coneSum Finset.univ fun τ => (J τ).Y X) (R.evalOrZero a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * entropyScale (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  classical
  have hOneLeLo := GatheredComponentEstimates.one_le_lo ha
  have hAuxFromCA := GatheredComponentEstimates.card_index_div_lo_le_tau hc ha
  obtain ⟨g, hGood13, -, hGAux⟩ := ha.2.2
  have hPowLeT5 : w.supportedSet ^ 10 ≤ sc.T := hGood13.2.2.2
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := by linarith
  have hCardDNeZero : (Fintype.card w.D : ℝ) ≠ 0 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hc1 : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD2.trans hdc
  have hCLogTNonneg : w.supportedSet ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans hPowLeT5
  have hT := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have hETLeOne := sc.power_bound
  have hTPos : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := hETLeOne.trans (by rw [div_le_one hTPos]; linarith)
  have hCardLeT7 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans hCLogTNonneg
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.weightSum3]; norm_num : ∑ P ∈ sc.ω.S, sc.ω.w P ≠ 0)
  have hTauOneNonneg : 0 ≤ τ₁ := by
    obtain ⟨E, hE⟩ := hExistsApprox2 P₀ hP₀ 1
    exact le_trans (by exact MeasureTheory.measureReal_nonneg) hE.2
  have he0 : 0 ≤ e₁ := by
    by_contra h
    push_neg at h
    obtain ⟨y, -, hy⟩ := (J 1).approx X hX
    linarith [dist_nonneg (x := y) (y := (J 1).Y X)]
  have hTCube : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hEDivTCubePos : 0 < sc.e / sc.T ^ 3 := by positivity
  have hEDivTCubeLeEDivT : sc.e / sc.T ^ 3 ≤ sc.e / sc.T := div_le_div_of_nonneg_left hep.le hTPos hTCube
  have hEDivTLeHundredth : sc.e / sc.T ≤ 1 / 100 := by
    rw [div_le_iff₀ hTPos]; linarith only [he1, hT]
  obtain ⟨eA, hEADef⟩ : ∃ eA : ℝ, eA = max e₁ (sc.e / sc.T ^ 3) := ⟨_, rfl⟩
  have hEABound : 0 < eA := hEADef ▸ lt_max_of_lt_right hEDivTCubePos
  have hEALeOne : eA ≤ 1 := hEADef ▸ max_le he₁ (by linarith)
  have hEOneLeEA : e₁ ≤ eA := hEADef ▸ le_max_left _ _
  have hEDivTCubeLeEA : sc.e / sc.T ^ 3 ≤ eA := hEADef ▸ le_max_right _ _
  have hEALeSum : eA ≤ e₁ + sc.e / sc.T ^ 3 := hEADef ▸ max_le (by linarith) (by linarith)
  have hCardDMulMaxEpsilonLe : (Fintype.card w.D : ℝ) * max ε₁ 0 ≤ 1 / 20 := by
    rcases le_total ε₁ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      have h2 := mul_le_mul_of_nonneg_left hε hCardDNonneg
      have h3 : (Fintype.card w.D : ℝ) * (1 / (20 * Fintype.card w.D)) = 1 / 20 := by
        field_simp
      linarith
  have hu0 : 0 ≤ sc.e / sc.T := by positivity
  have hEDivTFourthPowLe : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hu0 hEDivTLeHundredth 4
  have hu2 : (sc.e / sc.T) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hu0 hEDivTLeHundredth 2
  have hErrorBoundLeThreeEDivT : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (sc.e / sc.T) ^ 4 → entropyScale x sc.T ≤ 3 * (sc.e / sc.T) := by
    intro x hx0 hx
    refine ZeroEstimates.entropy_error_le hx0 hu0 (by linarith) hx
      (ZeroEstimates.mul_le_sqrt_of_sq_le_one hx0 hTPos.le ?_)
    have key : (sc.e / sc.T) ^ 4 * sc.T ^ 2 = (sc.e / sc.T) ^ 2 * sc.e ^ 2 := by
      field_simp
    have hESqLeOne : sc.e ^ 2 ≤ 1 := pow_le_one₀ hep.le he1
    have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg sc.T)
    calc x * sc.T ^ 2 ≤ 2 * (sc.e / sc.T) ^ 4 * sc.T ^ 2 := h1
      _ = 2 * ((sc.e / sc.T) ^ 2 * sc.e ^ 2) := by rw [mul_assoc, key]
      _ ≤ 2 * ((1 / 100) ^ 2 * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have hLoPos : 0 < sc.lo := by linarith
  obtain ⟨τ', errorParam, hτ', hErrorNonneg15, heN, hnm⟩ : ∃ τ' errorParam : ℝ, (Fintype.card w.D : ℝ) / sc.lo ≤ τ' ∧ 0 ≤ errorParam ∧
      errorParam ≤ eA + 12 * (sc.e / sc.T) ∧
      ∀ τ, w.EncodesPermutation sc.ω n (a τ) τ X ((J τ).Y X) errorParam τ' (max ε₁ 0) := by
    rcases le_or_gt ((Fintype.card w.D : ℝ) / sc.lo) τ₁ with hA | hB
    · have hnA : ∀ τ, w.EncodesPermutation sc.ω n (a τ) τ X ((J τ).Y X) eA τ₁ (max ε₁ 0) := fun τ =>
        ZeroEstimates.Field.Quantitative2.Setup2.EncodesPermutation.mono w ((J τ).names X hX) hEOneLeEA le_rfl (le_max_left _ _)
      exact ⟨τ₁, eA, hA, hEABound.le, by linarith, hnA⟩
    · have hCardDDivLoNonneg : 0 ≤ (Fintype.card w.D : ℝ) / sc.lo := by positivity
      have hScaleBound := sc.tauBound2
      have hx0 : 0 ≤ τ₁ + (Fintype.card w.D : ℝ) / sc.lo :=    by linarith
      have hx : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 2 * (sc.e / sc.T) ^ 4 := by linarith
      have hf := hErrorBoundLeThreeEDivT _ hx0 hx
      have hErrorBoundNonneg : 0 ≤ entropyScale (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T := by unfold entropyScale; positivity
      have hs : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 1 / 2    := by linarith
      have hNMulLogPLeT : ∀ P ∈ sc.ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
        intro P hP
        have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
        have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
        have hl := Real.log_le_log (by linarith) hPLeY
        have hLogPNonneg : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
        have hnn : (n : ℝ) ≤ sc.n := by exact_mod_cast hn.trans ha.2.1
        have hnl := sc.depthBound2
        linarith only [mul_le_mul_of_nonneg_right hnn hLogPNonneg,
          mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) sc.n), hnl]
      refine ⟨(Fintype.card w.D : ℝ) / sc.lo,
        eA + 4 * entropyScale (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T, le_rfl, by positivity,
        by linarith only [hf],
        fun τ => ?_⟩
      have hW := ZeroEstimates.Field.Quantitative2.Setup2.EncodesPermutation.of_radius_le w (hst τ) (hGAux τ).2.2 ((J τ).names X hX) (fun P hP => hExistsApprox2 P hP τ) hNMulLogPLeT hs
      exact ZeroEstimates.Field.Quantitative2.Setup2.EncodesPermutation.mono w hW (by linarith) le_rfl (le_max_left _ _)
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨M, hMDef⟩ : ∃ M : ℝ, M = sc.G / sc.e := ⟨_, rfl⟩
  have hGLeM3 : sc.G ≤ M := hMDef ▸ le_div_self (by linarith) hep he1
  have hHundredLeM : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := hMDef ▸ sc.lambdaLe
  have hSmallBound3 : 1 ≤ sc.e * M := by
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    rw [hMDef, h3]; exact hOneLeG
  have hOneLeEAMCube : 1 ≤ eA * M ^ 3 := by
    have hTDivELeM : sc.T / sc.e ≤ M := hMDef ▸ div_le_div_of_nonneg_right hTLeG hep.le
    have h1 : (sc.T / sc.e) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hTDivELeM 3
    have h2 : sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 = 1 / sc.e ^ 2 := by
      field_simp
    have h3 : 1 ≤ 1 / sc.e ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_one₀ (n := 2) hep.le he1
      linarith only [this]
    calc (1 : ℝ) ≤ sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 := by rw [h2]; exact h3
      _ ≤ sc.e / sc.T ^ 3 * M ^ 3 := mul_le_mul_of_nonneg_left h1 hEDivTCubePos.le
      _ ≤ eA * M ^ 3 := mul_le_mul_of_nonneg_right hEDivTCubeLeEA (by positivity)
  have hcM : w.supportedSet ≤ M := by linarith
  obtain ⟨hCubicErrorLeLambda, hTotalErrorBound3⟩ := ScaleBudget2.budget_bounds_of_scale (firstScale3 := sc.G) (secondScale3 := sc.G) (e₁ := eA) (e := sc.e) (G := sc.G)
    hOneLeCardD2 hdc hcM hOneLeG hGLeM3 (by linarith) hGLeM3 hEABound hEALeOne hOneLeEAMCube hep he1 hSmallBound3 (by linarith) hGLeM3 hHundredLeM hΛ
    rfl rfl rfl
  have hApprox38 := GatheredComponentEstimates.dist_box_sum_components_gather_at_le R hc ha hq hn hX (fun τ => (J τ).Y X)
    (fun τ => ((J τ).outputNode X hX).mean2) (fun τ => ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono w ((J τ).approx X hX) hR hSecondScaleLeG hEOneLeEA) hnm
    hst hOneLeG (by linarith) hEABound hEALeOne hErrorNonneg15 (le_max_right _ _) hCardDMulMaxEpsilonLe hτ' rfl rfl rfl hCubicErrorLeLambda hTotalErrorBound3
  have h1 : (Fintype.card w.D : ℝ) * eA ≤ (Fintype.card w.D : ℝ) * e₁ +
      (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hEALeSum hCardDNonneg
  have h2 : (Fintype.card w.D : ℝ) * errorParam ≤ (Fintype.card w.D : ℝ) * eA +
      12 * ((Fintype.card w.D : ℝ) * (sc.e / sc.T)) := by
    have := mul_le_mul_of_nonneg_left heN hCardDNonneg
    linarith
  have hCardMulEDivTLeE : (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.e := by
    calc (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.T * (sc.e / sc.T) :=
          mul_le_mul_of_nonneg_right hCardLeT7 hu0
      _ = sc.e := by field_simp
  have hCardMulEDivTCubeLeE : (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) ≤ sc.e :=
    (mul_le_mul_of_nonneg_left hEDivTCubeLeEDivT hCardDNonneg).trans hCardMulEDivTLeE
  have hScaledErrorTermNonneg : 0 ≤ (Fintype.card w.D : ℝ) * (1000 * entropyScale (2 * τ₁) sc.T) := by
    unfold entropyScale; positivity
  have hCardDMulEOneNonneg : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := mul_nonneg hCardDNonneg he0
  have hTSqGe : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [hT]
  have hEMulBound := mul_le_mul_of_nonneg_left hTSqGe hep.le
  have hCardDErrorSumEq : (Fintype.card w.D : ℝ) * (1000 * e₁ + 1000 * entropyScale (2 * τ₁) sc.T) =
      1000 * ((Fintype.card w.D : ℝ) * e₁) + (Fintype.card w.D : ℝ) * (1000 * entropyScale (2 * τ₁) sc.T) := by
    ring
  rw [hCardDErrorSumEq]
  linarith

end ZetaTheory.RealizationSystem
