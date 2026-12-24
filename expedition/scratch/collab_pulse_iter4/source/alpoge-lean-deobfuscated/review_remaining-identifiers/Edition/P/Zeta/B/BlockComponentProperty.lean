/- Reading edition
Assuming band approximants exist, asserts for large parameters and nondegenerate inputs a
property of each block component indexed by a pair, with the conclusion elided in this
excerpt.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.Zeta.T.TowerGatherComparison
public import P.Zeta.E.ExponentialBandMembership
public import P.Zeta.B.BlockComponentNonemptiness
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.J.JointCoordinateLocalityAndMoments
public import P.ZeroEstimates.W.WeightedBoxSumsOfApproximants
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance
public import P.Zeta.P.PowerParameterArithmetic
public import P.ZeroEstimates.J.JointResidueApproximationAndConeDistance
public import P.ZeroEstimates.R.RenamingEquivarianceOfPermutationEncoding

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open OutputSplit.ParameterArithmetic2

namespace OutputSplit.BlockComponents


set_option maxHeartbeats 800000 in
theorem block_component_property_of_nondegenerate (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
    ∀ bi : Fin Support2.I × Fin R.componentInterval,
      (haveI := Support2.qNeZero; R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S (.inr bi))) Support2.q (X (.inr bi))).mean2 = 0 ∧
      Support2.w.PathApproximation (haveI := Support2.qNeZero; R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S (.inr bi))) Support2.q (X (.inr bi)))
        (Support2.x ^ ((a + 12) * (cH + 1))) (Support2.h * Support2.x ^ (-(10 * a + 70))) (Support2.x ^ (-(2 * a + 20))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨cG, hG⟩ := ExponentialBands.exists_scale_grid_for_profiles (L := L) β₀ A a K₀ Q cH
  obtain ⟨threshold, hBound⟩ := ComponentNonempty.nonempty_block_component_structure hH β₀ A a K₀ Q cH
  refine ⟨max cF (max cG threshold), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨firstThreshold, hFirstEstimate⟩ := hF bound5 (le_trans (le_max_left _ _) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨secondThreshold, hSecondEstimate⟩ := hG bound5 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨thirdThreshold, hThirdEstimate⟩ := hBound bound5 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) windowProfileFamily2 upperExponent c B
  refine ⟨max (max firstThreshold secondThreshold) (max thirdThreshold (100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun Support2 R hx X blockPoints hXSpec bi => ?_⟩
  have := Support2.qNeZero
  have hxF : firstThreshold ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hSecondThresholdLeX : secondThreshold ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxJ : thirdThreshold ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxd : 100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ Support2.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  rw [← hd] at hxd
  obtain ⟨-, -, -, hFirstAux, hFirstBound, -⟩ := hFirstEstimate Support2 R hxF
  obtain ⟨g, -, -, -, -, hgSpec⟩ := hSecondEstimate Support2 R hSecondThresholdLeX bi
  have J := fun τ => (hThirdEstimate Support2 R hxJ bi τ).some
  have hXInrNondegenerate : Uniform2 (X (.inr bi)) := R.primary_coordinate_nondegenerate hXSpec (.inr bi)
  have hOneLeD : 1 ≤ d := by rw [hd]; exact Fintype.card_pos
  have hOneLeDReal : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD
  have hx1 : 1 ≤ Support2.x := by linarith
  have hx0 : 0 < Support2.x := by linarith
  have hdx : 8 * (d : ℝ) ≤ Support2.x := by linarith
  have ha : 0 ≤ a := R.ha0_2
  have hD1 : (1 : ℝ) ≤ Fintype.card Support2.w.D := by exact_mod_cast Support2.w.one_le_card_index
  have hCardDLe : (Fintype.card Support2.w.D : ℝ) ≤ Support2.w.supportedSet := Support2.w.card_index_le_scale
  have hOneLeScale : 1 ≤ Support2.w.supportedSet := hD1.trans hCardDLe
  have hLogXLeX : Real.log Support2.x ≤ Support2.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hScaleLeX : Support2.w.supportedSet ≤ Support2.x := by
    have h1 : Support2.w.supportedSet ≤ Support2.w.supportedSet ^ 10 := le_self_pow₀ hOneLeScale (by norm_num)
    have h2 := Support2.hSieve2.scale_le_S
    linarith
  have hCardDLeX : (Fintype.card Support2.w.D : ℝ) ≤ Support2.x := hCardDLe.trans hScaleLeX
  have hHundredLeZ : 100 ≤ R.Z := R.hundred_le
  have hOneLeZ : 1 ≤ R.Z := by linarith
  have hh : R.Z ^ 100 ≤ Support2.h := (pow_le_pow_right₀ hOneLeZ (by omega)).trans R.hZPowLeH
  have hOneLeH : 1 ≤ Support2.h := (one_le_pow₀ hOneLeZ).trans hh
  have hc1 : 1 ≤ c := R.hOneLeCH.trans R.hCHLeC
  have hHundredLeT : 100 ≤ Support2.sc.T := Support2.sc.hundred_le_T
  have hOneLeHT : 1 ≤ Support2.h * Support2.sc.T := one_le_mul_of_one_le_of_one_le hOneLeH (by linarith)
  have hHTLeG : Support2.h * Support2.sc.T ≤ Support2.sc.G := (le_self_pow₀ hOneLeHT (by omega)).trans Support2.hSieve2.scaleCondition
  have hHTLeLo : Support2.h * Support2.sc.T ≤ Support2.sc.lo := (le_self_pow₀ hOneLeHT (by omega)).trans Support2.hSieve2.lamLower
  have hOneLeLambda : 1 ≤ Support2.sc.ω.Λ := (one_le_pow₀ hOneLeHT).trans Support2.hSieve2.lambdaLe
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hxp : 1 ≤ Support2.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have hXPowLeZ3 : Support2.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hOneLeQ
    calc Support2.x ^ (4 * (a + 30)) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (by linarith) h1
      _ ≤ R.Z := R.hZLower
  have hxLeZ : Support2.x ≤ R.Z := by
    have : Support2.x ≤ Support2.x ^ (4 * (a + 30)) := by
      conv_lhs => rw [← Real.rpow_one Support2.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have hExponentNonneg : 0 ≤ 4 * (a + 30) := by linarith
  have hxPowLeZCube : Support2.x ^ (10 * a + 70) ≤ R.Z ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (rpow_mul_nat_le_pow hx1 hExponentNonneg hXPowLeZ3 3)
  have hxPowLeZPowFive : Support2.x ^ (20 * (a + 12)) ≤ R.Z ^ 5 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (rpow_mul_nat_le_pow hx1 hExponentNonneg hXPowLeZ3 5)
  have hP2 : Support2.x ^ (8 * a + 240) ≤ R.Z ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (rpow_mul_nat_le_pow hx1 hExponentNonneg hXPowLeZ3 2)
  have hXPowLeQZero : Support2.x ^ ((a + 12) * cH) ≤ R.q₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans R.hqZeroLower
  have hQZeroLeZ : (R.q₀ : ℝ) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      le_self_pow₀ hOneLeQ (by have := Fintype.card_pos (α := L ≃ₐ[ℚ] L); omega)
    calc (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := h1
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) hxp
      _ ≤ R.Z := R.hZLower
  have hRZeroLeZ : Support2.x ^ ((a + 12) * cH) ≤ R.Z := hXPowLeQZero.trans hQZeroLeZ
  have hOneLeXPow : 1 ≤ Support2.x ^ ((a + 12) * cH) :=
    Real.one_le_rpow hx1 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hHundredLeNewT : 100 ≤ R.sc'.T := R.sc'.hundred_le_T
  have hNewTPos : 0 < R.sc'.T := by linarith
  have hOneLeCard : 1 ≤ windowProfileFamily2 := by
    rcases Nat.eq_zero_or_pos windowProfileFamily2 with h0 | h0
    · have key : ∀ k : ℕ, k = 0 → R.Z ^ k = 1 := fun k hk => by rw [hk, pow_zero]
      have h := R.sc'.hundred_le_T
      have h2 : R.sc'.T = 1 := R.hTPrimeEq.trans (key windowProfileFamily2 h0)
      linarith
    · exact h0
  have hZLeT4 : R.Z ≤ R.sc'.T := by rw [R.hTPrimeEq]; exact le_self_pow₀ hOneLeZ (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = R.sc'.T⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsMulTEqOne : s * R.sc'.T = 1 := by rw [hs]; exact inv_mul_cancel₀ hNewTPos.ne'
  have hs1 : s ≤ 1 / 100 := by rw [hs, one_div]; exact inv_anti₀ (by norm_num) hHundredLeNewT
  have hePrimeLeS : R.sc'.e ≤ s := by rw [hs, ← one_div]; exact R.sc'.power_bound
  have hTauLeSPowEight : R.sc'.τ ≤ s ^ 8 := by
    have h1 : R.sc'.e / R.sc'.T ≤ s ^ 2 := by
      rw [div_eq_mul_inv, ← hs, sq]; exact mul_le_mul_of_nonneg_right hePrimeLeS hs0.le
    have h2 : 0 ≤ R.sc'.e / R.sc'.T := div_nonneg R.sc'.tPowInvPos.le hNewTPos.le
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.tauBound2
      _ ≤ (s ^ 2) ^ 4 := pow_le_pow_left₀ h2 h1 4
      _ = s ^ 8 := by rw [← pow_mul]
  have hTauTermLeFourSSq : ZeroEstimates.entropyScale (2 * R.sc'.τ) R.sc'.T ≤ 4 * s ^ 2 :=
    entropy_bound_le_sq R.sc'.tauPos.le hs0 hs1 hsMulTEqOne hTauLeSPowEight
  have heLeSPowFour : R.sc'.e ≤ s ^ 4 := by
    rw [R.e'_eq, hs, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) R.hFourLeExponent)
  have heTSqLeSSq : R.sc'.e * R.sc'.T ^ 2 ≤ s ^ 2 := by
    have h : s ^ 4 * R.sc'.T ^ 2 = s ^ 2 := by
      calc s ^ 4 * R.sc'.T ^ 2 = s ^ 2 * (s * R.sc'.T) ^ 2 := by ring
        _ = s ^ 2 := by rw [hsMulTEqOne]; ring
    rw [← h]; exact mul_le_mul_of_nonneg_right heLeSPowFour (by positivity)
  have hsSqLeNegPow : s ^ 2 ≤ Support2.x ^ (-(8 * a + 240)) := by
    rw [Real.rpow_neg hx0.le, hs, inv_pow]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (hP2.trans (pow_le_pow_left₀ (by linarith) hZLeT4 2))
  have hn : Support2.sc.n ≤ Support2.exponentBound := by
    have hOneLeLogX : 1 ≤ Real.log Support2.x := by
      rw [Real.le_log_iff_exp_le hx0]
      have := Real.exp_one_lt_d9
      linarith
    have h1 : Support2.x ≤ Support2.x * Real.log Support2.x ^ 2 := le_mul_of_one_le_right hx0.le (one_le_pow₀ hOneLeLogX)
    rw [Support2.hSieve2.n_eq]
    exact Nat.ceil_mono h1
  have hInvLoLeTau : R.sc'.lo⁻¹ ≤ R.sc'.τ := by
    have hBetaPos : 0 < R.gridPoint.β := by
      refine lt_of_lt_of_le ?_ R.hGridBetaLower
      have : 0 < (R.q₀ : ℝ) := by linarith
      positivity
    have hxq : Support2.x ≤ (R.q₀ : ℝ) ^ 2 := by
      have h1 : Support2.x ≤ Support2.x ^ ((a + 12) * cH + 10 * (a + 8)) := by
        conv_lhs => rw [← Real.rpow_one Support2.x]
        exact Real.rpow_le_rpow_of_exponent_le hx1
          (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (Nat.cast_nonneg (α := ℝ) cH); linarith)
      exact h1.trans (R.hqZeroLower.trans (le_self_pow₀ hOneLeQ (by norm_num)))
    have hBetaLeLo : R.gridPoint.β ≤ R.sc'.lo := by
      rw [R.hLoPrimeEq]
      have hqZeroSqPos : 0 < (R.q₀ : ℝ) ^ 2 := by positivity
      have h1 : Support2.h * Support2.x / (R.q₀ : ℝ) ^ 2 ≤ Support2.h := by
        rw [div_le_iff₀ hqZeroSqPos]; nlinarith
      have h2 : Support2.h ≤ Support2.h * Support2.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
      linarith [R.hGridBetaUpper]
    exact (inv_anti₀ hBetaPos hBetaLeLo).trans R.hGridAdmissible.1.1.2
  have hExistsEForPrimeAut : ∀ P ∈ R.sc'.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : SampleDomain → ZMod ((P : ℕ) ^ Support2.sc.n),
      Support2.w.nearResidues P Support2.sc.n R.sc'.τ E (Support2.w.galoisIntegerLift τ (X (.inr bi))) := by
    intro P hP τ
    have : NeZero ((P : ℕ) ^ Support2.sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPMem : P ∈ Support2.w.SubFamily := Support2.hSieve2.hActive2.2.1 (by rw [← R.hOmegaPrimeEq]; exact hP)
    have hPLeY : (P : ℝ) ≤ R.sc'.Y := (R.sc'.bounded2 P hP).2
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have hOneLeYPrime : 1 ≤ R.sc'.Y := hP1.trans hPLeY
    have hOneLeLoPrime : 1 ≤ R.sc'.lo := by rw [R.hLoPrimeEq]; linarith
    have hPPowMulLoPrimeLeQ : ((P : ℝ) ^ Support2.sc.n) * R.sc'.lo ≤ Support2.q :=
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) hPLeY _).trans (pow_le_pow_right₀ hOneLeYPrime hn))
        (by linarith)).trans hFirstBound.1
    have hPPowNonneg : 0 ≤ (P : ℝ) ^ Support2.sc.n := by positivity
    have hm : (P : ℕ) ^ Support2.sc.n ≤ Support2.q := by
      have h : ((P : ℝ) ^ Support2.sc.n) ≤ Support2.q := (le_mul_of_one_le_right hPPowNonneg hOneLeLoPrime).trans hPPowMulLoPrimeLeQ
      exact_mod_cast h
    obtain ⟨E, hESpec, hEBound⟩ := ZeroEstimates.Field.Quantitative2.exists_reduction_close Support2.w (β := τ) (σ := Unit) (q := fun _ => Support2.q)
      (X := fun _ => X (.inr bi)) (ZeroEstimates.Field.Quantitative2.NondegLift.nondegenerate_unit_family2 hXInrNondegenerate) hPMem (n := Support2.sc.n) (fun _ => hm)
    refine ⟨E (), (nondegenerate_family_iff.mp hESpec).1 (), (hEBound ()).trans ?_⟩
    have hQPos : (0 : ℝ) < Support2.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Support2.q)
    show (((P : ℕ) ^ Support2.sc.n : ℕ) : ℝ) / (Support2.q : ℝ) ≤ R.sc'.τ
    rw [div_le_iff₀ hQPos]
    push_cast
    have hLoPrimePos : 0 < R.sc'.lo := by linarith
    calc (P : ℝ) ^ Support2.sc.n = (P : ℝ) ^ Support2.sc.n * R.sc'.lo * R.sc'.lo⁻¹ := by field_simp
      _ ≤ Support2.q * R.sc'.lo⁻¹ := mul_le_mul_of_nonneg_right hPPowMulLoPrimeLeQ (inv_nonneg.2 hLoPrimePos.le)
      _ ≤ Support2.q * R.sc'.τ := mul_le_mul_of_nonneg_left hInvLoLeTau hQPos.le
      _ = R.sc'.τ * Support2.q := mul_comm _ _
  have hXNegPowPos : 0 < Support2.x ^ (-(20 * (a + 12))) := Real.rpow_pos_of_pos hx0 _
  have hXNegPowLeOne : Support2.x ^ (-(20 * (a + 12))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hx2 : Support2.x ^ (-2 : ℝ) = (Support2.x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.rpow_two]
  have hε : Support2.x ^ (-(20 * (a + 12))) ≤ 1 / (20 * Fintype.card Support2.w.D) := by
    have h1 : Support2.x ^ (-(20 * (a + 12))) ≤ Support2.x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [hx2] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : 20 * (Fintype.card Support2.w.D : ℝ) ≤ Support2.x ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (20 : ℝ) ≤ Support2.x by linarith) hx0.le
      rw [sq]; linarith
    calc Support2.x ^ (-(20 * (a + 12))) * (20 * Fintype.card Support2.w.D) ≤ (Support2.x ^ 2)⁻¹ * Support2.x ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hXPowLeT2 : Support2.x ^ ((a + 12) * ((cH : ℝ) + 1)) ≤ Support2.sc.T := by
    have h := R.hXPowLeT
    rw [← Real.rpow_mul_natCast hx0.le] at h
    push_cast at h
    exact h
  have hXPowLeMaxG : Support2.x ^ ((a + 12) * cH) ≤ max R.sc'.G Support2.sc.G :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ha])).trans (hXPowLeT2.trans (Support2.sc.threshold_le_half.trans (le_max_right _ _)))
  have hHMulXNegPowLeMaxG : Support2.h * Support2.x ^ (-(10 * a + 79)) ≤ max R.sc'.G Support2.sc.G := by
    have h1 : Support2.x ^ (-(10 * a + 79)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h2 : Support2.h ≤ Support2.h * Support2.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
    have h3 : Support2.h * Support2.x ^ (-(10 * a + 79)) ≤ Support2.h := mul_le_of_le_one_right (by linarith) h1
    exact h3.trans (h2.trans (hHTLeG.trans (le_max_right _ _)))
  have hMaxGDivEPowLeLambda : (max R.sc'.G Support2.sc.G / R.sc'.e) ^ 20 ≤ R.sc'.ω.Λ := by
    rcases le_total R.sc'.G Support2.sc.G with h | h
    · rw [max_eq_right h, R.hOmegaPrimeEq]
      have hee : Support2.sc.e ≤ R.sc'.e :=
        R.power_bound.trans (div_le_self R.sc'.tPowInvPos.le (one_le_pow₀ (by linarith)))
      have hGNonneg : 0 ≤ Support2.sc.G := by linarith [Support2.sc.threshold_le_half]
      calc (Support2.sc.G / R.sc'.e) ^ 20 ≤ (Support2.sc.G / Support2.sc.e) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg hGNonneg R.sc'.tPowInvPos.le) (div_le_div_of_nonneg_left hGNonneg Support2.sc.tPowInvPos hee) 20
        _ ≤ Support2.sc.ω.Λ := Support2.sc.lambdaLe
    · rw [max_eq_left h]; exact R.sc'.lambdaLe
  have hdist := GatherComparison.dist_tower_sum_gather_le R.ℛ (by have := R.hFourLeExponent; omega) (hFirstAux (.inr bi)) hFirstBound hn J
    (fun τ => (hgSpec τ).1) hXNegPowLeOne (le_max_left R.sc'.G Support2.sc.G) hMaxGDivEPowLeLambda hXPowLeMaxG hHMulXNegPowLeMaxG hε hXInrNondegenerate hExistsEForPrimeAut
  have hKDivMaxCubeLeLambda : ∀ K : ℝ, K / (max 1 K) ^ 3 ≤ Support2.sc.ω.Λ := fun K => by
    have h1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
    have h2 : K ≤ (max 1 K) ^ 3 := (le_max_right _ _).trans (le_self_pow₀ h1 (by norm_num))
    exact (div_le_one_of_le₀ h2 (by positivity)).trans hOneLeLambda
  obtain ⟨hsum, -⟩ := Support2.w.weighted_box_sum_path_approx (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := d)
    (by rw [hd, Finset.card_univ]) hOneLeD (fun τ => (J τ).Y (X (.inr bi))) (fun _ => (1 : ℝ≥0)) Support2.sc.ω
    Support2.hSieve2.hActive2.2.1 (R₀ := Support2.x ^ ((a + 12) * cH)) (B₀ := Support2.h * Support2.x ^ (-(10 * a + 79)))
    (e₀ := Support2.x ^ (-(20 * (a + 12)))) (S := d * (Support2.x ^ ((a + 12) * cH) + 2))
    (fun τ _ => InFixedPolar.mean2 ((J τ).outputNode _ hXInrNondegenerate)) (fun τ _ => (J τ).approx _ hXInrNondegenerate) (fun _ _ => le_rfl)
    hOneLeXPow (mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)) hXNegPowPos hXNegPowLeOne
    (lt_of_lt_of_le one_pos (le_max_left _ _)) rfl (hKDivMaxCubeLeLambda _)
  simp only [one_smul] at hsum
  have happ := ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.of_dist_le3 Support2.w hsum hdist
  refine ⟨InFixedPolar.mean2 (R.ℛ.outputNode (X (.inr bi)) (hFirstAux (.inr bi)) hFirstBound hXInrNondegenerate),
    ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono Support2.w happ ?_ ?_ ?_⟩
  · exact twice_mul_rpow_add_two_le_rpow_succ hx1 ha (Nat.cast_nonneg _) (by linarith) hdx
  · exact log_error_le_mul_rpow hx1 ha hOneLeDReal hdx hHundredLeZ hh hxLeZ (by linarith) (hScaleLeX.trans hxLeZ) hOneLeXPow hRZeroLeZ hxPowLeZCube hxPowLeZPowFive
  · exact combined_error_le_neg_rpow (by linarith) ha (by linarith) (by linarith) hCardDLeX (Real.sqrt_nonneg _) hTauTermLeFourSSq heTSqLeSSq hsSqLeNegPow

end OutputSplit.BlockComponents

end ZetaTheory
