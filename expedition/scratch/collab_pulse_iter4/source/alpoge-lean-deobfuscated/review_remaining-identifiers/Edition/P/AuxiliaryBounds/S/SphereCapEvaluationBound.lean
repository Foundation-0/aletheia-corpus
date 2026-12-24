/- Reading edition
Combines an elementary real-inequality assembly with cap estimates to give, for large
parameters, an upper bound on a reduced Gram pairing by a logarithmic residue norm plus a
square-root correction.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.G.GoodConfigurationBlockLocality
public import P.AuxiliaryBounds.T.TransvectionStepForMainHeight
public import P.AuxiliaryBounds.C.ConeWitnessFromBandApproximation
public import P.AuxiliaryBounds.S.ScaledMixtureDistanceAndGram
public import P.AuxiliaryBounds.S.SignedDigitFiltrationSteps
public import P.AuxiliaryBounds.M.MainHeightParameterSelection
public import P.ZeroEstimates.F.FiltrationIsometryDisplacementBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cap_bound_assembly {Y κ' υ d A pairBound2 UniformResiduesBelowDepth gramError e coeff7 cardBound slackBound : ℝ} (hPowDvdPow : 0 ≤ d)
    (hd : d ^ 2 ≤ 2 * gramError + 2 * (50 * e) * (pairBound2 + UniformResiduesBelowDepth)) (hcap : Y ≤ κ' - υ + 0 + d * A + coeff7 * pairBound2)
    (he0 : 0 ≤ e) (hSumLe32 : pairBound2 + UniformResiduesBelowDepth ≤ 3 * cardBound ^ 3 + cardBound ^ 2) (hP : pairBound2 ≤ 2 * cardBound ^ 3 + cardBound ^ 2)
    (hA : A ≤ cardBound) (hNormNonneg5 : 0 ≤ A) (he : 100 * e * (3 * cardBound ^ 3 + cardBound ^ 2) ≤ slackBound)
    (hCoeffLe11 : coeff7 * (2 * cardBound ^ 3 + cardBound ^ 2) ≤ slackBound) (hCoeffNonneg7 : 0 ≤ coeff7) :
    Y ≤ κ' - υ + cardBound * √(2 * gramError + slackBound) + slackBound := by
  have h1 : 2 * (50 * e) * (pairBound2 + UniformResiduesBelowDepth) ≤ 100 * e * (3 * cardBound ^ 3 + cardBound ^ 2) := by
    have := mul_le_mul_of_nonneg_left hSumLe32 (by positivity : (0 : ℝ) ≤ 100 * e)
    linarith
  have hds : d ≤ √(2 * gramError + slackBound) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : d * A ≤ cardBound * √(2 * gramError + slackBound) := by
    calc d * A ≤ √(2 * gramError + slackBound) * cardBound := mul_le_mul hds hA hNormNonneg5 (Real.sqrt_nonneg _)
      _ = cardBound * √(2 * gramError + slackBound) := mul_comm _ _
  have h3 : coeff7 * pairBound2 ≤ slackBound := le_trans (mul_le_mul_of_nonneg_left hP hCoeffNonneg7) hCoeffLe11
  linarith

theorem exists_threshold_weighted_log_bound (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2), tolerance2 ≤ (sc.T ^ 5)⁻¹ →
      K.IsAdmissibleProfileFamily AlgNumbers a → (Fintype.card ν : ℝ) ≤ cardBound ^ 4 →
    ∀ X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ), Uniform2 (fun o γ => X γ o) → norm2 (Λ.point2 X) ^ 2 ≤ cardBound ^ 6 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ (hpos : K.U.IsAdmissibleExtension fun α => AlgNumbers (pos α)),
    ∀ (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      Uniform2 (fun o => ((fun γ => X γ o), (fun α => W α o))) → underlyingPrime p ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * AlgNumbers (pos α) / 4) →
    ∀ u : (w.A.res p.1.P).M.F,
      (u = 0 ∨ u = w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) hpos fun α => X (pos α))) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) → ∀ gramError υ : ℝ, 0 ≤ gramError →
      pairing2 (w.restrictValue p (Λ.point2 X)) u ≤ pairing2 u (w.restrictValue p (Λ.point2 (transvectSelectedRows w X pos W))) + gramError →
      υ ≤ pairing2 u (reducedResidueMixture w p X pos t) →
      pairing2 (w.restrictValue p (Λ.point2 X)) (reducedResidueMixture w p X pos t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ +
          cardBound * √(2 * gramError + sc.T ^ (-10 : ℤ)) + sc.T ^ (-10 : ℤ) := by
  obtain ⟨c₁, h₁⟩ := GlobalEstimates.exists_threshold_transvect_rows_cancels hH
  obtain ⟨c₂, h₂⟩ := GlobalEstimates.exists_cone_witness_of_band_approx hH
  obtain ⟨c₃, h₃⟩ := GlobalEstimates.main_height_parameter_bounds (L := L)
  refine ⟨max 1000 (max c₁ (max c₂ c₃)), le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ hLambdaSpec hValid hν X hX hΦ pos hinj hpos ω _ W hXW hWAux2
    hMainAux2 u hu t ht gramError υ hDef16 hGramLe10 hUpsilonLe
  have hG : GlobalEstimates.GoodConfiguration K AlgNumbers a Λ X pos ω W := ⟨hLambdaSpec, hValid, hν, hX, hΦ, hinj, hXW, hWAux2, hMainAux2⟩
  obtain ⟨k, boxBound, filtration, hk, hInW, hBX, hWMem, hWAux, hXSpec⟩ := GlobalEstimates.exists_local_off_block_decomposition hG
  obtain ⟨hyF, hyBound, hdy, hyX, hKey, hyMem⟩ :=
    h₁ c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG k boxBound filtration hk hInW hBX hWMem hWAux hXSpec
  obtain ⟨huF, huBound, hdu, huX, huMem, huAux⟩ :=
    h₂ c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG k boxBound filtration hk hInW hBX hWMem hWAux hXSpec hpos u hu
  obtain ⟨hFn, han, he, hAuxEstimate⟩ :=
    h₃ c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG filtration hWMem t ht
  obtain ⟨auxiliary, filtrationF, C, hCBound, hC, hκ, hAuxCancels, hFCancels, hBoundAux, hFa⟩ := GlobalEstimates.scaled_mixture_dist_and_gram_nonneg hG hk hInW hBX hWMem hWAux hXSpec t ht
  have hg : Isometry (fun z : (w.A.res p.1.P).M.F => k • z) := isometry_smul _ k
  have hSmulAdd : ∀ x x' : (w.A.res p.1.P).M.F, k • (x ⊞₂ x') = k • x ⊞₂ k • x' := fun x x' => by
    simp only [EquivariantModel.smul_eq_actOn]; exact EquivariantModel.actOn_add _ k x x'
  have h0 : k • (0 : (w.A.res p.1.P).M.F) = 0 := by
    simp only [EquivariantModel.smul_eq_actOn]; exact EquivariantModel.actOn_zero _ k
  have hFiltrationSpec := GlobalEstimates.signedDigit_filtration_compatible (w.A.res p.1.P) filtration
  have hBoxBoundSpec := GlobalEstimates.signedDigit_filtration_compatible (w.A.res p.1.P) boxBound
  have hTopNegCancelsZero : Filtration2.CancelsOnSteps (filtration.top (w.A.res p.1.P)) (filtration.neg2 (w.A.res p.1.P)) 0 := by
    rw [hFiltrationSpec.compatible_iff_inner_add_eq_zero]; simp
  have hZeroOppositeZero : Filtration2.IsOpposite (0 : (w.A.res p.1.P).M.F) 0 := by unfold Filtration2.IsOpposite; simp
  have hGramReducedLe : pairing2 (w.restrictValue p (Λ.point2 X)) u ≤ pairing2 u (k • w.restrictValue p (Λ.point2 X)) + gramError := by rw [hyX]; exact hGramLe10
  have hdist := LowerBound.combined_displacement_sq_le (fun z => k • z) hg hSmulAdd h0 hFiltrationSpec hyF huF auxiliary hyBound huBound hdy hdu hGramReducedLe
  have hCombinedCancellation := GlobalEstimates.cancelsOnSteps_box _ boxBound (GlobalEstimates.cancelsOnSteps_box _ boxBound hKey huX) hFCancels
  have hC' : filtrationF ⊞₂ C = 0 ⊞₂ filtration.top (w.A.res p.1.P) := by rw [zero_box]; exact hC
  have hcap := LowerBound.gram_le_of_combined_displacement (fun z => k • z) hg hSmulAdd h0 (H := 0) (υ := υ) hFiltrationSpec hyF huF auxiliary hBoxBoundSpec hCombinedCancellation hAuxCancels
    hBoundAux hC' hTopNegCancelsZero hZeroOppositeZero hFa (hyMem C hCBound) (huMem C hCBound) (by simp) (by simp) hyBound.le huBound.le hκ (by simp) hUpsilonLe
  have hCardBoundNonneg : (0 : ℝ) ≤ cardBound := by linarith [K.cardBound_ge_hundred]
  have hReducedNormLeCube : norm2 (w.restrictValue p (Λ.point2 X)) ≤ cardBound ^ 3 := by
    rw [(w.degree_reduce p (Λ.point2 X)).2]
    have hModelNormNonneg : 0 ≤ norm2 (Λ.point2 X) := by simp [norm2]
    exact (pow_le_pow_iff_left₀ hModelNormNonneg (by positivity) two_ne_zero).1 (by rw [← pow_mul]; simpa using hΦ)
  have nb : ∀ x y : (w.A.res p.1.P).M.F, norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := fun x y => by
    have h := dist_triangle (x ⊞₂ y) x 0
    rw [dist_comm (x ⊞₂ y) x, dist_self_box] at h
    have e1 : norm2 (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
    have e2 : norm2 x = dist x 0 := rfl
    linarith
  have hP1 := nb (w.restrictValue p (Λ.point2 X) ⊞₂ u) (filtration.top (w.A.res p.1.P))
  have hP2 := nb (w.restrictValue p (Λ.point2 X)) u
  have he0 : 0 ≤ sc.e := by linarith [dist_nonneg.trans hdy]
  have hCoeffNonneg7 : 0 ≤ (Fintype.card κ : ℝ) * (2 * entropyScale (sc.τ / 4) sc.T) := by unfold entropyScale; positivity
  have hNormUNonneg : 0 ≤ norm2 u := by simp [norm2]
  exact cap_bound_assembly dist_nonneg hdist hcap he0 (by nlinarith) (by nlinarith) han (by simp [norm2]) he hAuxEstimate hCoeffNonneg7

end ZeroEstimates.Field.Quantitative2.LowerBound
