/- Reading edition
Extracts a uniform scale exponent from the band-approximant hypothesis for Galois number
fields to approximate row-shifted residue families across primes within a high
inverse-power scale error.
-/

module
public import P.ZeroEstimates.P.ProfilePerturbationData
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.S.ScalarSumsOfWitnesses
public import P.ZeroEstimates.F.FiniteIntegerStepApproximationPart2
public import P.ZeroEstimates.G.GoodPointScalingAndResidueExistence
public import P.ZeroEstimates.S.ScaledIntegerStepApproximation
public import P.ZeroEstimates.S.ScalingAndApproximationCongruence
public import P.ZeroEstimates.D.DistinguishedShiftLiftError
public import P.ZeroEstimates.S.ShiftedConjugateResidueApproximation
public import P.ZeroEstimates.D.DistinguishedShiftRowShear
public import P.ZeroEstimates.P.PolynomialBoundsForShiftErrors
public import P.ZeroEstimates.P.PolynomialScaleErrorEstimates
public import P.ZeroEstimates.C.ConeCombinationMomentAndDistanceLaws
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

open Classical in
theorem exists_profile_perturbation_dist_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (hH : BandApproximantExists L) :
    ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c' sc g → w.Support2 sc.ω →
      w.supportedSet ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
      (N : ℕ) [NeZero N] (AlgNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c' σ₀ σ₁ bound12 indexType2 N AlgNumbers),
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, |v| ≤ (k : ℤ) + 2 →
    ∃ z : w.W.M.F, w.isFiniteBasic z ∧ IsIntegerStep z (⌈2 * transfer16.betaScale2 * sc.T ^ 4⌉₊ + 4) ∧ w.integratedScore z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.ForMostGoodPrimes (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
          w.conjugatesNearResidues P sc.n (sc.τ / 4) E transfer16.V →
          dist (w.reduce2 P z) (w.toBase5.coneSum2 P sc.n transfer16.b
            (rowShear2 E (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤
            g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, hCH⟩ := hH 200
  refine ⟨3 * cH + 1001, by omega, ?_⟩
  intro w sc g hLimitHyp hIn hInputAux σ₀ σ₁ _ _ _ _ bound12 indexType2 _ _ _ _ N _ AlgNumbers _ transfer16 k hk v hv
  have hLimitAtT : w.HasWitnessAtScale cH sc g sc.T := (Setup2.HasBalancedWitness.mono w (by omega) hLimitHyp).2
  obtain ⟨⟨he, -⟩, -, -, hTPowLeBeta, hlo, hΛ, -, -, -⟩ := hLimitHyp.1
  have hT := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTPowTwoHundredLeBeta : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hTPowLeBeta
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowTwoHundredLeBeta
  have hHundredLeBetaT : 100 ≤ g.β * sc.T := by nlinarith
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by linarith
  have hActivityAux := transfer16.betaLower
  have hBetaBound := transfer16.betaUpper
  have hActivityNonneg : 0 ≤ transfer16.betaScale2 := by linarith
  have hCoeActivityEq : ((transfer16.betaScale2.toNNReal : ℝ)) = transfer16.betaScale2 := Real.coe_toNNReal _ hActivityNonneg
  have hOneLeBetaTPow : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1001) := one_le_pow₀ hOneLeBetaT
  have hThousandLeExponent : 1000 ≤ 3 * cH + 1000 := by omega
  have hD1 : 1 ≤ Fintype.card w.D := w.one_le_card_index
  have hOneLeCardDReal : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hD1
  have hAutCardEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_index_eq_finrank2, ← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L
  have hIndexCardLeT : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, hAutCardEqCardD]; push_cast; linarith [transfer16.card]
  have hOneLeIndexCard : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := Fintype.card_pos
  have hOneLeIndexCardReal : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := by exact_mod_cast hOneLeIndexCard
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) transfer16.card
  have hWNonneg : 0 ≤ w.supportedSet := le_trans (by positivity) w.card_index_le_scale
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by norm_num))
  have hTauLeInvTPow : sc.τ ≤ (sc.T ^ 1000)⁻¹ := tau_le_inv_pow_1000 hT (by omega : 1000 ≤ 3 * cH + 1001) sc.tPowInvPos he sc.tauBound2
  have hSevenLePrime : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.bounded2 P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1001) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hOneLeBetaT (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have hAlphaFamily : ∀ α, Uniform2 (DistinguishedCoordinateShift.extendWithShiftedX transfer16 v α) := fun α => by
    cases α with
    | none => exact DistinguishedCoordinateShift.nondegenerate_shifted_pair transfer16 v
    | some γ => exact transfer16.uniformBound2 γ
  have hLeExpOfCardLogLe : ∀ x : ℕ, 0 < x → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T → (x : ℝ) ≤ Real.exp sc.T := by
    intro x hx h
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hLogNonneg38 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    have : Real.log x ≤ sc.T := le_trans (le_mul_of_one_le_left hLogNonneg38 hOneLeCardDReal) h
    exact (Real.log_le_iff_le_exp hx').1 this
  have hLargeXEstimate : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1001) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT (by omega : cH ≤ 3 * cH + 1001)) h.le
      linarith
  have hEntryLeN : (AlgNumbers (.inr transfer16.j) : ℝ) ≤ N := by
    have : (AlgNumbers (.inr transfer16.j) : ℝ) ≤ AlgNumbers (.inr transfer16.j) * sc.T ^ (3 * cH + 1001) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)
    linarith [transfer16.cardBounds.1]
  have hAlphaLowerBound : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (DistinguishedCoordinateShift.optionModulus4 N AlgNumbers α : ℝ) := fun α => by
    cases α with
    | none => exact hLargeXEstimate _ (((transfer16.qBounds _).1).trans hEntryLeN) (by positivity)
    | some γ => exact hLargeXEstimate _ (transfer16.qBounds γ).1 (by positivity)
  have hAlphaLeExpT : ∀ α, (DistinguishedCoordinateShift.optionModulus4 N AlgNumbers α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact hLeExpOfCardLogLe N (NeZero.pos N) transfer16.cardBounds.2
    | some γ => exact hLeExpOfCardLogLe _ (NeZero.pos _) (transfer16.qBounds γ).2
  have J : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω i.2 (DistinguishedCoordinateShift.optionModulus4 N AlgNumbers i.1) sc.n (transfer16.a i)
      (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹ (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun i =>
    Classical.choice (hCH w i.2 sc g hLimitAtT (transfer16.a i) (DistinguishedCoordinateShift.optionModulus4 N AlgNumbers i.1) (transfer16.toBoundedStep i) (transfer16.nonneg6 i)
      (transfer16.le_one i) (hAlphaLowerBound i.1) (hAlphaLeExpT i.1))
  have hGAux := g.betaPos
  have hBetaTPowLeLambda : (g.β * sc.T) ^ (3 * cH + 1000) ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ hOneLeBetaT (by omega)) hΛ
  obtain ⟨-, ⟨y, hyR, -, hyAux⟩, -⟩ := w.scaled_box_sum_error_bound (δ := (sc.T ^ 200)⁻¹) J transfer16.toBoundedStep
    (DistinguishedCoordinateShift.extendWithShiftedX transfer16 v) hAlphaFamily (fun _ => 1) (fun _ => le_rfl)
    (N := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) le_rfl hOneLeIndexCard (one_le_pow₀ hOneLeT) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)) (by positivity) (by positivity) hIn
    (DistinguishedCoordinateShift.scaled_log_term_le_lambda hT hOneLeBeta hOneLeIndexCardReal hIndexCardLeT (Nat.cast_nonneg _) hCardDLeT hWNonneg hInputAux hBetaTPowLeLambda)
  simp only [one_mul] at hyAux
  have hActivitySmul := Setup2.GaloisConeSumApproximation.smul w transfer16.toBoundedStep hyAux transfer16.betaScale2.toNNReal
  have hy1 := IsRat.smul4 hyR transfer16.betaScale2.toNNReal
  have hb : ∀ i, IsDecreasingProfile sc.n (transfer16.b i) := fun i => IsDecreasingProfile.smul (transfer16.toBoundedStep i) transfer16.betaScale2.toNNReal
  have hCardRatioLeInvTPow : (Fintype.card w.D : ℝ) * ((((k + 2) * AlgNumbers (.inr transfer16.j) : ℕ)) : ℝ) / N ≤ 3 * (sc.T ^ 939)⁻¹ := by
    have hEntryPos : (0 : ℝ) < AlgNumbers (.inr transfer16.j) := by exact_mod_cast NeZero.pos _
    have hD0 : (0 : ℝ) < Fintype.card w.D := by linarith
    have hNPos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have hEntryTPowLeNDivCard : (AlgNumbers (.inr transfer16.j) : ℝ) * sc.T ^ (3 * cH + 1000) ≤ N / Fintype.card w.D := by
      rw [le_div_iff₀ hD0]
      have h1 := transfer16.cardBounds.1
      have e1 : sc.T ^ (3 * cH + 1001) = sc.T ^ (3 * cH + 1000) * sc.T := pow_succ _ _
      rw [e1] at h1
      have hp : 0 ≤ (AlgNumbers (.inr transfer16.j) : ℝ) * sc.T ^ (3 * cH + 1000) := by positivity
      calc (AlgNumbers (.inr transfer16.j) : ℝ) * sc.T ^ (3 * cH + 1000) * Fintype.card w.D
          ≤ (AlgNumbers (.inr transfer16.j) : ℝ) * sc.T ^ (3 * cH + 1000) * sc.T := mul_le_mul_of_nonneg_left hCardDLeT hp
        _ = (AlgNumbers (.inr transfer16.j) : ℝ) * (sc.T ^ (3 * cH + 1000) * sc.T) := by ring
        _ ≤ N := h1
    have h2 := scaled_ratio_le_three_inv_pow_939 hT hThousandLeExponent hk hEntryPos hEntryTPowLeNDivCard
    have e : (Fintype.card w.D : ℝ) * ((((k + 2) * AlgNumbers (.inr transfer16.j) : ℕ)) : ℝ) / N
        = ((k : ℝ) + 2) * AlgNumbers (.inr transfer16.j) / (N / Fintype.card w.D) := by
      push_cast
      field_simp
    rw [e]
    exact h2
  have hsum : 2 * (sc.τ / 4) + Fintype.card w.D * ((((k + 2) * AlgNumbers (.inr transfer16.j) : ℕ)) : ℝ) / N ≤
      (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := tau_half_add_error_le_inv_pow_804 hT sc.tauPos.le hTauLeInvTPow hCardRatioLeInvTPow
    linarith
  have hmono : ∀ (P : Nat.Primes) {ε ε' : ℝ}
      (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n)) (V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L),
      w.conjugatesNearResidues P sc.n ε E V → ε ≤ ε' → w.conjugatesNearResidues P sc.n ε' E V :=
    fun P _ _ E V h hle => ⟨h.1, fun α τ' => (h.2 α τ').trans hle⟩
  have hvAux := DistinguishedCoordinateShift.shifted_integer_lift_error_le transfer16 v hv
  have hExistsEForPrime : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.T ^ (4 * 200 + 4))⁻¹ E (fun α => w.galoisIntegerLift 1 (DistinguishedCoordinateShift.extendWithShiftedX transfer16 v α)) := by
    intro P hP
    obtain ⟨E, hE⟩ := Setup2.exists_residue_conjugates_of_profile (by omega) hLimitHyp hIn transfer16 P hP
    exact ⟨_, hmono P _ _ (DistinguishedCoordinateShift.conjugatesNearResidues_shift transfer16 P sc.n v E hE hvAux) hsum⟩
  have hForallPrimeE : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      Uniform2 (fun o i => E i o) → norm2 (w.toBase5.coneSum2 P sc.n transfer16.b E) ≤ transfer16.betaScale2 * sc.T := by
    intro P hP E hE
    refine (w.toBase5.norm_cone_sum_le P (hSevenLePrime P hP) hb (ϱ := transfer16.betaScale2.toNNReal) (fun i μ _ => ?_) hE).trans ?_
    · show transfer16.betaScale2.toNNReal * transfer16.a i 0 μ ≤ transfer16.betaScale2.toNNReal
      exact mul_le_of_le_one_right (by positivity) (transfer16.le_one i 0 μ)
    · rw [hCoeActivityEq]
      apply mul_le_mul_of_nonneg_left _ hActivityNonneg
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := hSevenLePrime P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
      have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPLeY
      have hLogNonneg38 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left hLogPLeLogY (Nat.cast_nonneg _)) sc.depthBound2
      have key := mul_le_mul hIndexCardLeT hnl (mul_nonneg (Nat.cast_nonneg _) hLogNonneg38) hTPos.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self hTPos.le
  obtain ⟨hCastAux, hCastEstimate⟩ := size_mul_inv_pow_add_inv_pow_bound hT hIndexCardLeT
  obtain ⟨he1, hfin⟩ := combined_error_le_beta_inv_pow_190 hT (Nat.cast_nonneg _) hIndexCardLeT hTPowTwoHundredLeBeta hBetaBound
  obtain ⟨z, hzSpec, hzAux, hzEstimate, -, hzy⟩ := w.exists_integer_step_approx_of_rat (ζ := sc.T) hb hy1 hActivitySmul hIn
    (lt_of_le_of_lt hCastAux hCastEstimate) hExistsEForPrime (fun P hP E hE => hForallPrimeE P hP E (by convert hE)) (le_trans hOneLeBeta hActivityAux) hT hTPos.le le_rfl (by positivity)
    (by rw [hCoeActivityEq]; exact mul_le_of_le_one_right hActivityNonneg he1)
  refine ⟨z, hzSpec, hzAux, ?_, ?_⟩
  · refine hzEstimate.trans (hy1.ht.trans ?_)
    rw [hCoeActivityEq]
    refine le_trans (DistinguishedCoordinateShift.weighted_log_term_le_power hT hOneLeBeta hOneLeIndexCardReal hIndexCardLeT hWNonneg hInputAux hActivityNonneg hBetaBound) ?_
    exact pow_le_pow_right₀ hOneLeBetaT (by omega)
  ·
    refine PrimeWeights2.ForMostGoodPrimes.mono _ hActivitySmul hCastAux (fun P hP hQ E hE => ?_)
    have hSumMono := hmono P _ _ (DistinguishedCoordinateShift.conjugatesNearResidues_shift transfer16 P sc.n v E hE hvAux) hsum
    have hd := hQ _ hSumMono
    change dist _ (w.toBase5.coneSum2 P sc.n transfer16.b _) ≤ _ at hd
    rw [DistinguishedCoordinateShift.shift_coord_model_eq_row_shear_scale transfer16 P (hSevenLePrime P hP) E (by convert hE.1), hCoeActivityEq] at hd
    have hz' := hzy
    rw [hCoeActivityEq] at hz'
    calc dist (w.reduce2 P z) (w.toBase5.coneSum2 P sc.n transfer16.b
          (rowShear2 E (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ) (v : ZMod ((P : ℕ) ^ sc.n))))
        ≤ dist (w.reduce2 P z) (w.reduce2 P (transfer16.betaScale2.toNNReal • y)) + dist (w.reduce2 P (transfer16.betaScale2.toNNReal • y))
          (w.toBase5.coneSum2 P sc.n transfer16.b
            (rowShear2 E (none, transfer16.τ) (some (.inr transfer16.j), transfer16.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) :=
          dist_triangle _ _ _
      _ ≤ dist z (transfer16.betaScale2.toNNReal • y) +
          transfer16.betaScale2 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * (sc.T ^ 200)⁻¹ +
            (sc.T ^ 200)⁻¹) := add_le_add (w.dist_reduceAt_le P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end ZeroEstimates.Field.Quantitative2
