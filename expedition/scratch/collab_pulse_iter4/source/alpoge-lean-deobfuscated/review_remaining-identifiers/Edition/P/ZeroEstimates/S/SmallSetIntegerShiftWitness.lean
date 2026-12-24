/- Reading edition
Derives integer shift witnesses for sets of at most two algebraic integers from band
approximant existence and sufficiently strong balanced scaling hypotheses.
-/

module
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.A.AvoidingIntegersAndNonzeroReductions
public import P.ZeroEstimates.R.RowShiftedPrimeApproximation
public import P.ZeroEstimates.S.ShiftedInterpolationPairingLowerBound
public import P.ZeroEstimates.T.TruncatedInfinityPairingExistence
public import P.ZeroEstimates.S.ScalingAndApproximationCongruence
public import P.ZeroEstimates.P.ParameterArithmeticEstimates
public import P.ZeroEstimates.S.ShearErrorBudgetBounds
public import P.ZeroEstimates.P.ParameterArithmeticGramBounds
public import P.ZeroEstimates.P.PerturbationTransferFiberEstimates

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_integerShiftWitness (hH : BandApproximantExists L) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
      (N : ℕ) [NeZero N] (AlgNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers)
      (F : Finset (𝓞 L)), F.card ≤ 2 → Nonempty (IntegerShiftWitness transfer16 F) := by
  classical
  obtain ⟨c', hcPos, hL⟩ := exists_profile_perturbation_dist_bound hH
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g gParam σ₀ σ₁ _ _ _ _ bound12 indexType2 _ _ _ _ N _ AlgNumbers _ transfer16 F hF
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTGeOne : (1 : ℝ) ≤ sc.T := by linarith
  have hω : w.Support2 sc.ω := gParam.2.2.1.supported4
  have hWLeT : w.supportedSet ≤ sc.T := by
    rcases le_or_gt w.supportedSet 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans gParam.2.2.2
  obtain ⟨k, hkDef⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have hkLe : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos hTPos 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ hTGeOne
    rw [hkDef]; linarith only [h1, h2, h3]
  obtain ⟨cN, hCN, hcb⟩ := exists_injective_negative_labels k F hF
  have hBalance : w.HasBalancedWitness c' sc g := Setup2.HasBalancedWitness.mono w (by omega) gParam
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hTGeOne).trans gParam.1.2.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hTGeOne
  have hYNonneg : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := PrimeWeights2.sum_weights_eq_one_of_subset sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.bounded2 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  let limitData : ProfilePerturbationData w sc g c' σ₀ σ₁ bound12 indexType2 N AlgNumbers :=
    { transfer16 with
      qBounds := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT (by omega))
          (by positivity)) (transfer16.qBounds γ).1, (transfer16.qBounds γ).2⟩
      cardBounds := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hTGeOne (by omega)) (Nat.cast_nonneg _))
          transfer16.cardBounds.1, transfer16.cardBounds.2⟩ }
  have hLAtCN := fun v : Fin k => hL w sc g hBalance hω hWLeT σ₀ σ₁ bound12 indexType2 N AlgNumbers limitData k hkLe (cN v)
    (abs_le.mpr ⟨(hcb v).1, by linarith [(hcb v).2.1]⟩)
  choose z hZSpec4 hzint hZCastSucc3 hMostPrimesBase using hLAtCN
  let D : LocalModels.Data2 w.W.M k :=
    { g := fun v => toF (upperShear2 ((cN v : ℤ) : 𝓞 L))
      det := fun v => by simp [upperShear2, Matrix.det_fin_two]
      pairwise_first_rows_independent := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply hCN
        simp [upperShear2] at hc
        first
          | exact_mod_cast hc
          | exact_mod_cast hc.symm
      z := z
      R := fun _ => transfer16.R₀
      int := hzint }
  have hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L)) := fun v => rfl
  have hR : ∀ v, D.R v = transfer16.R₀ := fun v => rfl
  obtain ⟨hI, -⟩ := SupportEstimates.good_prime_data_and_card_bound hcPos le_rfl gParam transfer16 hkDef cN hCN
    (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) D hg hR hZSpec4 hZCastSucc3 hMostPrimesBase
  obtain ⟨hnz, hParamBound, hJoint, hfl, hsq, hSumLe⟩ := SupportEstimates.fibreInterp_pairedCone_dist_sq_le hcPos le_rfl gParam transfer16 hkDef hI
  have hneg := SupportEstimates.gram_sum_lower_bound_of_transfer hcPos le_rfl gParam transfer16 hkDef hI
  have hAuxBound := SupportEstimates.firstMoment_genericFiber_le hcPos le_rfl gParam transfer16 hkDef hI
  have hfp := SupportEstimates.dist_centered_generic_le hcPos le_rfl gParam transfer16 hkDef hI
  have hfi := SupportEstimates.dist_centered_one_le hcPos le_rfl gParam transfer16 hkDef hI
  have he0 := sc.tPowInvPos
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ 900 := one_le_pow₀ hTGeOne
  have hELeInvTPow : sc.e ≤ (sc.T ^ 900)⁻¹ :=
    gParam.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hTGeOne (by omega)))
  have he1 : sc.e ≤ 1 := hELeInvTPow.trans (inv_le_one_of_one_le₀ hOneLeTPow)
  have hTauLeE : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le hTGeOne
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    exact sc.tauBound2.trans ((pow_le_of_le_one h2 (h1.trans he1) (by norm_num)).trans h1)
  have h3 : 3 * (sc.τ / 4) ≤ (sc.T ^ 900)⁻¹ := by linarith [sc.tauPos]
  have hInvTPowLeThird : (sc.T ^ 901)⁻¹ ≤ (sc.T ^ 900)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
  exact ⟨{
    k := k
    hk := hkDef
    cN := cN
    cNInjective := hCN
    cN_bounds := fun v => ⟨(hcb v).1, (hcb v).2.1⟩
    cN_not_mem := fun v => (hcb v).2.2
    D := D
    hg := hg
    hR := hR
    err := g.β ^ 2 * sc.T ^ 30
    hErrNonneg6 := by positivity
    graded_piece_map_le := le_rfl
    scaled_norm_sq_le := hnz
    generic_fiber_norm_sq_ge := hParamBound
    degree_le2 := hJoint
    hTripleNormLeErr := hfl
    sqrt_bound := hsq
    neg := hneg
    hUniformEstimate4 := by
      intro u hu hUAux t hOneLeT4 ht Θ _ _ hΘ Z hDataZ κ hκ A₀ hjNotMem3 hA
      obtain ⟨y, hy1, hy2, hYFinal⟩ := interp_lower_bound_of_unit_shift hI h3 u hu hUAux hOneLeT4 ht Z hDataZ hΘ κ (hκ.trans hInvTPowLeThird) A₀ hjNotMem3
        (fun γ hγ o o' h => congrArg (lift2 (w.galoisConjugateBasis 1)) (hA γ hγ o o' h))
      have hG : transfer16.truncatedProfileSum t A₀ = transferCost2 sc.n transfer16.b transfer16.j transfer16.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show betaScaleIndex sc g = shearGridSize (g.β * sc.T ^ 2) sc.T from rfl]; linarith [hSumLe]⟩
    hUniformEstimate3 := by
      intro t hOneLeT4 ht Θ _ _ hΘ Z hDataZ κ hκ A₀ hjNotMem3 hA
      obtain ⟨y, hy1, hy2, hYFinal⟩ := exists_step_point_pairing_bound hI h3 hOneLeT4 ht Z hDataZ hΘ κ (hκ.trans hInvTPowLeThird) A₀ hjNotMem3
        (fun γ hγ o o' h => congrArg (lift2 (w.galoisConjugateBasis 1)) (hA γ hγ o o' h))
      have hG : transfer16.truncatedProfileSum t A₀ = transferCost2 sc.n transfer16.b transfer16.j transfer16.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show betaScaleIndex sc g = shearGridSize (g.β * sc.T ^ 2) sc.T from rfl]; linarith [hSumLe]⟩
    projection_of_avoidance := hfp
    hSwapInvariant := hfi
    mean := hAuxBound }⟩

end ZeroEstimates.Field.Quantitative2
