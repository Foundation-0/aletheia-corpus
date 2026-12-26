/- Reading edition
Compares a rectangle representation sum to its step mass and proves a log-weighted lower
bound across primes for frame pairing excess over rectangle sums.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.C.CombinedApproximantPathApproximation
public import P.Zeta.R.ResidueCoordinateMixing
public import P.Zeta.D.DegreeParameterInequalities
public import P.Zeta.I.IndicatorSumNormBounds
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.ZeroEstimates.C.CenteredFiltrationsAndAdjustedCostBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem RectangleRepresentation.one_sub_eta_mul_mass_le_sum {g : ExtendedGridPoint} (s : RectangleRepresentation g) (n : ℕ) :
    (1 - g.η) * totalProfileMass n s.toBoundedStep ≤ s.weightedRectangleSum := by
  classical
  have hβ := g.betaPos
  have hη := g.etaPos
  have hGProp := g.etaLe
  have hm : ∀ i : ℕ, MeasurableSet (g.schemeTensor i) := fun i => measurableSet_Ioc
  have hle : ∀ i : ℕ, g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := by
    intro i
    have : (i : ℝ) * g.η ≤ (i + 1) * g.η := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hβ.le
  have hsub : ∀ i : ℕ, g.schemeTensor i ⊆ Set.Ioi 0 := by
    intro i μ hμ
    exact lt_trans (by positivity) hμ.1
  have hI : ∀ i : ℕ, Integrable ((g.schemeTensor i).indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro i
    have h : IntegrableOn (fun _ => (1 : ℝ)) (g.schemeTensor i) volume := by
      unfold ExtendedGridPoint.schemeTensor
      exact (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (h.integrable_indicator (hm i)).integrableOn
  have hIntegralIndicator : ∀ i : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (g.schemeTensor i).indicator (fun _ => (1 : ℝ)) μ =
      g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η) := by
    intro i
    rw [integral_indicator (hm i), Measure.restrict_restrict (hm i), Set.inter_eq_left.mpr (hsub i),
      setIntegral_const]
    simp only [Measure.real, ExtendedGridPoint.schemeTensor, Real.volume_Ioc, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (hle i))]
  have hCastSum : ∀ (m : ℕ) (μ : ℝ), (s.toBoundedStep m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) * (g.schemeTensor i).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    simp only [RectangleRepresentation.toBoundedStep, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hμ : μ ∈ g.schemeTensor i <;> split_ifs <;> simp [hμ, Set.indicator_apply]
  have hm1 : ∀ m : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (s.toBoundedStep m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    intro m
    simp_rw [hCastSum m]
    rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hIntegralIndicator i]
  have hD : totalProfileMass n s.toBoundedStep = ∑ i ∈ Finset.range g.K,
      (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    unfold totalProfileMass
    simp_rw [hm1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hD, Finset.mul_sum]
  unfold RectangleRepresentation.weightedRectangleSum
  refine Finset.sum_le_sum fun i _ => ?_
  have hSumLe : (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) ≤ (s.f i : ℝ) * s.φ i := by
    have hc : ((Finset.range n).filter (fun m => m < s.f i)).card ≤ s.f i := by
      calc _ ≤ (Finset.range (s.f i)).card := Finset.card_le_card (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2)
        _ = s.f i := Finset.card_range _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (NNReal.coe_nonneg _)
  have he := Real.exp_pos ((i : ℝ) * g.η)
  have h1 : Real.exp ((i + 1) * g.η) = Real.exp (i * g.η) * Real.exp g.η := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (1 - g.η) * Real.exp g.η ≤ 1 := by
    have h3 := Real.add_one_le_exp (-g.η)
    have h4 : Real.exp (-g.η) * Real.exp g.η = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos g.η]
  have hLenLower : (1 - g.η) * (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) ≤
      g.η * (g.β * Real.exp (i * g.η)) := by
    rw [h1]
    have h5 := mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos hβ he))
    nlinarith [h5]
  have hOneSubEtaNonneg : 0 ≤ 1 - g.η := by linarith
  have hlen0 := sub_nonneg.2 (hle i)
  have hfφ : 0 ≤ (s.f i : ℝ) * s.φ i := by positivity
  calc (1 - g.η) * ((∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)))
      ≤ (1 - g.η) * (((s.f i : ℝ) * s.φ i) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by gcongr
    _ = ((s.f i : ℝ) * s.φ i) * ((1 - g.η) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by ring
    _ ≤ ((s.f i : ℝ) * s.φ i) * (g.η * (g.β * Real.exp (i * g.η))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem prime_sum_pairing_excess_lower_bound (hH : BandApproximantExists) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (TaggedSlotIndex : σ → RectangleRepresentation g) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N (fun α => (TaggedSlotIndex α).toBoundedStep) q Ω → (∀ α i, (TaggedSlotIndex α).φ i = 1) →
      (∀ α i, (TaggedSlotIndex α).f i ≤ sc.n) →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (TaggedSlotIndex α).toBoundedStep) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 4 ≤
        ∑ P ∈ Ps, Real.log P * (w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) -
          N * ∑ α ∈ A, (TaggedSlotIndex α).weightedRectangleSum) := by
  classical
  obtain ⟨c₂', hc2Spec, hC⟩ := combinedApproximant_pathApproximation hH 7
  obtain ⟨cS, hSSpec⟩ := MultiModulusAssembly.ResidueCoordinates.band_approximant_multi_modulus_bound hH
  refine ⟨2 * c₂' + 13, hc2Spec + cS + 30, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N TaggedSlotIndex q Ω _ hF hφ hf J A Ps hPs X hX
  have hHundredLeS : (100 : ℝ) ≤ S := le_trans hM.logBound2 hM.valLeOne
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaPos : 0 < g.β := g.betaPos
  have hST : S ^ 30 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.hSPowLeT3
  have hTPowLeBeta : sc.T ^ (hc2Spec + cS + 30) ≤ g.β := hM.width_params_exist.2.2.2.1
  have hTPowThirtyLeBeta : sc.T ^ 30 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hTPowLeBeta
  have hTLeBeta : sc.T ≤ g.β := le_trans (le_self_pow₀ hOneLeT (by norm_num)) hTPowThirtyLeBeta
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans hOneLeT hTLeBeta
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hSLeT : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by norm_num)) hST
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
  have hPowTwentyLe : S ^ 20 ≤ (N : ℝ) := hF.alphaSizeBound
  have hOneLeN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hPowTwentyLe
  have hN1 : 1 ≤ N := by exact_mod_cast hOneLeN
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have hCardZero : Fintype.card σ = 0 := Fintype.card_eq_zero
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    have hSumZero : w.stackedOutput N J X = 0 := by
      unfold Setup2.stackedOutput Setup2.combinedApproximant
      rw [Finset.univ_eq_empty, boxSum_empty]
    rw [hCardZero, hA, hSumZero]
    simp [Setup2.localPairing2, ZeroEstimates.busemann_zero_left]
  have hOneLeCardSigma : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  have hCardLeS : (Fintype.card σ : ℝ) ≤ S := hF.card_le
  have hZNonneg : (0 : ℝ) ≤ z := by linarith [hM.logBound2]
  have hzLeS : z ≤ S := hM.valLeOne
  have hzLeT : z ≤ sc.T := le_trans hzLeS hSLeT
  have hCardLeT : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hCardLeS hSLeT
  have hOneLeExpKEta : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
  have hExpLeTwo : Real.exp (g.K * g.η) ≤ 2 := hM.scaled_bound_le
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hnz : (sc.n : ℝ) ≤ z := hM.scaled_linear_term_le_fourth_pow
  have hWeightNonneg : 0 ≤ heightScale5 sc g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBetaPos.le) (Real.exp_pos _).le
  have hBetaLeWeight : g.β ≤ heightScale5 sc g := by
    unfold heightScale5
    have : 1 ≤ (sc.n : ℝ) * Real.exp (g.K * g.η) := one_le_mul_of_one_le_of_one_le hn1 hOneLeExpKEta
    nlinarith
  have hWeightLe : heightScale5 sc g ≤ 2 * z * g.β := by
    unfold heightScale5
    have h1 : (sc.n : ℝ) * Real.exp (g.K * g.η) ≤ z * 2 := mul_le_mul hnz hExpLeTwo (Real.exp_pos _).le hZNonneg
    nlinarith
  have hScaleLeBetaT : heightScale5 sc g ≤ g.β * sc.T := by
    have hTwoZLeT : 2 * z ≤ sc.T := by nlinarith
    nlinarith
  have hBetaDivLe : g.β / sc.T ≤ heightScale5 sc g := le_trans (div_le_self hBetaPos.le hOneLeT) hBetaLeWeight
  have hRS : ScaleConditions2 cS sc g := ScaleConditions2.mono (by omega) hM.width_params_exist
  have hTowerBase : TowerSandwichBounds hc2Spec sc g S z := ⟨ScaleConditions2.mono (by omega) hM.width_params_exist, hM.logBound2, hM.valLeOne,
      le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.hSPowLeT3, hM.scaled_linear_term_le_fourth_pow, hM.depthBound2, hM.hKLe12, hM.scaled_bound_le, hM.etaLe,
      le_trans (pow_le_pow_right₀ hOneLeBetaMulT (by omega)) hM.scaleCondition⟩
  obtain ⟨hU, -⟩ := (nondegenerate_family_iff (E := fun k ω => X k ω)).mp hX
  have hOneLeY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP0Mem, -⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω ((J α₀).names (X (α₀, ⟨0, hN1⟩)) (hU _)) sc.e_lt_one
    have h7 : (7 : ℝ) ≤ P₀ := by exact_mod_cast sc.ω.primeGe P₀ hP0Mem
    linarith [(sc.bounded2 P₀ hP0Mem).2]
  have hOneLeYPow : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hOneLeY
  have hqm : ∀ c₀ : ℕ, c₀ ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := fun c₀ hc α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulT hc) (by linarith)) (hF.hYPowLeQ2 α)
  have hOneLeOmega : ∀ α, 1 ≤ Ω α := fun α =>
    Nat.pos_of_dvd_of_pos (hF.omegaDvdQ α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  have hTPowLeOmega : ∀ α, sc.T ^ cS ≤ Ω α := by
    intro α
    have h1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ 2 * sc.T ^ c' * Ω α := le_trans (hF.hYPowLeQ2 α) (hF.hQBound32 α)
    have hTPowPos2 : 0 < sc.T ^ c' := pow_pos (by linarith) _
    have hProdNonneg : 0 ≤ g.β ^ c' * sc.T ^ c' := mul_nonneg (pow_nonneg hBetaPos.le _) hTPowPos2.le
    rw [mul_pow] at h1
    have h2 : g.β ^ c' * sc.T ^ c' ≤ (2 * Ω α) * sc.T ^ c' := by nlinarith
    have h3 : g.β ^ c' ≤ 2 * Ω α := le_of_mul_le_mul_right h2 hTPowPos2
    have h4 : g.β ≤ g.β ^ c' := le_self_pow₀ hOneLeBeta (by omega)
    have e1 : sc.T ^ (cS + 1) ≤ sc.T ^ (hc2Spec + cS + 30) := pow_le_pow_right₀ hOneLeT (by omega)
    have e2 : 2 * sc.T ^ cS ≤ sc.T ^ (cS + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < sc.T) cS]
    linarith
  have hOmegaMulLe : ∀ α, (Ω α : ℝ) * sc.T ^ cS ≤ q α := fun α => le_trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeT (by omega)) (Nat.cast_nonneg _)) (hF.qLower α)
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ (hc2Spec + cS + 30))⁻¹ := hM.width_params_exist.1.1
    have hTPowPos : 0 < sc.T ^ (hc2Spec + cS + 30) := pow_pos (by linarith) _
    have h2 : 100 * sc.T ≤ sc.T ^ (hc2Spec + cS + 30) := by
      have : sc.T ^ 2 ≤ sc.T ^ (hc2Spec + cS + 30) := pow_le_pow_right₀ hOneLeT (by omega)
      have hHundredTLe : 100 * sc.T ≤ sc.T ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hHundredLeT (by linarith)
      linarith
    have h3 : sc.e * sc.T ^ (hc2Spec + cS + 30) ≤ 1 := by
      calc _ ≤ (sc.T ^ (hc2Spec + cS + 30))⁻¹ * sc.T ^ (hc2Spec + cS + 30) := mul_le_mul_of_nonneg_right h1 hTPowPos.le
        _ = 1 := inv_mul_cancel₀ hTPowPos.ne'
    calc 100 * sc.e * sc.T = sc.e * (100 * sc.T) := by ring
      _ ≤ sc.e * sc.T ^ (hc2Spec + cS + 30) := mul_le_mul_of_nonneg_left h2 sc.tPowInvPos.le
      _ ≤ 1 := h3
  have hKEtaLeOne : (g.K : ℝ) * g.η ≤ 1 := by linarith [Real.add_one_le_exp ((g.K : ℝ) * g.η)]
  have hKEtaNonneg : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.etaPos.le
  have hNKEtaLeZ : (sc.n : ℝ) * (g.K * g.η) ≤ z := by nlinarith
  have hNPowLeT : (N : ℝ) ^ 10 ≤ sc.T := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hF.hNLeTwoTheta 10
    rwa [← Real.rpow_natCast (sc.T ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul (by linarith),
      show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hs : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then heightScale5 sc g else 0) = 0 ∨
      (g.β / sc.T ≤ (if α ∈ A then heightScale5 sc g else 0) ∧
        (if α ∈ A then heightScale5 sc g else 0) ≤ g.β * sc.T) := by
    intro α _
    by_cases h : α ∈ A
    · right; rw [if_pos h]; exact ⟨hBetaDivLe, hScaleLeBetaT⟩
    · left; rw [if_neg h]
  have hIteLe : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then heightScale5 sc g else 0) ≤ heightScale5 sc g := by
    intro α _; split_ifs <;> linarith
  have hInvPos : 0 < ((N : ℝ) ^ 2 * S ^ 10)⁻¹ := inv_pos.2 (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 10))
  have hδ1 : ((N : ℝ) ^ 2 * S ^ 10)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeN) (one_le_pow₀ hS1))
  let ν : ArithmeticModel.LocalPointData w.A :=
    { supp := Ps
      n := fun ℓ => (w.A.pl ℓ).nu2 (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω ℓ A X)
      volume3 := fun ℓ => ((w.A.pl ℓ).center_properties (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω ℓ A X) 0).2.1 }
  have hnEq : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu2 (coneSum Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then heightScale5 sc g else 0).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := fun P _ => by
    show (w.A.pl P).nu2 (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) = _
    rw [MultiModulusAssembly.IndicatorSumBounds.indicatorSum_eq_boxSum w N (heightScale5 sc g) Ω P A X hX]
  obtain ⟨y, hyR, hyDist, hDivisor⟩ := hSSpec w hI sc g hRS σ hCardLeT TaggedSlotIndex hf (fun _ => g.β * Real.exp (g.K * g.η))
    (fun α => MultiModulusAssembly.IndicatorSumBounds.le_ack_five_factorial_add (TaggedSlotIndex α)) q z (hqm cS (by omega)) hF.qCondition hzLeT J (S ^ c₂')
    (g.β * S ^ c₂') (S ^ 7)⁻¹ √((Fintype.card σ : ℝ) * (z + 1)) (one_le_pow₀ hS1)
    (fun X' hX' => hC w sc g S z hTowerBase σ hCardLeS (fun α => (TaggedSlotIndex α).toBoundedStep) hF.tiles q (hqm hc2Spec (by omega)) hF.qCondition J X' hX')
    (fun X' hX' => MultiModulusAssembly.IndicatorSumBounds.combinedApproximant_norm_le w J hF.tiles hNKEtaLeZ he X' hX')
    Ω hOneLeOmega hTPowLeOmega hOmegaMulLe Ps (fun P hP => (hPs P hP).2) (fun α _ => if α ∈ A then heightScale5 sc g else 0)
    (fun _ => heightScale5 sc g) hs hIteLe (fun _ => hWeightNonneg) (fun _ => hScaleLeBetaT) N hN1 ((N : ℝ) ^ 2 * S ^ 10)⁻¹ hInvPos hδ1 X hX ν rfl hnEq
  have hMeanZero : (w.stackedOutput N J X).mean2 = 0 :=
    w.firstMoment_boxSum_eq_zero Finset.univ _ fun k _ => (J k.1).mean _ (hU k)
  have hPrimeMeanZero : ∀ P : Nat.Primes, (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X).mean2 = 0 := by
    intro P
    unfold Setup2.residueQuotientPartitionSum
    exact w.firstMoment_boxSum_eq_zero _ _ fun k _ =>
      (MultiModulusAssembly.IndicatorSumBounds.scaled_partition_element_props w Ω P X hX (fun _ => (heightScale5 sc g).toNNReal) k).1
  have hb : ∀ P ∈ Ps, (w.A.pl P).b y (ν.n P) - (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (heightScale5 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) ≤
      w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) := by
    intro P _
    have hl := abs_pairing_sub_le_dist_left (w.A.pl P) hyR.mean hMeanZero (ν.volume3 P)
    have hd : dist (ν.n P) ImportedChain.o = norm2 (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) := by
      show dist ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X)) ImportedChain.o = _
      rw [(w.A.pl P).dist_center_origin, centered_of_first_moment_zero (hPrimeMeanZero P)]
    have hn := MultiModulusAssembly.IndicatorSumBounds.indicatorSum_moment_and_norm_bound w N hWeightNonneg Ω P A X hX hZNonneg hF.qCondition
    have hDistMulLe : dist y (w.stackedOutput N J X) * dist (ν.n P) ImportedChain.o ≤ (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (heightScale5 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) := by
      rw [hd]; exact mul_le_mul hyDist hn (normOf_nonneg _) (le_trans dist_nonneg hyDist)
    have h2 := (abs_le.mp hl).2
    show _ ≤ (w.A.pl P).b (w.stackedOutput N J X) (ν.n P)
    linarith
  have hDNonneg : 0 ≤ w.d.D y := w.d.D_nonneg hyR.fin
  have hDefEq : w.d.adjustedD ν y = w.d.D y - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) := rfl
  have hγ : ∀ P ∈ Ps, ∑ α, ((TaggedSlotIndex α).cappedRectangleSumAboveCutoff (g.β * Real.exp (g.K * g.η)) (if α ∈ A then heightScale5 sc g else 0) P -
      g.β / (2 * sc.T)) = (∑ α ∈ A, (TaggedSlotIndex α).weightedRectangleSum) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T)) := by
    intro P hP
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have h1 : ∀ α, (TaggedSlotIndex α).cappedRectangleSumAboveCutoff (g.β * Real.exp (g.K * g.η)) (if α ∈ A then heightScale5 sc g else 0) P =
        if α ∈ A then (TaggedSlotIndex α).weightedRectangleSum else 0 := by
      intro α
      split_ifs
      · exact MultiModulusAssembly.IndicatorSumBounds.auxiliary_at_height_eq_rectangleSum sc (TaggedSlotIndex α) (hf α) (hPs P hP).1
      · exact MultiModulusAssembly.IndicatorSumBounds.rectangle_sum_zero (TaggedSlotIndex α) _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α, Finset.sum_ite_mem, Finset.univ_inter]
  have hSumBound : ∑ P ∈ Ps, Real.log P * ((N : ℝ) * (∑ α, ((TaggedSlotIndex α).cappedRectangleSumAboveCutoff (g.β * Real.exp (g.K * g.η))
        (if α ∈ A then heightScale5 sc g else 0) P - g.β / (2 * sc.T)) - (S ^ 7)⁻¹ * (10 * heightScale5 sc g * √((Fintype.card σ : ℝ) * z))) -
        (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * heightScale5 sc g * √((Fintype.card σ : ℝ) * z))) =
      (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (TaggedSlotIndex α).weightedRectangleSum) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * heightScale5 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * heightScale5 sc g * √((Fintype.card σ : ℝ) * z))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun P hP => by rw [hγ P hP]
  rw [hSumBound] at hDivisor
  obtain ⟨hE, hEBound2⟩ := MultiModulusAssembly.DegreeParameterBounds.scale_and_log_error_bounds c₂' hHundredLeS hZNonneg hzLeS hOneLeCardSigma hCardLeS hPowTwentyLe hNPowLeT hST hTPowThirtyLeBeta hWeightNonneg hWeightLe
  have hLogSumNonneg : 0 ≤ (∑ P ∈ Ps, Real.log P) :=
    Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hDiffLe : ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (heightScale5 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) ≤
      ∑ P ∈ Ps, Real.log P * w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hb P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hgoal : ∑ P ∈ Ps, Real.log P * (w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) -
      (N : ℝ) * (∑ α ∈ A, (TaggedSlotIndex α).weightedRectangleSum)) = ∑ P ∈ Ps, Real.log P * w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) -
        (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (TaggedSlotIndex α).weightedRectangleSum)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hcast : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * (N : ℝ) := by push_cast; ring
  rw [hgoal, hcast]
  have hMulLe := mul_le_mul_of_nonneg_left hE hLogSumNonneg
  have hProdLower : (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (TaggedSlotIndex α).weightedRectangleSum) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * heightScale5 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * heightScale5 sc g * √((Fintype.card σ : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (heightScale5 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (TaggedSlotIndex α).weightedRectangleSum)) = -((∑ P ∈ Ps, Real.log P) * ((N : ℝ) * ((Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) + (N : ℝ) * ((S ^ 7)⁻¹ * (10 * heightScale5 sc g * √((Fintype.card σ : ℝ) * z))) + (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * heightScale5 sc g * √((Fintype.card σ : ℝ) * z)) + (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (heightScale5 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) )) := by ring
  have hAssoc : (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ)) * g.β / S ^ 4 = (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ) * g.β / S ^ 4) := by ring
  linarith

end ZetaTheory
