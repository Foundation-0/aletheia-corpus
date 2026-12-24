/- Reading edition
Constructs data with two copies, constant prime factors, prescribed depth and top modulus,
and admissible extensions at each stage under suitable cover bounds.
-/

module
public import P.Zeta.G.GluedChainSetupStructure
public import P.Zeta.L.LocalCoverPrimePowerEstimates

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.LocalStageChainConstruction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_admissible_two_copy_data : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c' →
    ∀ (m r : ℕ) (component2 : ℕ → (L ≃ₐ[ℚ] L)), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      ∃ G : ChainGluingData (E.w.galoisConjugateBasis 1) E.w.supportedSet, (G.q₀ : ℕ) = E.P ∧ G.n = r ∧ G.N = 2 ∧
        (∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) ∧ G.M 0 = E.top ∧
        GluingChainConditions E.w G c (InfiniteDepthScaling.depth E.sc m) E.g E.p component2 ∧
        ∀ k < G.n, IsAdmissibleExtension E.w E.sc m (G.stepModulus k) ∧ IsAdmissibleExtension E.w E.sc m (G.M k) := by
  intro c
  refine ⟨c + 12, ?_⟩
  intro E hWithin m r component2 hm1 hMoment hmn hr1 hRankLe
  obtain ⟨hcR, hZT, -⟩ := hWithin
  have hOneLeParameter : 1 ≤ E.depth6 := by omega
  have hcc : c ≤ E.depth6 := by omega
  obtain ⟨generatedFamily, hGeneratedSpec, hPCast, hComparable, hDisjAux, hFourthBound⟩ := CoverPrimePowerBounds.exists_generated_comparable E
  obtain ⟨hOneLeUpsilon, hZLower, hLoLeP, hHundredLeLo⟩ := CoverPrimePowerBounds.exponent_and_lower_scale_bounds E hOneLeParameter
  obtain ⟨hYLower, hY⟩ := CoverPrimePowerBounds.scaleY_between_lo_and_prime_pow E hOneLeParameter
  obtain ⟨hN1, hN2⟩ := CoverPrimePowerBounds.cover_exponents_le_ceil_powers E hOneLeParameter hMoment hRankLe
  have hT : E.Z ^ 12 ≤ E.sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hZT
  obtain ⟨hULower, hUUpper, hu⟩ := CoverPrimePowerBounds.prime_power_scale_and_error_bounds E hOneLeParameter hcc hRankLe hT
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have hPNeZero : E.P ≠ 0 := (E.p.1.P).2.ne_zero
  have hFourUpsilonAssoc : 4 * E.υ * r = 4 * (E.υ * r) := by ring
  rw [hFourUpsilonAssoc] at hN1
  have hTwoUpsilonAssoc : 2 * E.υ * r = 2 * (E.υ * r) := by ring
  have hCeilZFifthLt : (⌈E.Z ^ 5⌉₊ : ℝ) < E.Z ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hZFifthAddOneLe : E.Z ^ 5 + 1 ≤ E.Z ^ 5 * 3 / 2 := by
    have : (100 : ℝ) ≤ E.Z ^ 5 := le_trans generatedFamily (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have hB0 : NeZero (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := ⟨pow_ne_zero _ hPNeZero⟩
  have hR' : NeZero (E.P ^ ⌈E.Z ^ 2⌉₊) := ⟨pow_ne_zero _ hPNeZero⟩
  have hHousePCast : ∀ k, NumberField.house ((((fun _ : ℕ => ((E.P : ℕ) : 𝓞 L)) k : 𝓞 L)) : L) ≤ (E.P : ℝ) := by
    intro k
    have : ((((E.P : ℕ) : 𝓞 L)) : L) = (((E.P : ℕ) : ℤ) : L) := by push_cast; rfl
    simp only [this, NumberField.house_intCast]
    simp
  have hScaledPLePrimePow : E.w.supportedSet ^ 4 * (E.P : ℝ) ≤ ((((E.p.1.P : ℕ)) ^ E.υ : ℕ) : ℝ) := by
    push_cast
    exact hu
  have hScaledPProductLe : E.w.supportedSet ^ 4 * (E.P : ℝ) * ((((E.p.1.P : ℕ)) ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊ : ℕ) : ℝ) ≤
      ((E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) : ℕ) : ℝ) := by
    push_cast
    calc E.w.supportedSet ^ 4 * (E.P : ℝ) * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊)
        ≤ (E.P : ℝ) ^ E.υ * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊) := by gcongr
      _ = (E.P : ℝ) ^ (E.υ + 2 * E.υ * r + ⌈E.Z ^ 2⌉₊) := by ring
      _ ≤ _ := pow_le_pow_right₀ hP1 (by rw [hTwoUpsilonAssoc]; omega)
  have hdvd : (E.p.1.P : ℕ) ^ E.υ ∣ E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
    pow_dvd_pow _ (by rw [hTwoUpsilonAssoc]; omega)
  obtain ⟨G, hq, he, hn, hN, hB, hR, hπ, -, -⟩ := ChainGluingData.exists_nondegenerate_indep (b := E.w.galoisConjugateBasis 1) (c := E.w.supportedSet)
    E.p.1.P E.υ r 2 (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (E.P ^ ⌈E.Z ^ 2⌉₊)
    (fun _ => ((E.P : ℕ) : 𝓞 L)) (E.P : ℝ) (E.w.growthBound4.conjugate_basis_bound 1) hOneLeUpsilon (by linarith) hHousePCast hScaledPLePrimePow hScaledPProductLe hdvd
    (fun _ : SampleDomain => ()) ⟨∅, fun _ _ _ => rfl⟩
  have hDepthEqM : (InfiniteDepthScaling.depth E.sc m).n = m := by
    simp [InfiniteDepthScaling.depth, min_eq_left hmn, max_eq_right hm1]
  have hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ ((G.topModulus : ℕ) : ℝ) := by
    simp only [ChainGluingData.topModulus, hq, he, hn, hR]
    push_cast
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
  have hadm : ∀ a ≤ 2 * (E.υ * r), IsAdmissibleExtension E.w E.sc m (E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := by
    intro a ha
    refine ⟨?_, ?_⟩
    · push_cast
      calc E.sc.Y ^ m * E.sc.lo ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
            have hYPowLePPow : E.sc.Y ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
              rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
            exact mul_le_mul hYPowLePPow hLoLeP (by linarith) (by positivity)
        _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
        _ ≤ (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) := pow_le_pow_right₀ hP1 (by rw [hTwoUpsilonAssoc]; omega)
        _ ≤ (E.P : ℝ) ^ a * (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
    · have h1 := CoverPrimePowerBounds.card_mul_log_bound E (a := 1) (by norm_num) (by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ E.Z) 3])
        (k := ⌈E.Z ^ 5⌉₊) (q := E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (by linarith)
        (Nat.pos_of_ne_zero (by simp [hPNeZero])) (by
          push_cast
          rw [← pow_add]
          exact pow_le_pow_right₀ hP1 (by rw [hTwoUpsilonAssoc] at *; omega))
      linarith
  refine ⟨G, by rw [hq], hn, hN, fun k => by rw [hπ, hq], ?_, ?_, ?_⟩
  · simp only [ChainGluingData.M, hq, he, hn, hB, Nat.sub_zero]
    show _ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add]
    congr 1
    rw [hTwoUpsilonAssoc]
    omega
  · refine
      { width_params_exist := ZeroEstimates.Field.Quantitative2.Setup2.HasBalancedWitness.congr_of_fields_eq E.w (ZeroEstimates.Field.Quantitative2.Setup2.HasBalancedWitness.mono E.w hcc E.width_params_exist)
          rfl rfl rfl rfl rfl rfl
        q_eq := hq.symm
        hBound28 := ?_
        hLogQBound5 := ?_
        card_le := ?_
        hPowerLower5 := ?_
        hShareLe := ?_
        exists_nondegenerate_residue_approx := ?_
        hScaleLeModulusPow := ?_
        size_le := ?_ }
    · intro k _
      rw [hπ]
      have hs : component2 (G.n - 1 - k) • ((E.P : ℕ) : 𝓞 L) = ((E.P : ℕ) : 𝓞 L) :=
        map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (component2 (G.n - 1 - k))) E.P
      rw [hs, map_natCast]
      exact CharP.cast_eq_zero _ _
    · rw [hq]
      show (E.P : ℝ) ≤ E.sc.T
      have : E.Z ≤ E.Z ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    · rw [hn]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T
      have hTwoLeZCube : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans generatedFamily (le_self_pow₀ (by linarith) (by norm_num)))
      have h1 : ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have hTwoLeZEighth : 2 ≤ E.Z ^ 8 := le_trans (by norm_num) (le_trans generatedFamily (le_self_pow₀ (by linarith) (by norm_num)))
        calc (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 8 * E.Z ^ 4 := by
              rw [show (2 * E.Z ^ 3) * E.Z = 2 * E.Z ^ 4 by ring]
              gcongr
          _ = E.Z ^ 12 := by ring
      linarith
    · simp only [ChainGluingData.u, hq, he]
      push_cast
      exact hULower
    · simp only [ChainGluingData.u, hq, he, hn]
      push_cast
      exact hUUpper
    · intro P' hP'
      rw [hDepthEqM, hn]
      exact CoverPrimePowerBounds.scaled_power_ratio_le_tau_div_eight E hOneLeParameter hMoment hRankLe hQ (by positivity) (E.sc.bounded2 P' hP').2
    · rw [hDepthEqM]
      exact CoverPrimePowerBounds.scale_power_mul_width_pow_le E hOneLeParameter hcc hMoment hRankLe hQ
    · simp only [ChainGluingData.S, ChainGluingData.u, ChainGluingData.topModulus, hq, he, hn, hB, hR]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) * Real.log
        (((E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ)) ≤ E.sc.T
      have hk : 2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) ≤
          2 * ⌈E.Z ^ 5⌉₊ := by rw [hTwoUpsilonAssoc]; omega
      have hCeilSumBound : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
          3 * E.Z ^ 5 := by
        have : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
            2 * (⌈E.Z ^ 5⌉₊ : ℝ) := by exact_mod_cast hk
        linarith
      have h1 := CoverPrimePowerBounds.card_mul_log_bound E (a := (r : ℝ) + 2) (by positivity) (by linarith) hCeilSumBound
        (q := E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊))
        (Nat.pos_of_ne_zero (by simp [hPNeZero])) (by push_cast; apply le_of_eq; ring)
      linarith
  · intro k hk
    rw [hn] at hk
    refine ⟨?_, ?_⟩
    · simp only [ChainGluingData.stepModulus, hq, he, hn, hB]
      apply hadm
      have : 1 + 2 * (r - k - 1) ≤ 2 * r := by omega
      calc E.υ + 2 * E.υ * (r - k - 1) = E.υ * (1 + 2 * (r - k - 1)) := by ring
        _ ≤ E.υ * (2 * r) := Nat.mul_le_mul_left _ this
        _ = 2 * (E.υ * r) := by ring
    · simp only [ChainGluingData.M, hq, he, hn, hB]
      apply hadm
      calc 2 * E.υ * (r - k) ≤ 2 * E.υ * r := Nat.mul_le_mul_left _ (Nat.sub_le r k)
        _ = 2 * (E.υ * r) := by ring

end ZetaTheory.LocalStageChainConstruction

end
