/- Reading edition
Shows a parameter power inequality and states an eventual estimate comparing shifted
approximants with companion support fibre limits, with error controlled by T^{−c1} and
20/σ′.
-/

module
public import P.Zeta.S.ShearedBoxFamilies
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.Zeta.S.SinglePairShearReduction
public import P.Zeta.F.FiberLimitDistanceAverage

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.TransferCertificate

theorem scale_power_le_lambda {s G T R₁ D₁ L : ℝ} {c₁ c : ℕ} (hs1 : 1 ≤ s) (hG : 100 ≤ G) (hOneLeT5 : 1 ≤ T)
    (hROneUpper : R₁ ≤ G ^ 7) (hDOneNonneg2 : D₁ = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 2) (hROneNonneg : 0 ≤ R₁)
    (hc : 100 * (c₁ + 15) ≤ c) (hΛ : (s * G * T) ^ c ≤ L) : (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ L := by
  have hOneLeG13 : (1 : ℝ) ≤ G := by linarith
  obtain ⟨Y, hYDef⟩ : ∃ Y : ℝ, Y = s * G * T := ⟨_, rfl⟩
  rw [← hYDef] at hΛ
  have hsG : G ≤ s * G := le_mul_of_one_le_left (by positivity) hs1
  have hSGLeSGT : s * G ≤ s * G * T := le_mul_of_one_le_right (by positivity) hOneLeT5
  have hHundredLeY : (100 : ℝ) ≤ Y := by rw [hYDef]; linarith
  have hOneLeY : (1 : ℝ) ≤ Y := by linarith
  obtain ⟨M, hMDef⟩ : ∃ M : ℝ, M = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) + 2 := ⟨_, rfl⟩
  have hGSqLeGSeventh : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ hOneLeG13 (by norm_num)
  have hOneLeGPow : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ hOneLeG13
  have hc0 : (0 : ℝ) ≤ ((c₁ + 2 : ℕ) : ℝ) + 3 := by positivity
  have hMNonneg : 0 ≤ M := by rw [hMDef]; positivity
  have h1 : R₁ + D₁ + 1 ≤ M * G ^ 7 := by
    have hD : D₁ ≤ 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 := by
      rw [hDOneNonneg2]; gcongr
    have e1 : M * G ^ 7 = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 + 2 * G ^ 7 := by rw [hMDef]; ring
    rw [e1]; linarith
  have hSLeSPow : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
  have hTLeTPow : T ≤ T ^ 7 := le_self_pow₀ hOneLeT5 (by norm_num)
  have h2 : s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := by
    have e1 : Y ^ 7 = s ^ 7 * G ^ 7 * T ^ 7 := by rw [hYDef]; ring
    rw [e1]
    have hs0 : 0 ≤ s := by linarith
    have hTPos4 : 0 ≤ T := by linarith
    calc s * (R₁ + D₁ + 1) * T ≤ s * (M * G ^ 7) * T := by gcongr
      _ = M * (s * G ^ 7 * T) := by ring
      _ ≤ M * (s ^ 7 * G ^ 7 * T ^ 7) := by gcongr
  have h3 : M ≤ Y ^ (c₁ + 8) := by
    have hb := one_add_mul_le_pow (a := (99 : ℝ)) (by norm_num) (c₁ + 5)
    have e2 : (1 + 99 : ℝ) = 100 := by norm_num
    rw [e2] at hb
    have hHundredPowSplit : (100 : ℝ) ^ (c₁ + 8) = 100 ^ 3 * 100 ^ (c₁ + 5) := by ring
    have hHundredPowLe : (100 : ℝ) ^ (c₁ + 8) ≤ Y ^ (c₁ + 8) := pow_le_pow_left₀ (by norm_num) hHundredLeY _
    have h4 : M ≤ (100 : ℝ) ^ (c₁ + 8) := by
      rw [hHundredPowSplit, hMDef]; push_cast at hb ⊢; linarith
    linarith
  have hProdNonneg : 0 ≤ s * (R₁ + D₁ + 1) * T := by
    have : 0 ≤ D₁ := by rw [hDOneNonneg2]; positivity
    have hs0 : 0 ≤ s := by linarith
    have hTPos4 : 0 ≤ T := by linarith
    positivity
  have h4 : s * (R₁ + D₁ + 1) * T ≤ Y ^ (c₁ + 15) := by
    have hYPowNonneg : (0 : ℝ) ≤ Y ^ 7 := by positivity
    calc s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := h2
      _ ≤ Y ^ (c₁ + 8) * Y ^ 7 := by gcongr
      _ = Y ^ (c₁ + 15) := by rw [← pow_add]
  calc (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ (Y ^ (c₁ + 15)) ^ 100 := by gcongr
    _ = Y ^ (100 * (c₁ + 15)) := by rw [← pow_mul, mul_comm]
    _ ≤ Y ^ c := pow_le_pow_right₀ hOneLeY hc
    _ ≤ L := hΛ

open Classical in
theorem exists_threshold_support_fiber_bound (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (e : PairDecomposition Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (st α))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) →
    ∀ {H : ℝ}, 1 ≤ H → (∀ v, (|ν v| : ℝ) ≤ H) → Real.log H ≤ sc.T ^ (1 / 100 : ℝ) →
    H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) →
    ∀ σ' : ℝ≥0, 1 ≤ σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, admissiblePoint ν (s, 1) → (|s| : ℝ) ≤ H → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : SampleDomain → Box Q, Uniform2 B →
      sc.ω.ForMostGoodPrimes (1 / 8) (fun P =>
        ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 sc.τ E (fun α => lift2 fun o => B o α) →
          (Function.Injective fun v => ((ν v : ℤ) : algClosureZMod P)) → (∀ v, (((s - ν v : ℤ)) : algClosureZMod P) ≠ 0) →
          ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F,
            (∀ v, z (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
              σ' • (w.cone2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω +
                  ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo ()) ω) ⊞₂
                w.cone2 P sc.n (st (e.lo ())) (E (e.lo ())))) →
            dist (w.A.restrictValue P ((averagedStructuralData hν (s, 1) σ' R fun v =>
                shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y B))
              (((k : ℝ≥0) * σ')⁻¹ • supportFiberLimit (P : ℕ)
                (Finset.univ.image fun v => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) z
                (((s : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) ≤
              (sc.T ^ c₁)⁻¹ + 20 / σ') := by
  classical
  obtain ⟨cA, hA⟩ := SinglePairShearReduction.exists_threshold_shear_first_moment_bound (c₁ + 2)
  refine ⟨max cA (100 * (c₁ + 30)), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J k ν hν hKCube hkLeT H hH hNuBounds hLogHLe hQ σ' hσ' hΛ R hR1 hSqBound s hs hSqrtLe he B hB
  have hCALe : cA ≤ c := le_trans (le_max_left _ _) hc
  have hHundredLeC : 100 * (c₁ + 30) ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeG13 : (1 : ℝ) ≤ sc.G := by linarith
  have hs1 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ'
  have hs0 : (0 : ℝ) < (σ' : ℝ) := by linarith
  have hTRootLe : sc.T ^ (1 / 100 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with hoDef
  have hTSqLarge : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hTSqLePow : sc.T ^ 2 ≤ sc.T ^ (c₁ + 2) := pow_le_pow_right₀ hOneLeT5 (by omega)
  have hOneLeTPow2 : (1 : ℝ) ≤ sc.T ^ c₁ := one_le_pow₀ hOneLeT5
  have hONonneg : 0 ≤ o := by positivity
  have hOLeInvTSq : o ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) hTSqLePow
  have hInvTSqLe : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) hTSqLarge
  have hOLeOne : o ≤ 1 := by linarith
  have hFourOLe : 4 * o ≤ (sc.T ^ c₁)⁻¹ := by
    have h1 : o = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [hoDef, pow_add, mul_inv]
    have h2 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    rw [h1]; nlinarith
  have hA' := fun v => hA c hCALe e J (u := ν v) hH (hNuBounds v) hQ he B hB
  set R₁ : ℝ := ((R : ℝ) - 4) / σ' - o with hScaleEq6
  set D₁ : ℝ := 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * sc.G ^ 2 with hDOneEq
  have hSigmaMulEq : (σ' : ℝ) * (R₁ + o) = R - 4 := by
    rw [show R₁ + o = ((R : ℝ) - 4) / σ' by rw [hScaleEq6]; ring]; field_simp
  have hGLePowFour : sc.G ≤ sc.G ^ 4 := le_self_pow₀ hOneLeG13 (by norm_num)
  have hGFiveSplit : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
  have hGFiveLe : sc.G ^ 5 - 2 ≤ ((R : ℝ) - 4) / σ' := by
    rw [le_div_iff₀ hs0]; nlinarith
  have hROneLower : 2 * sc.G + 1 ≤ R₁ := by
    have : 100 * sc.G ≤ sc.G ^ 5 := by nlinarith
    rw [hScaleEq6]; nlinarith
  have hOneLeROne : 1 ≤ R₁ := by linarith
  have hDOneNonneg : 0 ≤ D₁ := by positivity
  have hRSubFour : (0 : ℝ) ≤ (R : ℝ) - 4 := by
    have hsG : sc.G ^ 5 ≤ (σ' : ℝ) * sc.G ^ 5 := le_mul_of_one_le_left (by positivity) hs1
    have h5 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ hOneLeG13 (by norm_num)
    linarith
  have hROneUpper : R₁ ≤ sc.G ^ 7 := by
    have : ((R : ℝ) - 4) / σ' ≤ (R : ℝ) - 4 := div_le_self hRSubFour hs1
    rw [hScaleEq6]; linarith
  have hKLeT : (k : ℝ) ≤ sc.T := hkLeT.trans hTRootLe
  have hLogHLeT : Real.log H ≤ sc.T := hLogHLe.trans hTRootLe
  have hScaledROneLeR : (σ' : ℝ) * (R₁ + o) + 4 ≤ R := by linarith
  have hRLeScaledROne : (R : ℝ) ≤ σ' * (R₁ + o) + 5 := by linarith
  have hROneNonneg : 0 ≤ R₁ := by linarith
  obtain ⟨r, -, hr1, hRBound⟩ := ZetaTheory.WeightedStepFiberCompatibility.Approximation15.fiber_limit_dist_le_average (w := w) (sc := sc) (Γ := Box Q)
    (by omega : 0 < k) hKLeT hν hH hNuBounds hLogHLeT hs ⟨by simpa using hSqrtLe, by simpa using hH⟩ hσ' hOneLeROne hDOneNonneg hONonneg hOLeOne
    hScaledROneLeR hRLeScaledROne (scale_power_le_lambda hs1 (hT.trans hTLeG) hOneLeT5 hROneUpper hDOneEq hROneNonneg (by omega) hΛ) (fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)) B hB
    (fun v => (hA' v).1 R₁ D₁ hROneLower (by rw [hDOneEq]))
  have hM := sc.ω.forMostGoodPrimes_finset_conj Finset.univ (fun _ => o) _ (fun v _ => (hA' v).2)
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hRBound hM) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hKOLe : (k : ℝ) * o ≤ 1 / 100 := by
      have h1 : (k : ℝ) * o ≤ sc.T * (sc.T ^ 2)⁻¹ := by
        have : (0 : ℝ) ≤ k := by positivity
        calc (k : ℝ) * o ≤ sc.T * o := by gcongr
          _ ≤ sc.T * (sc.T ^ 2)⁻¹ := by gcongr
      have h2 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by
        field_simp
      have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
      linarith
    have hInvTLe : 1 / sc.T ≤ 1 / 100 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  · intro P _ hP E hE hinj hsMem z hz
    obtain ⟨hP1, hP2⟩ := hP
    have hsn : ∀ v, ((s : ℤ) : algClosureZMod P) ≠ ((ν v : ℤ) : algClosureZMod P) := by
      intro v h
      apply hsMem v
      push_cast
      rw [h, sub_self]
    have hPoint := hP1 hinj ((s : ℤ) : algClosureZMod P) hsn (by simp) _ z hz
    have hDistEach : ∀ v, dist (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y B))
          (w.cone2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ()))) +
          |(w.cone2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ()))).mean2| ≤ 2 * o := by
      intro v
      obtain ⟨h1, h2⟩ := hP2 v (Finset.mem_univ _) E hE
      linarith
    have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hSumLe := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hDistEach v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSumLe
    have hDivLe3 := div_le_div_of_nonneg_right hSumLe hKPos.le
    rw [mul_div_cancel_left₀ _ hKPos.ne'] at hDivLe3
    have hlip : dist (w.A.restrictValue P ((averagedStructuralData hν (s, 1) σ' R fun v =>
        shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y B)) (w.A.restrictValue P r) ≤ o + 10 / σ' := by
      have := (ArithmeticModel.lipschitz_reduce P).dist_le_mul ((averagedStructuralData hν (s, 1) σ' R fun v =>
        shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y B) r
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm _ _).le.trans hr1)
    calc _ ≤ _ := dist_triangle _ (w.A.restrictValue P r) _
      _ ≤ (o + 10 / σ') + ((2 * o) + o + 10 / σ') := by gcongr; exact hPoint.trans (by gcongr)
      _ ≤ (sc.T ^ c₁)⁻¹ + 20 / σ' := by
        have : (20 : ℝ) / σ' = 10 / σ' + 10 / σ' := by ring
        linarith

end ZetaTheory.IsAdmissibleZeta
