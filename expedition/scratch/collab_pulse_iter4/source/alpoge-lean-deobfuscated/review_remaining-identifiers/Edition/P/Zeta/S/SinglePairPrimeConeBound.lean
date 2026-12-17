/- Reading edition
For a single-pair marked model under band approximant existence and harmonic balance,
bounds the prime-level Gram pairing against a partition element by a band-union cone
pairing plus an explicit error term.
-/

module
public import P.Zeta.P.PairRestrictionAndBandProfile
public import P.Zeta.S.ShiftedCompanionEstimate
public import P.Zeta.S.SchemeGeometricInputs
public import P.ZeroEstimates.G.GluedIndicatorWeights
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility
open ZetaTheory.SchemeGeometricInputs ZeroEstimates.Cone

private theorem is_decreasing_profile_mono {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : IsDecreasingProfile m a) (hmn : m ≤ n) : IsDecreasingProfile n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

theorem singlePair_prime_gram_le_cone_add_err (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, TransferCertificate.admissiblePoint ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      sc.ω.ForMostGoodPrimes (1 / 4) fun P =>
        ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω α => E α ω) →
          (∀ α, prob (fun ω => E α ω ≠ project2 _ (lift2 fun o => liftAdd (B' o) (Z o) α) ω) ≤ sc.τ) →
          pairing2 (w.A.restrictValue P ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
          (fun o => liftAdd (B' o) (Z o)))) (partitionValue (w.A.res P) B') ≤
            pairing2 (coneSum Finset.univ fun α => w.cone2 P sc.n (bandUnionProfile g m l L) (E α)) (partitionValue (w.A.res P) B') +
              ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
  obtain ⟨cS, hS0⟩ := ZetaTheory.IsAdmissibleZeta.exists_threshold_support_fiber_bound c₁
  refine ⟨max cS 1, fun c hc w sc g hSize hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi hLoLe J k ν hν hk hkLeT
    hNuAbsLe2 σ' hσ hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs hSLe5 B' Z hNondegPair11 => ?_⟩
  have hcSLeC : cS ≤ c := le_of_max_le_left hc
  have hc1 : 1 ≤ c := le_of_max_le_right hc
  have hB : Uniform2 (fun o => liftAdd (B' o) (Z o)) :=
    ZetaTheory.TransferCertificate.nondegenerate_comp_balanced ZetaTheory.IsAdmissibleZeta.shiftAdd_isBalanced _ hNondegPair11
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hβ : 1 ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hSize.2.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    linarith
  have hScaledQLoLeQUp : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h1 := hCS.piBound ()
    have hHNonneg : 0 ≤ H := by linarith [hCS.one_le_height_of_totalRadius_pos]
    have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (by nlinarith) c
    have h3 : H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hHNonneg) (Nat.cast_nonneg _)
    exact h3.trans h1
  have hSBound := hS0 c hcSLeC e J hν hk hkLeT hCS.one_le_height_of_totalRadius_pos hNuAbsLe2 hCS.hLogHLe2 hScaledQLoLeQUp σ' hσ hΛ R hR1 hSqrtLe12 s hs hSLe5 hSize.1.1 _ hB
  have hAuxBound := forMostGoodPrimes_inj_and_ne c hc1 sc g hSize ν hν hkLeT hCS.one_le_height_of_totalRadius_pos hCS.hLogHLe2 hNuAbsLe2 s hs hSLe5
  refine PrimeWeights2.ForMostGoodPrimes.mono _ (PrimeWeights2.ForMostGoodPrimes.conj2 _ hSBound hAuxBound) (by norm_num) fun P _ hP E hENondeg hEApprox => ?_
  obtain ⟨hP1, h7, hinj, hsne⟩ := hP
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hApproximationData : Bounds5 sc.τ E (fun α => lift2 fun o => liftAdd (B' o) (Z o) α) := ⟨hENondeg, hEApprox⟩
  have hNuCastInjective : Function.Injective fun v => ((ν v : ℤ) : algClosureZMod P) := by
    intro a b h
    apply hinj
    apply (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective
    simpa using h
  have hsK : ∀ v, (((s - ν v : ℤ)) : algClosureZMod P) ≠ 0 := by
    intro v h
    apply hsne v
    apply (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective
    rw [Int.cast_sub, sub_eq_zero] at h
    simpa using h
  have hStValid : ∀ α, IsDecreasingProfile sc.n (st α) := fun α => is_decreasing_profile_mono (hCS.toBoundedStep α) hCS.depth
  obtain ⟨auxFamily, hWitnessSpec2⟩ := evaluation_eq_projective_specialization w P h7 e hStValid hCS.interlacedProfile ν σ' s hENondeg
  have hd := hP1 E hApproximationData hNuCastInjective hsK _ auxFamily
  rw [hWitnessSpec2] at hd
  have hBPrimeLocal : Loc B' := (Uniform2.toPaired hNondegPair11).1
  set X := w.A.restrictValue P ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
    (fun o => liftAdd (B' o) (Z o))) with hX
  set y := hError w P h7 sc.n e st σ' E with hy
  set Y := (((k : ℝ≥0) * σ')⁻¹ • (w.core P).shiftIncrement (fibreInterp (P : ℕ) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices P ν) y
    (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace P s))) with hYDef
  have hGramXLeGramYAdd : pairing2 X (partitionValue (w.A.res P) B') ≤ pairing2 Y (partitionValue (w.A.res P) B') + dist X Y * norm2 (partitionValue (w.A.res P) B') := by
    have h4 := abs_inner_sub_le_norm_mul_dist (partitionValue (w.A.res P) B') X Y
    rw [inner_comm (partitionValue (w.A.res P) B') X, inner_comm (partitionValue (w.A.res P) B') Y] at h4
    have h5 := (abs_le.1 h4).2
    nlinarith [normOf_nonneg (partitionValue (w.A.res P) B'), dist_nonneg (x := X) (y := Y)]
  have hGramEq4 : pairing2 Y (partitionValue (w.A.res P) B') = pairing2 (((k : ℝ≥0) * σ')⁻¹ • fibreInterp (P : ℕ) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices P ν) y
      (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace P s)) (partitionValue (w.core P).W' B') := by
    rw [hYDef, ← (w.core P).pushforward_smul, ← (w.core P).pushforward_partitionElement hBPrimeLocal, ((w.core P).gram_norm_pushforward _ _).1]
  have hUnionMeasurable : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.schemeTensor i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  have hConfigValid : IsDecreasingProfile sc.n (bandUnionProfile g m l L) := glue_isBounded hCS.depth hUnionMeasurable
  have hle : ∀ α j μ, st α j μ ≤ bandUnionProfile g m l L j μ := by
    intro α j μ
    by_cases h0 : st α j μ = 0
    · rw [h0]; exact zero_le
    have hjm : j < m := by
      by_contra hj
      exact h0 (by rw [(hCS.toBoundedStep α).2.2.2 j (not_lt.1 hj)]; rfl)
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ h0
    have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.schemeTensor i := Set.mem_biUnion hi hμ
    have hind : (⋃ i ∈ Finset.Ico l (l + L), g.schemeTensor i).indicator (1 : ℝ → ℝ≥0) μ = 1 :=
      Set.indicator_of_mem hmem _
    simp only [bandUnionProfile, glue2, hjm, ↓reduceIte, hind]
    exact hCS.le_one α j μ
  have hfr := interp_branch_le_gram_bound (w.sys P h7) w.uniform_zilber_pink_of_reduction e hStValid hCS.interlacedProfile hConfigValid hle hsupp ν hk hinj σ' hσ hSigmaLeLo hHiLe4 s
    (E := fun ω α => E α ω) hENondeg hBPrimeLocal
  have hCoreEvalEq : (w.core P).shiftIncrement (coneSum2 (w.sys P h7) sc.n (fun _ => bandUnionProfile g m l L) fun ω α => E α ω) =
      coneSum Finset.univ fun α => w.cone2 P sc.n (bandUnionProfile g m l L) (E α) := by
    rw [coneSum2, ZeroEstimates.shift_finsetBoxSum]
    simp [Setup2.cone2, h7]
  have hGramYLe : pairing2 Y (partitionValue (w.A.res P) B') ≤ pairing2 (coneSum Finset.univ fun α => w.cone2 P sc.n (bandUnionProfile g m l L) (E α))
      (partitionValue (w.A.res P) B') := by
    rw [hGramEq4, ← hCoreEvalEq, ← (w.core P).pushforward_partitionElement hBPrimeLocal, ((w.core P).gram_norm_pushforward _ _).1]
    exact hfr
  have hPartitionNormLe : norm2 (partitionValue (w.A.res P) B') ≤ √(∑ α, Real.log (Q α)) := by
    have h2 : norm2 (partitionValue (w.A.res P) B') ^ 2 = ∑ α, Real.log (Q α) := by
      rw [normFromZero_partitionElement_sq hBPrimeLocal, (Uniform2.toPaired hNondegPair11).H, Fintype.card_pi, Nat.cast_prod,
        Real.log_prod (fun α _ => by rw [ZMod.card]; exact_mod_cast NeZero.ne (Q α))]
      simp [ZMod.card]
    rw [← h2, Real.sqrt_sq (normOf_nonneg _)]
  have hSigmaPrimePos : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hdn : dist X Y * norm2 (partitionValue (w.A.res P) B') ≤
      ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
    have hInvPowAddDivLe : (sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ) ≤ (sc.T ^ c₁)⁻¹ + 40 / σ' := by
      gcongr
      norm_num
    calc dist X Y * norm2 (partitionValue (w.A.res P) B') ≤ ((sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) :=
          mul_le_mul hd hPartitionNormLe (normOf_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hInvPowAddDivLe (Real.sqrt_nonneg _)
  linarith

end ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound
