/- Reading edition
Proves upper bounds on the Gram pairing of a saturated lifted transfer certificate with a
partition element, first for a single-pair model and then for general marked models.
-/

module
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.P.PairDecompositionGramBound
public import P.Zeta.S.SinglePairPrimeConeBound
public import P.Zeta.B.BandUnionConeGramTransfer
public import P.Zeta.B.BalancedPairProjection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

theorem singlePair_saturated_gram_le (hS : BandApproximantExists) (c₁ : ℕ) :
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
      pairing2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
               (fun o => liftAdd (B' o) (Z o))) (partitionValue w.A.toEquivariantModel B') ≤ (sc.T ^ c₁)⁻¹ + 50 * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨thresholdW, hW⟩ := singlePair_prime_gram_le_cone_add_err hS (c₁ + 2)
  obtain ⟨thresholdC, hC⟩ := gram_partitionElement_le_of_cone hS (c₁ + 1)
  refine ⟨max thresholdW thresholdC, fun c hc w sc g hR hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi hLoLeHi4 J k ν hν hk hKBound15 hNuAbsLe2 σ' hσ hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs hSLe5 B' Z hNondegPair11 => ?_⟩
  have hP := hW c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi hLoLeHi4 J ν hν hk hKBound15 hNuAbsLe2 σ' hσ hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs hSLe5 B' Z hNondegPair11
  have hcard : (Fintype.card σ : ℝ) ≤ 2 := by
    have h2 : Fintype.card σ = 2 := by
      rw [← Fintype.card_congr e]
      simp
    rw [h2]
    norm_num
  have hTPowLower4 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.baseLeT
  have hTPos4 : 0 < sc.T := by linarith
  have hδ : 0 ≤ ((sc.T ^ (c₁ + 2))⁻¹ + 40 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) := by positivity
  have h1 := hC c (le_of_max_le_right hc) w sc g hR hG m l L q₀ N Q hCS.prime hCS.baseLeT hCS.parameter_bounds
    hCS.expLeScaledBase hCS.depth hCS.alphaSizeBound hCS.alphaProductBound hCS.hLogQLe6 hCS.alphaBound2 hcard B' Z hNondegPair11 _ _ hδ hP
  refine h1.trans ?_
  have hθ : √(∑ α, Real.log (Q α)) ≤ sc.T := by
    have hs1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.hLogQLe6 α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs1
    have hSumLogQLeTSq : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by nlinarith
    calc √(∑ α, Real.log (Q α)) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt hSumLogQLeTSq
      _ = sc.T := Real.sqrt_sq hTPos4.le
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e1, e2]
  have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ hTPos4]; linarith
  have hx : a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ := by
    calc a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ * sc.T⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have hSigmaNonneg12 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hy : 40 / (σ' : ℝ) * √(∑ α, Real.log (Q α)) ≤ 50 * √(∑ α, Real.log (Q α)) / σ' := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hSigmaNonneg12.le
    nlinarith [Real.sqrt_nonneg (∑ α, Real.log (Q α))]
  have hAMulTInvBound := mul_le_mul_of_nonneg_left hTi ha0.le
  nlinarith

end ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

theorem saturated_gram_partitionElement_le (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, TransferCertificate.admissiblePoint ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      pairing2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
               (fun o => liftAdd (B' o) (Z o))) (partitionValue w.A.toEquivariantModel B') ≤
        (sc.T ^ c₁)⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨cS, hSp⟩ := TransferPartitionGramBound.saturated_gram_le_sum_pairs hS (c₁ + 1)
  obtain ⟨thresholdPl, hPl⟩ := TransferPartitionGramBound.singlePair_saturated_gram_le hS (c₁ + 1)
  refine ⟨max cS thresholdPl, fun c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi hLoLeHi4 J k ν hν hk hKBound15 hNuAbsLe2 σ' hσ hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs hSLe5 B' Z hNondegPair11 => ?_⟩
  refine (hSp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi hLoLeHi4 J ν hν hk hKBound15 hNuAbsLe2 σ' hσ hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs hSLe5 B' Z hNondegPair11).trans ?_
  refine (add_le_add (add_le_add (Finset.sum_le_sum fun π _ =>
    hPl c (le_of_max_le_right hc) w sc g hR hG TransferPartitionGramBound.singlePairEquiv (fun i => st (TransferPartitionGramBound.pairCoord3 e π i)) m l
      L q₀ (fun i => N (TransferPartitionGramBound.pairCoord3 e π i)) (fun i => Q (TransferPartitionGramBound.pairCoord3 e π i)) H
      (TransferPartitionGramBound.modelParams_restrict_pair e hCS π) lo hi (fun _ j μ h => hst _ j μ h) hhi hLoLeHi4
      (fun i => J (TransferPartitionGramBound.pairCoord3 e π i)) ν hν hk hKBound15 hNuAbsLe2 σ' hσ hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs hSLe5 _ _
      (TransferPartitionGramBound.nondegenerate_basis_pair e hNondegPair11 π)) le_rfl) le_rfl).trans ?_
  have hTPowLower4 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.baseLeT
  have hTPos4 : 0 < sc.T := by linarith
  have hSigmaNonneg12 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hLogQNonneg : ∀ α, 0 ≤ Real.log (Q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  set θ := √(∑ α, Real.log (Q α)) with hThetaDef
  have hθπ : ∀ π, √(∑ i, Real.log (Q (TransferPartitionGramBound.pairCoord3 e π i))) ≤ θ := fun π => by
    apply Real.sqrt_le_sqrt
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun α => Real.log (Q α))
      (Finset.subset_univ (Finset.univ.map ⟨_, TransferPartitionGramBound.pairCoord_injective e π⟩)) fun α _ _ => hLogQNonneg α
    rw [Finset.sum_map] at h
    simpa using h
  have hsum : ∑ π, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * √(∑ i, Real.log (Q (TransferPartitionGramBound.pairCoord3 e π i))) / (σ' : ℝ)) ≤
      Fintype.card Pl * ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / σ') := by
    calc _ ≤ ∑ place7 : Pl, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / (σ' : ℝ)) := Finset.sum_le_sum fun π _ => by
            gcongr
            exact hθπ π
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_trans (add_le_add (add_le_add hsum le_rfl) le_rfl) ?_
  have hCardDecomp : (Fintype.card Pl : ℝ) * 2 + Fintype.card Rest = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have hCardSigmaLeT : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hCS.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardRestNonneg : (0 : ℝ) ≤ Fintype.card Rest := Nat.cast_nonneg _
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  rw [e1]
  have hCardPlSuccInvTLeOne : ((Fintype.card Pl : ℝ) + 1) * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hTPos4]
    linarith
  set u := θ / (σ' : ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  have d1 : 50 * θ / (σ' : ℝ) = 50 * u := by rw [hu, mul_div_assoc]
  have d2 : 60 * (Fintype.card σ : ℝ) * θ / σ' = 60 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  have d3 : 100 * (Fintype.card σ : ℝ) * θ / σ' = 100 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  rw [d1, d2, d3]
  have hAMulCardBound := mul_le_mul_of_nonneg_left hCardPlSuccInvTLeOne ha0.le
  have hTwiceCardPlULeCardSigmaU : (Fintype.card Pl : ℝ) * 2 * u ≤ Fintype.card σ * u :=
    mul_le_mul_of_nonneg_right (by linarith) hu0
  nlinarith

end ZetaTheory.IsAdmissibleZeta
