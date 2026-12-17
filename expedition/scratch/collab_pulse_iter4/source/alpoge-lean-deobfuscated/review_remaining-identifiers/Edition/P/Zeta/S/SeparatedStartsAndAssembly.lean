/- Reading edition
Bounds the number of labels whose start windows are separated per site by |G|·(l/β+1),
then assembles field hypotheses, box conditions and error estimates into a bucket
correlation bound.
-/

module

public import P.Zeta.E.ErrorEstimateCombination
public import P.Zeta.D.DepthTruncatedMultiplicityBounds
public import P.Zeta.S.ScaleHypothesesConstruction

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open ZeroEstimates ZeroEstimates.Field.Quantitative2 ZetaTheory.DepthMultiplicity
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem card_le_of_separated_starts {G ι : Type} [Fintype G] [Fintype ι] (component2 : ι → G) (start : ι → ℕ)
    {η β l : ℝ} (hη : 0 < η) (hβ : 0 < β) (hl : 0 ≤ l) (hw : ∀ i, (start i : ℝ) * η + β ≤ l)
    (hd : ∀ i j, i ≠ j → component2 i = component2 j →
      (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) :
    (Fintype.card ι : ℝ) ≤ Fintype.card G * (l / β + 1) := by
  classical
  have key : ∀ a b : ι, (start a : ℝ) * η + β < start b * η →
      ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start b : ℝ) * η / β⌋₊ := by
    intro a b hab
    have h0 : 0 ≤ (start a : ℝ) * η / β := by positivity
    have h1 : (start a : ℝ) * η / β + 1 ≤ (start b : ℝ) * η / β := by
      rw [div_add_one hβ.ne', div_le_div_iff_of_pos_right hβ]
      linarith
    calc ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start a : ℝ) * η / β⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊(start a : ℝ) * η / β + 1⌋₊ := (Nat.floor_add_one h0).symm
      _ ≤ ⌊(start b : ℝ) * η / β⌋₊ := Nat.floor_le_floor h1
  have hShiftedStepFiberCardLe : ∀ g : G, (((Finset.univ.filter fun i => component2 i = g).card : ℕ) : ℝ) ≤ l / β + 1 := by
    intro g
    have hShiftedStepFiberSpec : ∀ i ∈ Finset.univ.filter (fun i => component2 i = g),
        ⌊(start i : ℝ) * η / β⌋₊ ∈ Finset.range (⌊l / β⌋₊ + 1) := by
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      rw [div_le_div_iff_of_pos_right hβ]
      linarith [hw i]
    have hinj : Set.InjOn (fun i => ⌊(start i : ℝ) * η / β⌋₊)
        (Finset.univ.filter (fun i => component2 i = g) : Set ι) := by
      intro i hi j hj hij
      by_contra hNonzero
      have hi' : component2 i = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hj' : component2 j = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      rcases hd i j hNonzero (hi'.trans hj'.symm) with h | h
      · exact (key i j h).ne hij
      · exact (key j i h).ne hij.symm
    have hc := Finset.card_le_card_of_injOn _ (fun i hi => hShiftedStepFiberSpec i hi) hinj
    rw [Finset.card_range] at hc
    have hfl := Nat.floor_le (div_nonneg hl hβ.le)
    calc (((Finset.univ.filter fun i => component2 i = g).card : ℕ) : ℝ) ≤ ((⌊l / β⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
      _ ≤ l / β + 1 := by push_cast; linarith
  have hcard : Fintype.card ι = ∑ g : G, (Finset.univ.filter fun i => component2 i = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_coe.2 (Finset.mem_univ (component2 i)))
  rw [hcard, Nat.cast_sum]
  calc ∑ g : G, (((Finset.univ.filter fun i => component2 i = g).card : ℕ) : ℝ) ≤ ∑ _g : G, (l / β + 1) :=
        Finset.sum_le_sum fun g _ => hShiftedStepFiberCardLe g
    _ = Fintype.card G * (l / β + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

open Classical in
theorem bucket_correlation_bound_assembly (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (q : ℕ) [NeZero q] (D : ProfileCodeData F)
    {depth2 K₀ c : ℕ} {B x h η β ε δ a' cardExponent A slack8 logCoeff3 M : ℝ} (hx : 1 < x) (hg : g.β = h) (hEtaEq8 : g.η = η)
    (hK : (g.K : ℝ) * η = Real.log x) (hDepthParams : AdmissibleProfileHyp D depth2 K₀ η β) (hh : 0 < h)
    (hε : 0 < ε) (hδ : 0 < δ) (hSlackNonneg2 : 0 ≤ slack8) (hLogCoeffNonneg : 0 ≤ logCoeff3)
    (hInduct3 : ∀ h' : ℝ, h ≤ h' → h' ≤ h * x → FieldScaleHypotheses w c B x sc h')
    (hWeightExists : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0, (∀ τ, IsDecreasingProfile sc.n (a τ)) → (∀ τ, g.IsBandConstant (a τ)) →
      (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.VanishingWeightsFamily sc q a))
    (hEstimateForN : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ, FieldScaleHypotheses w c B x sc h' →
      ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.rowCount n) ⊕ Fin (D.GaloisTransferData n), w.VanishingWeightsFamily sc ((fun _ => q) ν)
          fun τ' => WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (combineProfiles L (D.g n) (D.g' n) τ ν τ')) h' η,
        conjugateBoxSumApprox w J (x ^ a')
          (h' * (∑ ν : Fin (D.rowCount n) ⊕ Fin (D.GaloisTransferData n), ∑ τ' : L ≃ₐ[ℚ] L,
              WeightSystem.wt (WeightSystem.indicatorBelow (combineProfiles L (D.g n) (D.g' n) τ ν τ')) η n 0 depth2) * Real.log q +
            D.rowCount n * h' * n ^ 2 * (slack8 * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))))
    (hUniformEstimate : ∀ (ν β' : Type) [Fintype ν] [DecidableEq ν] [Fintype β'] [DecidableEq β'] (matrixBlock : ν → β'),
      (Fintype.card ν : ℝ) ≤ x ^ cardExponent → (Fintype.card β' : ℝ) ≤ x ^ cardExponent →
      (∀ b, ((Finset.univ.filter fun n => matrixBlock n = b).card : ℝ) ≤ x) →
      ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β ≤ Real.log x) →
      (∀ n n', n ≠ n' → matrixBlock n = matrixBlock n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β < start n' * η ∨ (start n' : ℝ) * η + β < start n * η) →
      ∀ D' : ℝ, ∀ J : ∀ n : ν, w.VanishingWeightsFamily sc ((fun _ => q) n) fun τ' =>
          WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile g.K (start n) (ψ n τ'))) h η,
        conjugateBoxSumApprox w J (x ^ cardExponent) D' (x ^ (-A)) →
        ∑ b, primeShiftCorrelation (frobeniusShare L) K₀ (Real.log x) (bucketProfileSum L η matrixBlock start ψ b) ≤
          D' / (h * x) - Real.log q * ∑ b, dampedMass (Real.log x) (bucketProfileSum L η matrixBlock start ψ b) +
            ∑ b, (dampedMass (Real.log x) (bucketProfileSum L η matrixBlock start ψ b) *
                mass2 (Real.log x) (bucketProfileSum L η matrixBlock start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
              Real.log x ^ 2 * dampedMass (Real.log x) (bucketProfileSum L η matrixBlock start ψ b)) +
            logCoeff3 * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
            Fintype.card β' / Real.sqrt x)
    (hKc : ∀ n : ℕ, 1 ≤ D.rowCount n ∧ 2 * D.rowCount n ≤ Fintype.card F)
    (hQ : ∀ n : ℕ, D.Q n = Fintype.card F / D.rowCount n)
    (hBc : ∀ n : ℕ, (D.GaloisTransferData n : ℝ) ≤ slack8 * D.rowCount n)
    (hgx : ∀ n t k, D.g n t k ≤ n) (hDepthEtaLe : (depth2 : ℝ) * η + η ≤ β)
    (hβ : 0 < β) (hM : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Real.log x / β + 1) ≤ M) (hMLeX : M ≤ x)
    (hMLeCard : M ≤ Fintype.card F)
    (hCardPowLe2 : M * (Fintype.card F : ℝ) ^ 2 * (1 + slack8) * (2 * Real.log x * x ^ a' + 1) ≤ x ^ cardExponent)
    (hT : M * (Fintype.card F : ℝ) ^ 2 * (1 + slack8) * x ^ a' ≤ sc.T)
    (hxa : 1 ≤ x ^ a')
    (hExpNonneg3 : w.supportedSet ^ 10 ≤ sc.T) (hScaleLeLog : w.supportedSet ≤ Real.log x) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (hLogDecay : 4 * Real.log x * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A))
    (hValBound7 : ∀ n : ℕ, x ^ ε ≤ n → (1 + slack8) * (logCoeff3 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2) ≤ Real.log n)
    (hNumBound : ∀ n : ℕ, x ^ ε ≤ n →
      Fintype.card (L ≃ₐ[ℚ] L) * slack8 * Real.log x ^ 2 ≤ δ / 2 * Real.log x * n)
    (hFactorLe3 : Real.log x ^ 2 ≤ x ^ ε)
    (hErrorLeXPow : Real.log x * sc.T ^ 3 / (h * x) + (1 + M * slack8) / Real.sqrt x ≤ x ^ ε) :
    ∀ (ι : Type) [Fintype ι] (component2 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ),
      (∀ i, x ^ ε ≤ num i ∧ (num i : ℝ) ≤ x ^ (0.9 : ℝ)) →
      (∀ i, (start i : ℝ) * η + β ≤ Real.log x) →
      (∀ i j, i ≠ j → component2 i = component2 j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      primeShiftCorrelation (frobeniusShare L) K₀ (Real.log x)
          (stepSum η (averagedProfile (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ) component2 num start) ≤
        dampedMass (Real.log x)
            (stepSum η (averagedProfile (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ) component2 num start) *
          mass2 (Real.log x)
            (stepSum η (averagedProfile (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ) component2 num start) /
            Fintype.card (L ≃ₐ[ℚ] L) +
        ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) *
          ((slack8 + 1) * Real.log (num i) + δ * Real.log x) +
        Real.exp (ε * Real.log x) * (1 + dampedMass (Real.log x)
          (stepSum η (averagedProfile (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ) component2 num start)) := by
  intro ι _ component2 num start hnum hstart hdisj
  classical
  have hx0 : 0 < x := by linarith
  have hLogXPos : 0 < Real.log x := Real.log_pos hx
  have hη : 0 < η := hDepthParams.etaPos
  have hOneLeAutCard : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hM1 : 1 ≤ M :=
    le_trans (one_le_mul_of_one_le_of_one_le hOneLeAutCard (by linarith [div_pos hLogXPos hβ])) hM
  have hMNonneg : 0 ≤ M := by linarith
  have hOneLeCardF : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) ≤ Fintype.card F := by linarith
  have hOneLeCardSq : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ hOneLeCardF
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
  have hXPowNonneg : 0 ≤ x ^ a' := by linarith
  have hScaleTNonneg : 0 ≤ sc.T := le_trans (by positivity) hExpNonneg3
  have hCardIotaLeM : (Fintype.card ι : ℝ) ≤ M :=
    (card_le_of_separated_starts component2 start hη hβ hLogXPos.le hstart hdisj).trans hM
  have hCardIotaLeCardF : Fintype.card ι ≤ Fintype.card F := by exact_mod_cast hCardIotaLeM.trans hMLeCard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hCardIotaLeCardF
  have hNumGeOne : ∀ k, 1 ≤ num k := fun k => by
    have : (1 : ℝ) ≤ num k := hxe.trans (hnum k).1
    exact_mod_cast this
  have hNineTenthsPowLeX : x ^ (0.9 : ℝ) ≤ x := by
    calc x ^ (0.9 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ = x := Real.rpow_one x
  have hNumLeX : ∀ k, (num k : ℝ) ≤ x := fun k => (hnum k).2.trans hNineTenthsPowLeX
  have hs : ∀ k, start k + depth2 ≤ g.K := by
    intro k
    have h1 : ((start k : ℝ) + depth2 + 1) * η ≤ (g.K : ℝ) * η := by
      calc ((start k : ℝ) + depth2 + 1) * η = (start k : ℝ) * η + ((depth2 : ℝ) * η + η) := by ring
        _ ≤ Real.log x := by linarith [hstart k, hDepthEtaLe]
        _ = (g.K : ℝ) * η := hK.symm
    have h2 : (start k : ℝ) + depth2 + 1 ≤ g.K := le_of_mul_le_mul_right h1 hη
    have : start k + depth2 + 1 ≤ g.K := by exact_mod_cast h2
    omega
  have hQMulAuxLeCardF : ∀ k, D.Q (num k) * D.rowCount (num k) ≤ Fintype.card F := fun k => by
    rw [hQ]; exact Nat.div_mul_le_self _ _
  have hSumLeMul : ∀ (f : ι → ℝ) (c : ℝ), 0 ≤ c → (∀ k, f k ≤ c) → ∑ k, f k ≤ M * c := by
    intro f c hc hf
    calc ∑ k, f k ≤ ∑ _k : ι, c := Finset.sum_le_sum fun k _ => hf k
      _ = Fintype.card ι * c := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ M * c := mul_le_mul_of_nonneg_right hCardIotaLeM hc
  have hper : ∀ k, (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * ((D.rowCount (num k) : ℝ) +
        (D.GaloisTransferData (num k) : ℝ))) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + slack8) ∧
      (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * (D.GaloisTransferData (num k) : ℝ)) ≤
        (Fintype.card F : ℝ) ^ 2 * slack8 ∧
      (Fintype.card F : ℝ) * (D.Q (num k) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by
    intro k
    have hB := hBc (num k)
    have hq : (D.Q (num k) : ℝ) * D.rowCount (num k) ≤ Fintype.card F := by exact_mod_cast hQMulAuxLeCardF k
    have hK1 : (1 : ℝ) ≤ D.rowCount (num k) := by exact_mod_cast (hKc (num k)).1
    have hQNonneg : (0 : ℝ) ≤ D.Q (num k) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hF0 hQNonneg)
    have e2 := mul_le_mul_of_nonneg_left hq hF0
    have hExpEqPow2 := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 hSlackNonneg2)
    have hMulLe45 := mul_le_mul_of_nonneg_left hK1 (mul_nonneg hF0 hQNonneg)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hInputCardBound : (Fintype.card (LabelIndex D num) : ℝ) ≤ M * ((Fintype.card F : ℝ) ^ 2 * (1 + slack8)) := by
    rw [card_labelIndex]; push_cast
    exact hSumLeMul _ _ (mul_nonneg (sq_nonneg _) (by linarith)) fun k => (hper k).1
  have hOutputCardBound : (Fintype.card (BucketIndex D num) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + M * slack8) := by
    rw [card_bucketIndex]; push_cast
    have := hSumLeMul _ _ (mul_nonneg (sq_nonneg _) hSlackNonneg2) fun k => (hper k).2.1
    linarith
  have hSigmaCardBound : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) ≤
      M * (Fintype.card F : ℝ) ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]; push_cast
    exact hSumLeMul _ _ (sq_nonneg _) fun k => (hper k).2.2
  have hP0 : 0 ≤ M * (Fintype.card F : ℝ) ^ 2 * (1 + slack8) :=
    mul_nonneg (mul_nonneg hMNonneg (sq_nonneg _)) (by linarith)
  have hScaledCardSqBound : M * (Fintype.card F : ℝ) ^ 2 * (1 + slack8) ≤
      M * (Fintype.card F : ℝ) ^ 2 * (1 + slack8) * (2 * Real.log x * x ^ a' + 1) :=
    le_mul_of_one_le_right hP0 (by linarith [mul_nonneg hLogXPos.le hXPowNonneg])
  have hInputCardLeXPow : (Fintype.card (LabelIndex D num) : ℝ) ≤ x ^ cardExponent := by linarith
  have hOutputCardLeXPow : (Fintype.card (BucketIndex D num) : ℝ) ≤ x ^ cardExponent := by
    have hCardSqLeScaled := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have hScaledCardSqNonneg := mul_nonneg (mul_nonneg hMNonneg (sq_nonneg (Fintype.card F : ℝ))) hSlackNonneg2
    linarith
  have hN : (Fintype.card (LabelIndex D num) : ℝ) ≤ sc.T := by
    have := le_mul_of_one_le_right hP0 hxa
    linarith
  have hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' ≤ sc.T := by
    have hProdNonneg18 := mul_le_mul_of_nonneg_right hSigmaCardBound hXPowNonneg
    have hScaledProductNonneg := mul_nonneg (mul_nonneg (mul_nonneg hMNonneg (sq_nonneg (Fintype.card F : ℝ))) hXPowNonneg) hSlackNonneg2
    linarith
  have hStartBounds : ∀ k, h ≤ shiftedHeight3 h η g.K (start k) depth2 ∧
      shiftedHeight3 h η g.K (start k) depth2 ≤ h * x := by
    intro k
    have hz : (0 : ℤ) ≤ (g.K : ℤ) - start k - depth2 := by have := hs k; omega
    have hz' : (((g.K : ℤ) - start k - depth2 : ℤ) : ℝ) * η ≤ Real.log x := by
      rw [← hK]
      apply mul_le_mul_of_nonneg_right _ hη.le
      push_cast
      linarith [(Nat.cast_nonneg (start k) : (0 : ℝ) ≤ start k),
        (Nat.cast_nonneg depth2 : (0 : ℝ) ≤ depth2)]
    unfold shiftedHeight3
    constructor
    · have : 0 ≤ (((g.K : ℤ) - start k - depth2 : ℤ) : ℝ) * η :=
        mul_nonneg (by exact_mod_cast hz) hη.le
      exact le_mul_of_one_le_right hh.le (Real.one_le_exp this)
    · have := Real.exp_le_exp.2 hz'
      rw [Real.exp_log hx0] at this
      exact mul_le_mul_of_nonneg_left this hh.le
  have hsn : sc.n = ⌈x⌉₊ := (hInduct3 h le_rfl (le_mul_of_one_le_right hh.le hx.le)).n_eq
  have hInputAutSpec : ∀ (n : LabelIndex D num) (τ' : L ≃ₐ[ℚ] L),
      IsDecreasingProfile sc.n (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile g.K (start n.1) (profileAssignment L D num component2 depth2 n τ'))) h η) ∧
      g.IsBandConstant (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile g.K (start n.1) (profileAssignment L D num component2 depth2 n τ'))) h η) ∧
      ∀ j μ, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile g.K (start n.1) (profileAssignment L D num component2 depth2 n τ'))) h η j μ ≤ 1 := by
    intro n τ'
    have hbound : ∀ i, reversedProfile g.K (start n.1) (profileAssignment L D num component2 depth2 n τ') i ≤ num n.1 := by
      intro i
      unfold reversedProfile
      split_ifs
      · exact multiplicity_le_count L D hDepthParams num component2 n τ' _
      · exact Nat.zero_le _
    have hsupp : ∀ i, reversedProfile g.K (start n.1) (profileAssignment L D num component2 depth2 n τ') i ≠ 0 →
        0 ≤ i ∧ i < g.K := by
      intro i hi
      unfold reversedProfile at hi
      split_ifs at hi with hc
      · obtain ⟨hc1, hCUpper⟩ := hc
        constructor <;> omega
      · exact absurd rfl hi
    obtain ⟨h1, h2, h3⟩ := boundedStep_admissible g _ hbound hsupp
    rw [hg, hEtaEq8] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    obtain ⟨a1, a2, a3, hForallMem⟩ := h1
    refine ⟨a1, a2, a3, fun m hm => hForallMem m ?_⟩
    have : (num n.1 : ℝ) ≤ ⌈x⌉₊ := (hNumLeX n.1).trans (Nat.le_ceil x)
    have : num n.1 ≤ ⌈x⌉₊ := by exact_mod_cast this
    omega
  obtain ⟨J⟩ : Nonempty (∀ n : LabelIndex D num, w.VanishingWeightsFamily sc ((fun _ => q) n) fun τ' =>
      WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile g.K (start n.1) (profileAssignment L D num component2 depth2 n τ'))) h η) :=
    ⟨fun n => Classical.choice (hWeightExists
      (fun τ' => WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile g.K (start n.1) (profileAssignment L D num component2 depth2 n τ'))) h η)
      (fun τ' => (hInputAutSpec n τ').1) (fun τ' => (hInputAutSpec n τ').2.1) (fun τ' => (hInputAutSpec n τ').2.2))⟩
  have hShiftedStepEstimate := boxBound_labels_assemble L D (⇑e) num start component2 hh hη hDepthParams.g_supp hDepthParams.g_prime_supp hs w sc q
    (R := x ^ a') (ε := x ^ (-(A + 2)))
    (fun k => shiftedHeight3 h η g.K (start k) depth2 *
        (∑ ν : Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
          WeightSystem.wt (WeightSystem.indicatorBelow (combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ'))
            η (num k) 0 depth2) * Real.log q +
      D.rowCount (num k) * shiftedHeight3 h η g.K (start k) depth2 * (num k : ℝ) ^ 2 *
        (slack8 * Real.log (num k) + δ / 2 * Real.log x))
    (fun k J' => hEstimateForN (num k) (hnum k).1 (hnum k).2 _ (hInduct3 _ (hStartBounds k).1 (hStartBounds k).2) (component2 k) J')
    hxa (Real.rpow_nonneg hx0.le _) hRT hN hExpNonneg3 hΛ J
  have hSigmaCardTermBound : 2 * w.supportedSet * (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' + 1 ≤
      x ^ cardExponent := by
    have e1 : 2 * w.supportedSet * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') ≤
        2 * Real.log x * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg _) hXPowNonneg)
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSigmaCardBound hXPowNonneg)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLogXPos.le)
    have hExpEqPow2 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLogXPos.le hMNonneg)
      (sq_nonneg (Fintype.card F : ℝ))) hXPowNonneg) hSlackNonneg2
    have hMulLe45 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have hProdNonneg18 := mul_nonneg (mul_nonneg hMNonneg (sq_nonneg (Fintype.card F : ℝ))) hSlackNonneg2
    linarith
  have hErrorLeNegPow : 4 * w.supportedSet * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A) := by
    have hnn : 0 ≤ x ^ (-(A + 2)) + 1 / sc.T :=
      add_nonneg (Real.rpow_nonneg hx0.le _) (div_nonneg zero_le_one hScaleTNonneg)
    exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans hLogDecay
  have hEstimateBound := boxBound_mono L hShiftedStepEstimate hSigmaCardTermBound le_rfl hErrorLeNegPow
  have hBetaStepEstimate : ∀ (n : LabelIndex D num) (τ : L ≃ₐ[ℚ] L) (j : ℕ), β < ((j : ℝ) + 1) * η →
      profileAssignment L D num component2 depth2 n τ j = 0 := by
    intro n τ j hj
    apply multiplicity_eq_zero_of_depth_le L D hDepthParams num component2
    by_contra hlt
    push_neg at hlt
    have h1 : j + 1 ≤ depth2 := hlt
    have h2 : ((j : ℝ) + 1) ≤ depth2 := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right h2 hη.le
    linarith [hDepthParams.parameter_bounds]
  have hMapCardEstimate := hUniformEstimate (LabelIndex D num) (BucketIndex D num) (bucketMap D (⇑e) num) hInputCardLeXPow hOutputCardLeXPow
    (fun b => le_trans (Nat.cast_le.2 (card_bucketMap_fiber_le D (⇑e) num b)) (hCardIotaLeM.trans hMLeX))
    (fun n => start n.1) (fun n => num n.1) (profileAssignment L D num component2 depth2)
    (fun n τ j => multiplicity_le_count L D hDepthParams num component2 n τ j) (fun n => hNumLeX n.1) hBetaStepEstimate
    (fun n => hstart n.1)
    (fun n n' hNonzero hb τ h1 h2 => by
      obtain ⟨hk, hIndexSpec, hPairSpec⟩ := ne_and_same_site_of_bucket_collision L D (⇑e) num component2 depth2 n n' hNonzero hb τ h1 h2
      exact hdisj n.1 n'.1 hk (hIndexSpec.trans hPairSpec.symm))
    _ J hEstimateBound
  have hInjectiveStepEstimate := correlation_bound_of_profile_data L D (⇑e) e.injective component2 num start (K := g.K) (h := h) (lq := Real.log q)
    (logCoeff3 := slack8) (CC := logCoeff3) (growthCoeff := slack8) (δ := δ / 2) (supportedSet := w.supportedSet * sc.T ^ 3)
    hDepthParams hx hK hs hh hSlackNonneg2 hLogCoeffNonneg hSlackNonneg2 (by linarith) hNumGeOne hQMulAuxLeCardF (fun k => hBc (num k)) hMapCardEstimate
  have hE : 0 ≤ dampedMass (Real.log x) (averagedWeightedSum L D depth2 η component2 num start) := by
    unfold dampedMass
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hLogXPos.le fun u _ =>
      mul_nonneg (shifted_count_function_nonneg L D depth2 η component2 num start τ u) (Real.exp_pos _).le
  have hWeightedNumSqBound : ∀ k, (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        (slack8 * Real.log (num k) + δ / 2 * Real.log x +
          (1 + slack8) * (logCoeff3 + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
      Fintype.card (L ≃ₐ[ℚ] L) * slack8 * Real.log x ^ 2 * num k *
        Real.exp (-((start k : ℝ) * η)) ≤
      (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        ((slack8 + 1) * Real.log (num k) + δ * Real.log x) := by
    intro k
    have h1 := hValBound7 (num k) (hnum k).1
    have h2 := hNumBound (num k) (hnum k).1
    have hex := Real.exp_pos (-((start k : ℝ) * η))
    have hNumNonneg : (0 : ℝ) ≤ num k := Nat.cast_nonneg _
    have A1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (num k : ℝ)) hex.le)
    have A2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hNumNonneg hex.le)
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hWeightedNumSqBound k
  have hMulELe := mul_le_mul_of_nonneg_right hFactorLe3 hE
  have hlast : (w.supportedSet * sc.T ^ 3 / (h * x) + Fintype.card (BucketIndex D num) / Real.sqrt x) /
      (Fintype.card F : ℝ) ^ 2 ≤ x ^ ε := by
    have hOneLeCardSq : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ hOneLeCardF
    have hhx : 0 < h * x := mul_pos hh hx0
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have hTCubeNonneg : 0 ≤ sc.T ^ 3 := pow_nonneg hScaleTNonneg 3
    have a1 : w.supportedSet * sc.T ^ 3 / (h * x) ≤ Real.log x * sc.T ^ 3 / (h * x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hScaleLeLog hTCubeNonneg) hhx.le
    have a3 : 0 ≤ Real.log x * sc.T ^ 3 / (h * x) := div_nonneg (mul_nonneg hLogXPos.le hTCubeNonneg) hhx.le
    have hNormalizedTCubeBound : w.supportedSet * sc.T ^ 3 / (h * x) / (Fintype.card F : ℝ) ^ 2 ≤
        Real.log x * sc.T ^ 3 / (h * x) :=
      (div_le_div_of_nonneg_right a1 (by positivity)).trans (div_le_self a3 hOneLeCardSq)
    have hNormalizedOutputCardBound : (Fintype.card (BucketIndex D num) : ℝ) / Real.sqrt x / (Fintype.card F : ℝ) ^ 2 ≤
        (1 + M * slack8) / Real.sqrt x := by
      rw [div_div, div_le_div_iff₀ (by positivity) hsx]
      linarith [mul_le_mul_of_nonneg_right hOutputCardBound hsx.le]
    rw [add_div]
    linarith
  have hExpLogEqRpow : Real.exp (ε * Real.log x) = x ^ ε := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have hShiftedStepEq : stepSum η (averagedProfile (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ) component2 num start =
      averagedWeightedSum L D depth2 η component2 num start := rfl
  rw [hExpLogEqRpow, hShiftedStepEq]
  linarith

end ZetaTheory.ParameterEstimates
