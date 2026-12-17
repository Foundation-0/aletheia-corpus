/- Reading edition
Decomposes product-indexed cone sums into nested box sums and establishes rational
approximation and residue comparison estimates for combined conjugate box sums.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.W.WeightedBoxSumsOfApproximants
public import P.ZeroEstimates.G.GramBoxIdentitiesForFixedPolar
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.Zeta.T.TwoStageApproximationBudgets

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.ConjugateBoxEstimates

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace ScaledLevelEstimates

theorem digit_combination_decomposition (v : ZeroEstimates.Setup2) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ τ : Type} [Fintype σ]
    [DecidableEq σ] [Fintype τ] [DecidableEq τ] (a : σ × τ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, IsDecreasingProfile n (a i))
    (E : σ × τ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o i => E i o) :
    v.coneSum2 P n a E =
      coneSum Finset.univ fun α => coneSum Finset.univ fun β => v.cone2 P n (a (α, β)) (E (α, β)) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  have hEAux := nondegenerate_coord12 hE
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (mutually_indep_of_nondegenerate5 hE) (x := fun i => layeredDigitSum (v.sys P h7) n (a i) (E i))
    fun i => ⟨(ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (v.sys P h7) (ha i)).outputNode _ (hEAux i),
      (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (v.sys P h7) (ha i)).eqv.perm_apply_eq_of_fixes_torsion (hEAux i)⟩
  have hc : ∀ (b : ℕ → ℝ → ℝ≥0) (F : SampleDomain → ZMod ((P : ℕ) ^ n)),
      v.cone2 P n b F = (v.core P).shiftIncrement (layeredDigitSum (v.sys P h7) n b F) := fun b F => by
    rw [ZeroEstimates.Setup2.cone2, dif_pos h7]
  have e1 := ZeroEstimates.Core.shift_finsetBoxSum (v.core P) Finset.univ (fun i => layeredDigitSum (v.sys P h7) n (a i) (E i))
  have hBoxSumAux := ZeroEstimates.Core.shift_finsetBoxSum (v.core P) Finset.univ
    (fun α => coneSum Finset.univ fun β => layeredDigitSum (v.sys P h7) n (a (α, β)) (E (α, β)))
  have e2 : ∀ α, (v.core P).shiftIncrement (coneSum Finset.univ fun β => layeredDigitSum (v.sys P h7) n (a (α, β)) (E (α, β))) =
      coneSum Finset.univ fun β => v.cone2 P n (a (α, β)) (E (α, β)) := fun α => by
    rw [ZeroEstimates.Core.shift_finsetBoxSum]; simp only [hc]
  calc v.coneSum2 P n a E = (v.core P).shiftIncrement (coneSum Finset.univ fun i => layeredDigitSum (v.sys P h7) n (a i) (E i)) := by
        rw [e1]; simp only [ZeroEstimates.Setup2.coneSum2, hc]
    _ = (v.core P).shiftIncrement (coneSum Finset.univ fun α => coneSum Finset.univ fun β =>
          layeredDigitSum (v.sys P h7) n (a (α, β)) (E (α, β))) := by
        rw [FlatSubcone.finsetBoxSum_prod hK (w := fun i => layeredDigitSum (v.sys P h7) n (a i) (E i)) hmem]
    _ = _ := by rw [hBoxSumAux]; simp only [e2]

end ScaledLevelEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_rat_conjugate_box_approx {w : Setup2 L} {sc : InfiniteDepthScaling} {S G : ℝ} (hreg : w.GrowthScale sc.ω S G) (hc : w.supportedSet ≤ sc.T)
    (hST : S ≤ sc.T) (hELeSPow : sc.e ≤ S⁻¹ ^ 14) (hTauLe15 : sc.τ ≤ tau2 S) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeightsFamily sc (q α) (a α))
    (hCardLeS3 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (X : ∀ α, SampleDomain → ResidueVector w.D (q α))
    (hX : Uniform2 (fun o α => X α o)) :
    ∃ x' : w.W.M.F, w.IsRat x' (sc.G ^ 2 * S ^ 20) (sc.G ^ 2 * S ^ 20) ∧ dist x' (w.combinedConjugateBoxSum J X) ≤ S⁻¹ ∧
      sc.ω.ForMostGoodPrimes S⁻¹ fun P => ∀ E : σ × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        w.conjugatesNearResidues P sc.n sc.τ E (fun α => w.galoisIntegerLift 1 (X α)) →
          dist (w.reduce2 P (w.combinedConjugateBoxSum J X)) (w.toBase5.coneSum2 P sc.n (fun i => a i.1 i.2) E) ≤ S⁻¹ := by
  classical
  have hIn : w.Support2 sc.ω := hreg.2.1
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hG : 100 ≤ sc.G := hT.trans sc.threshold_le_half
  have he0 : 0 < sc.e := sc.tPowInvPos
  obtain ⟨hXCoordNondegenerate, -⟩ := (nondegenerate_family_iff (E := X)).mp hX
  obtain ⟨N₁, hNOneEqAutCard⟩ : ∃ k : ℕ, k = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  obtain ⟨N₂, hNTwoEqMax⟩ : ∃ k : ℕ, k = max (Fintype.card σ) 1 := ⟨_, rfl⟩
  have hN₁ : 1 ≤ N₁ := by rw [hNOneEqAutCard]; exact Fintype.card_pos
  have hN₂ : 1 ≤ N₂ := by rw [hNTwoEqMax]; exact le_max_right _ _
  have hCardLeNTwo : Fintype.card σ ≤ N₂ := by rw [hNTwoEqMax]; exact le_max_left _ _
  have hCardDEqNOne : Fintype.card w.D = N₁ := by
    rw [hNOneEqAutCard, w.card_index_eq_finrank2, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hCLeS : w.supportedSet ≤ S := (le_self_pow₀ (hOneLeCardD.trans hdc) (by norm_num)).trans hreg.2.2
  have hN1LeS : (N₁ : ℝ) ≤ S := by rw [← hCardDEqNOne]; linarith
  have hM : (N₁ : ℝ) * N₂ ≤ S := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · have : N₂ = 1 := by simp [hNTwoEqMax, h0]
      rw [this, Nat.cast_one, mul_one]; exact hN1LeS
    · have : N₂ = Fintype.card σ := by rw [hNTwoEqMax]; exact max_eq_left h0
      rw [Fintype.card_prod, Nat.cast_mul] at hCardLeS3
      rw [this, hNOneEqAutCard, mul_comm]; exact hCardLeS3
  have hu1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he₀ : sc.e ≤ S⁻¹ ^ 4 := hELeSPow.trans (pow_le_pow_of_le_one (by positivity) hu1 (by norm_num))
  set S₁ : ℝ := (N₁ : ℝ) * (sc.G + 2) with hS₁
  set B₁ : ℝ := (N₁ : ℝ) * sc.G + w.supportedSet * N₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4) with hB₁
  set S₂ : ℝ := (N₂ : ℝ) * (2 * S₁ + 2) with hS₂
  set e₂ : ℝ := 20 * (N₁ : ℝ) * S⁻¹ ^ 4 with he₂
  set B₂ : ℝ := (N₂ : ℝ) * B₁ + w.supportedSet * N₂ * S₂ * Real.log (2 * S₂ / e₂) with hB₂
  obtain ⟨hDeriv, hParamAux, hParamEstimate, hParamScale, hParamBound, hParamControl, hR, hB⟩ := TwoStageBudgetBounds.auxiliary_parameter_bounds (d := (Fintype.card w.D : ℝ))
    (Λ := sc.ω.Λ) (e := sc.e) hS hG (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) hM hCLeS hOneLeCardD hdc he0
    hELeSPow sc.lambdaLe hS₁ hB₁ hS₂ he₂ hB₂
  have hApproxEach : ∀ α, w.PathApproximation (w.sumVanishingWeights (J α) (X α)) (2 * S₁) B₁ e₂ ∧
      sc.ω.ForMostGoodPrimes (S⁻¹ ^ 3) fun P => dist (w.reduce2 P (w.sumVanishingWeights (J α) (X α)))
        (coneSum Finset.univ fun τ' => w.reduce2 P ((J α τ').Y (X α))) ≤ e₂ + S⁻¹ ^ 3 := by
    intro α
    obtain ⟨h1, h2⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N₁) (by rw [hNOneEqAutCard]; exact Finset.card_univ.le) hN₁
      (fun τ' => (J α τ').Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := S⁻¹ ^ 4)
      (e₁ := S⁻¹ ^ 3) (S := S₁) (fun τ' _ => ((J α τ').outputNode _ (hXCoordNondegenerate α)).mean2)
      (fun τ' _ => ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono w ((J α τ').approx _ (hXCoordNondegenerate α)) le_rfl le_rfl he₀)
      (fun _ _ => le_rfl) (by linarith) (by linarith) (by positivity)
      (pow_le_one₀ (by positivity) hu1) (by positivity) hS₁ hDeriv
    simp only [one_smul] at h1 h2
    exact ⟨h1, h2⟩
  have hJointApprox := ZeroEstimates.Field.Quantitative2.Setup2.generator_sums_fixed_and_polar w J X hXCoordNondegenerate
  obtain ⟨hA, hC⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N₂) (Finset.card_univ.le.trans hCardLeNTwo) hN₂
    (fun α => w.sumVanishingWeights (J α) (X α)) (fun _ => 1) sc.ω hIn (R₀ := 2 * S₁) (B₀ := B₁) (e₀ := e₂)
    (e₁ := S⁻¹ ^ 3) (S := S₂) (fun α _ => (hJointApprox.1 α).2.mean2) (fun α _ => (hApproxEach α).1)
    (fun _ _ => le_rfl) hParamScale hParamEstimate hParamBound hParamControl (by positivity) hS₂ hParamAux
  simp only [one_smul] at hA hC
  obtain ⟨hdist, hDistAux, hMonoBound⟩ := TwoStageBudgetBounds.combined_errors_le_inv (m := (Fintype.card σ : ℝ)) (e := sc.e) hS
    (by exact_mod_cast hN₁) (by exact_mod_cast hN₂) (by positivity) (by exact_mod_cast hCardLeNTwo) hM he0.le hELeSPow
  obtain ⟨y, hy, hYApprox⟩ := ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono w hA hR hB hMonoBound
  refine ⟨y, hy, hYApprox, ?_⟩
  have hPairIndexEstimate := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω (Finset.univ : Finset (σ × (L ≃ₐ[ℚ] L))) (fun _ => sc.e) _
    (fun i _ => (J i.1 i.2).names (X i.1) (hXCoordNondegenerate i.1))
  have hSigmaEstimate := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω (Finset.univ : Finset σ) (fun _ => S⁻¹ ^ 3) _
    (fun α _ => (hApproxEach α).2)
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hPairIndexEstimate hSigmaEstimate) hC) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
      ← hNOneEqAutCard]
    linarith
  rintro P hP ⟨⟨hPrimeCondition, hPs⟩, hPc⟩ E hE
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hENondegenerate : Uniform2 (fun o i => E i o) := by convert hE.1
  have hIs : ∀ α τ', w.nearResidues P sc.n sc.τ (E (α, τ')) (fun o => lift2 (w.galoisConjugateBasis τ') (X α o)) := by
    intro α τ'
    refine ⟨(nondegenerate_family_iff.mp hENondegenerate).1 (α, τ'), ?_⟩
    have h := hE.2 α τ'
    have hMismatchEq : (fun o => E (α, τ') o ≠ w.evalOrZero P sc.n (lift2 (w.galoisConjugateBasis τ') (X α o))) =
        fun o => E (α, τ') o ≠ w.evalOrZero P sc.n (τ' • w.galoisIntegerLift 1 (X α) o) := by
      funext o; rw [← w.galoisIntegerLift_eq_smul τ' (X α) o]
    rw [hMismatchEq]; exact h
  have hExpansionEstimate := ScaledLevelEstimates.digit_combination_decomposition w.toBase5 h7 sc.n (fun i => a i.1 i.2) (fun i => (J i.1 i.2).toBoundedStep) E hENondegenerate
  have hOuterSumDist : dist (coneSum Finset.univ fun α => w.reduce2 P (w.sumVanishingWeights (J α) (X α)))
      (coneSum Finset.univ fun α => coneSum Finset.univ fun τ' => w.reduce2 P ((J α τ').Y (X α))) ≤
      Fintype.card σ * (e₂ + S⁻¹ ^ 3) := by
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ((Finset.sum_le_sum fun α _ => hPs α (Finset.mem_univ α)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hInnerSumDist : ∀ α, dist (coneSum Finset.univ fun τ' => w.reduce2 P ((J α τ').Y (X α)))
      (coneSum Finset.univ fun τ' => w.toBase5.cone2 P sc.n (a α τ') (E (α, τ'))) ≤ N₁ * sc.e := fun α => by
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ((Finset.sum_le_sum fun τ' _ =>
      hPrimeCondition (α, τ') (Finset.mem_univ _) (E (α, τ')) (hIs α τ')).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNOneEqAutCard]
  have hDoubleSumDist : dist (coneSum Finset.univ fun α => coneSum Finset.univ fun τ' => w.reduce2 P ((J α τ').Y (X α)))
      (coneSum Finset.univ fun α => coneSum Finset.univ fun τ' => w.toBase5.cone2 P sc.n (a α τ') (E (α, τ'))) ≤
      Fintype.card σ * (N₁ * sc.e) := by
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ((Finset.sum_le_sum fun α _ => hInnerSumDist α).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hExpansionEstimate]
  calc dist (w.reduce2 P (w.combinedConjugateBoxSum J X))
        (coneSum Finset.univ fun α => coneSum Finset.univ fun τ' => w.toBase5.cone2 P sc.n (a α τ') (E (α, τ')))
      ≤ dist (w.reduce2 P (w.combinedConjugateBoxSum J X)) (coneSum Finset.univ fun α => w.reduce2 P (w.sumVanishingWeights (J α) (X α))) +
          dist (coneSum Finset.univ fun α => w.reduce2 P (w.sumVanishingWeights (J α) (X α)))
            (coneSum Finset.univ fun α => coneSum Finset.univ fun τ' => w.reduce2 P ((J α τ').Y (X α))) +
          dist (coneSum Finset.univ fun α => coneSum Finset.univ fun τ' => w.reduce2 P ((J α τ').Y (X α)))
            (coneSum Finset.univ fun α => coneSum Finset.univ fun τ' => w.toBase5.cone2 P sc.n (a α τ') (E (α, τ'))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (20 * N₂ * e₂ + S⁻¹ ^ 3) + Fintype.card σ * (e₂ + S⁻¹ ^ 3) + Fintype.card σ * (N₁ * sc.e) :=
        add_le_add_three hPc hOuterSumDist hDoubleSumDist
    _ ≤ S⁻¹ := hdist

end ZetaTheory.GridApproximation.ConjugateBoxEstimates
