/- Reading edition
Combines nonnegativity, product and sum hypotheses into an abstract inequality, then
specialises it to bound the correlation of profile data by masses, exponentially damped
label terms and bucket counts.
-/

module

public import P.Zeta.B.BucketSumsVersusAverage

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open ZeroEstimates ZeroEstimates.Field.Quantitative2

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem combine_error_estimates {ι β : Type} [Fintype ι] [Fintype β]
    (a coeffB6 quarterMin factorW W n e c : ι → ℝ) (pf em ms : β → ℝ)
    {scaleF G T lq supportedSet hx CC growthCoeff β₀ pfTotal baseMass Mf E weightedSum6 J : ℝ}
    (hFc : 0 < scaleF) (hG : 1 ≤ G) (hhx : 0 < hx) (hCCNonneg2 : 0 ≤ CC) (hCB : 0 ≤ growthCoeff)
    (hBetaNonneg3 : 0 ≤ β₀) (hBetaLeOne : β₀ ≤ 1)
    (ha : ∀ k, 0 ≤ a k) (hCoeffNonneg9 : ∀ k, 0 ≤ coeffB6 k) (hbc : ∀ k, 0 ≤ quarterMin k) (hn : ∀ k, 0 ≤ n k)
    (he : ∀ k, 0 ≤ e k) (hc : ∀ k, 0 ≤ c k)
    (hAMulLe2 : ∀ k, a k * coeffB6 k ≤ scaleF ^ 2) (hQuarterLe : ∀ k, quarterMin k ≤ growthCoeff * coeffB6 k)
    (hML : ∀ k, factorW k ≤ hx * e k)
    (hPfSum : ∑ b, pf b = scaleF ^ 2 * pfTotal) (hS : ∑ k, a k * (factorW k * W k) = hx * ∑ b, em b)
    (hSumEm : ∑ b, em b = scaleF ^ 2 * baseMass + E) (hE : E ≤ ∑ k, a k * quarterMin k * n k * β₀ * e k * G)
    (hSumLe39 : ∑ b, em b * ms b ≤
      scaleF ^ 2 * (baseMass * Mf) + ∑ k, a k * (coeffB6 k + G ^ 2 * quarterMin k) * n k ^ 2 * β₀ ^ 2 * e k)
    (hWeightedSum8 : weightedSum6 = ∑ k, a k * (coeffB6 k + quarterMin k) * (n k ^ 2 * e k))
    (hSumLe31 : ∑ b, pf b ≤
      (∑ k, a k * (factorW k * W k * lq + coeffB6 k * factorW k * n k ^ 2 * c k) + supportedSet) / hx -
        lq * ∑ b, em b + ∑ b, (em b * ms b / G + T ^ 2 * em b) + CC * weightedSum6 + J) :
    pfTotal ≤ baseMass * Mf / G + T ^ 2 * baseMass +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + growthCoeff) * (CC + G ^ 2)) + G * growthCoeff * T ^ 2 * n k * e k) +
      (supportedSet / hx + J) / scaleF ^ 2 := by
  have hGPos : 0 < G := by linarith
  have hNormSqPos : 0 < scaleF ^ 2 := by positivity
  have hHxNe : hx ≠ 0 := hhx.ne'
  have hN : ∑ k, a k * (factorW k * W k * lq + coeffB6 k * factorW k * n k ^ 2 * c k) =
      lq * ∑ k, a k * (factorW k * W k) + ∑ k, a k * coeffB6 k * factorW k * n k ^ 2 * c k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hSumDivDiff : (∑ k, a k * (factorW k * W k * lq + coeffB6 k * factorW k * n k ^ 2 * c k) + supportedSet) / hx -
      lq * ∑ b, em b = (∑ k, a k * coeffB6 k * factorW k * n k ^ 2 * c k) / hx + supportedSet / hx := by
    rw [hN, hS]
    field_simp
    ring
  have hsplit : ∑ b, (em b * ms b / G + T ^ 2 * em b) =
      (∑ b, em b * ms b) / G + T ^ 2 * ∑ b, em b := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  have habc : ∀ k, a k * quarterMin k ≤ growthCoeff * scaleF ^ 2 := fun k => by
    linarith [mul_le_mul_of_nonneg_left (hQuarterLe k) (ha k), mul_le_mul_of_nonneg_left (hAMulLe2 k) hCB]
  have hP : ∀ k, 0 ≤ n k ^ 2 * e k := fun k => mul_nonneg (pow_nonneg (hn k) 2) (he k)
  have hR : (∑ k, a k * coeffB6 k * factorW k * n k ^ 2 * c k) / hx ≤ scaleF ^ 2 * ∑ k, n k ^ 2 * e k * c k := by
    rw [div_le_iff₀ hhx, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ a k * coeffB6 k := mul_nonneg (ha k) (hCoeffNonneg9 k)
    have h2 : 0 ≤ n k ^ 2 * c k := mul_nonneg (pow_nonneg (hn k) 2) (hc k)
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hML k) h1) h2
    have h4 := mul_le_mul_of_nonneg_right (hAMulLe2 k) (mul_nonneg (mul_nonneg hhx.le (he k)) h2)
    linarith [h3, h4]
  have hOneAddGSqMulLe : 1 + G ^ 2 * growthCoeff ≤ (1 + growthCoeff) * G ^ 2 * G := by
    have g2 : 1 ≤ G ^ 2 := by nlinarith
    have hGSqLeGSqMulG : G ^ 2 ≤ G ^ 2 * G := le_mul_of_one_le_right (by positivity) hG
    linarith [mul_le_mul_of_nonneg_left hGSqLeGSqMulG hCB]
  have hSumDivLe : (∑ k, a k * (coeffB6 k + G ^ 2 * quarterMin k) * n k ^ 2 * β₀ ^ 2 * e k) / G ≤
      scaleF ^ 2 * ∑ k, (1 + growthCoeff) * G ^ 2 * (n k ^ 2 * e k) := by
    rw [div_le_iff₀ hGPos, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hX : a k * (coeffB6 k + G ^ 2 * quarterMin k) ≤ scaleF ^ 2 * (1 + G ^ 2 * growthCoeff) := by
      linarith [hAMulLe2 k, mul_le_mul_of_nonneg_left (habc k) (sq_nonneg G)]
    have hWeightedTermNonneg : 0 ≤ a k * (coeffB6 k + G ^ 2 * quarterMin k) :=
      mul_nonneg (ha k) (add_nonneg (hCoeffNonneg9 k) (mul_nonneg (sq_nonneg G) (hbc k)))
    have hBetaSqLeOne : β₀ ^ 2 ≤ 1 := by nlinarith
    have s1 := mul_le_mul_of_nonneg_left hBetaSqLeOne (mul_nonneg hWeightedTermNonneg (hP k))
    have s2 := mul_le_mul_of_nonneg_right hX (hP k)
    have hWeightedBetaSqLe := mul_le_mul_of_nonneg_left hOneAddGSqMulLe (mul_nonneg hNormSqPos.le (hP k))
    linarith [s1, s2, hWeightedBetaSqLe]
  have hTSqELeSum : T ^ 2 * E ≤ scaleF ^ 2 * ∑ k, G * growthCoeff * T ^ 2 * n k * e k := by
    refine (mul_le_mul_of_nonneg_left hE (sq_nonneg T)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQ : 0 ≤ T ^ 2 * n k * e k * G :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg T) (hn k)) (he k)) hGPos.le
    have q := mul_le_mul_of_nonneg_right (habc k) hQ
    have r := mul_le_mul_of_nonneg_left hBetaLeOne (mul_nonneg (mul_nonneg (ha k) (hbc k)) hQ)
    linarith [q, r]
  have hCCLe : CC * weightedSum6 ≤ scaleF ^ 2 * ∑ k, CC * (1 + growthCoeff) * (n k ^ 2 * e k) := by
    rw [hWeightedSum8, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hY : a k * (coeffB6 k + quarterMin k) ≤ scaleF ^ 2 * (1 + growthCoeff) := by linarith [hAMulLe2 k, habc k]
    have := mul_le_mul_of_nonneg_right hY (mul_nonneg hCCNonneg2 (hP k))
    linarith [this]
  have hEmMsLe : (∑ b, em b * ms b) / G ≤ scaleF ^ 2 * (baseMass * Mf / G) +
      (∑ k, a k * (coeffB6 k + G ^ 2 * quarterMin k) * n k ^ 2 * β₀ ^ 2 * e k) / G := by
    calc (∑ b, em b * ms b) / G
        ≤ (scaleF ^ 2 * (baseMass * Mf) + ∑ k, a k * (coeffB6 k + G ^ 2 * quarterMin k) * n k ^ 2 * β₀ ^ 2 * e k) / G :=
          (div_le_div_iff_of_pos_right hGPos).mpr hSumLe39
      _ = _ := by ring
  have hsum : ∑ k, n k ^ 2 * e k * c k + ∑ k, (1 + growthCoeff) * G ^ 2 * (n k ^ 2 * e k) +
      ∑ k, G * growthCoeff * T ^ 2 * n k * e k + ∑ k, CC * (1 + growthCoeff) * (n k ^ 2 * e k) =
      ∑ k, (n k ^ 2 * e k * (c k + (1 + growthCoeff) * (CC + G ^ 2)) + G * growthCoeff * T ^ 2 * n k * e k) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hScaledSumEq := congrArg (fun s => scaleF ^ 2 * s) hsum
  have hl := hSumLe31
  rw [hSumDivDiff, hsplit, hSumEm] at hl
  have hScaledMassBound : scaleF ^ 2 * pfTotal ≤ scaleF ^ 2 * (baseMass * Mf / G + T ^ 2 * baseMass +
      ∑ k, (n k ^ 2 * e k * (c k + (1 + growthCoeff) * (CC + G ^ 2)) + G * growthCoeff * T ^ 2 * n k * e k)) +
      (supportedSet / hx + J) := by
    rw [← hPfSum]
    linarith [hl, hR, hEmMsLe, hSumDivLe, hTSqELeSum, hCCLe, hScaledSumEq]
  rw [← sub_le_iff_le_add', le_div_iff₀ hNormSqPos]
  linarith [hScaledMassBound]

theorem correlation_bound_of_profile_data (D : ProfileCodeData F) (e : ι → F) (he : Function.Injective e)
    (component2 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {depth2 K0 K : ℕ} {η β₀ x h lq logCoeff3 CC growthCoeff δ supportedSet : ℝ}
    (hDepthParams : AdmissibleProfileHyp D depth2 K0 η β₀) (hx : 1 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + depth2 ≤ K) (hh : 0 < h) (hLogCoeffNonneg : 0 ≤ logCoeff3) (hCCNonneg2 : 0 ≤ CC) (hCB : 0 ≤ growthCoeff)
    (hδ : 0 ≤ δ) (hnum : ∀ k, 1 ≤ num k)
    (hStripCard : ∀ k, D.Q (num k) * D.rowCount (num k) ≤ Fintype.card F)
    (hB : ∀ k, (D.GaloisTransferData (num k) : ℝ) ≤ growthCoeff * D.rowCount (num k))
    (hSumLe31 : ∑ b, primeShiftCorrelation (frobeniusShare L) K0 (Real.log x)
             (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b) ≤
        (∑ k, (Fintype.card F * D.Q (num k) : ℕ) *
            (shiftedHeight3 h η K (start k) depth2 *
                (∑ ν : Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
                  WeightSystem.wt (WeightSystem.indicatorBelow (combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ'))
                    η (num k) 0 depth2) * lq +
              D.rowCount (num k) * shiftedHeight3 h η K (start k) depth2 * (num k : ℝ) ^ 2 *
                (logCoeff3 * Real.log (num k) + δ * Real.log x)) + supportedSet) / (h * x) -
          lq * ∑ b, dampedMass (Real.log x)
            (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b) +
          ∑ b, (dampedMass (Real.log x)
              (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b) *
              mass2 (Real.log x)
                (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b) /
                Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * dampedMass (Real.log x)
              (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b)) +
          CC * ∑ n : LabelIndex D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) +
          Fintype.card (BucketIndex D num) / Real.sqrt x) :
    primeShiftCorrelation (frobeniusShare L) K0 (Real.log x) (averagedWeightedSum L D depth2 η component2 num start) ≤
      dampedMass (Real.log x) (averagedWeightedSum L D depth2 η component2 num start) *
          mass2 (Real.log x) (averagedWeightedSum L D depth2 η component2 num start) / Fintype.card (L ≃ₐ[ℚ] L) +
        Real.log x ^ 2 * dampedMass (Real.log x) (averagedWeightedSum L D depth2 η component2 num start) +
        ∑ k, ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
            (logCoeff3 * Real.log (num k) + δ * Real.log x +
              (1 + growthCoeff) * (CC + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
          Fintype.card (L ≃ₐ[ℚ] L) * growthCoeff * Real.log x ^ 2 * num k *
            Real.exp (-((start k : ℝ) * η))) +
        (supportedSet / (h * x) + Fintype.card (BucketIndex D num) / Real.sqrt x) / (Fintype.card F : ℝ) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hT : 0 ≤ Real.log x := (Real.log_pos hx).le
  have hBetaNonneg3 : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) hDepthParams.etaPos.le) hDepthParams.parameter_bounds
  have hFc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hG : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨E, -, hESpec, hEAux⟩ := sum_buckets_dampedMass_eq_add_error L D e he component2 num start hDepthParams hT
  refine combine_error_estimates
    (fun k => ((Fintype.card F * D.Q (num k) : ℕ) : ℝ)) (fun k => (D.rowCount (num k) : ℝ))
    (fun k => (D.GaloisTransferData (num k) : ℝ)) (fun k => shiftedHeight3 h η K (start k) depth2)
    (fun k => ∑ ν : Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
      WeightSystem.wt (WeightSystem.indicatorBelow (combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ')) η (num k) 0 depth2)
    (fun k => (num k : ℝ)) (fun k => Real.exp (-((start k : ℝ) * η)))
    (fun k => logCoeff3 * Real.log (num k) + δ * Real.log x)
    (fun b => primeShiftCorrelation (frobeniusShare L) K0 (Real.log x) (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b))
    (fun b => dampedMass (Real.log x) (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b)) (fun b => mass2 (Real.log x) (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b))
    (E := E) hFc hG (mul_pos hh hxpos) hCCNonneg2 hCB hBetaNonneg3 hDepthParams.beta_zero_le_one
    (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _)
    (fun k => Nat.cast_nonneg _) (fun k => (Real.exp_pos _).le) ?_ ?_ hB ?_
    (sum_buckets_correlation_eq L D e he component2 num start hDepthParams (frobeniusShare L)) ?_ hEAux ?_ ?_ ?_ hSumLe31
  · intro k
    exact add_nonneg (mul_nonneg hLogCoeffNonneg (Real.log_nonneg (Nat.one_le_cast.mpr (hnum k))))
      (mul_nonneg hδ hT)
  · intro k
    have h1 : Fintype.card F * D.Q (num k) * D.rowCount (num k) ≤ Fintype.card F ^ 2 := by
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (hStripCard k)
    exact_mod_cast h1
  · intro k
    unfold shiftedHeight3
    have hxe : x = Real.exp ((K : ℝ) * η) := by rw [hK, Real.exp_log hxpos]
    rw [hxe, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh.le
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) depth2) hDepthParams.etaPos.le]
  · rw [sum_buckets_dampedMass_expand L D e component2 num start hDepthParams (T := Real.log x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw := fun (a : F) (r : Fin (D.Q (num k))) =>
      gridWeight_shifted_eq_integral L D component2 num start (h := h) hDepthParams hxpos hK hs k a r
    conv_rhs => rw [Finset.mul_sum]; enter [2, a]; rw [Finset.mul_sum]
    simp only [← hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine hESpec.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    ring
  · refine (sum_buckets_massProduct_le L D e he component2 num start hDepthParams hT).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · rw [sum_labels_weight_eq D num start η]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

end ZetaTheory.ParameterEstimates
