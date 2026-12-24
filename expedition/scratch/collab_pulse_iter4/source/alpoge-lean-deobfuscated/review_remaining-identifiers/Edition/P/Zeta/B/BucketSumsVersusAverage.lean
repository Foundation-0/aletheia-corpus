/- Reading edition
Defines the averaged weighted sum and admissibility hypotheses for profile data, then
compares bucket sums of correlations, damped masses and mass products with the averaged
quantities up to explicit exponentially decaying errors.
-/

module

public import P.Zeta.P.ProfileLabelBucketing
public import P.Zeta.B.BoxBoundShiftAndAssembly
public import P.Zeta.P.ProfileBucketLemmas

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open ZeroEstimates ZeroEstimates.Field.Quantitative2 ZetaTheory.ParameterEstimates.ProfileBucketFacts

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def averagedWeightedSum (D : ProfileCodeData F) (depth2 : ℕ) (η : ℝ) (component2 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) : (L ≃ₐ[ℚ] L) → ℝ → ℝ :=
  stepSum η (averagedProfile (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ) component2 num start

structure AdmissibleProfileHyp (D : ProfileCodeData F) (depth2 K0 : ℕ) (η β₀ : ℝ) : Prop where
  etaPos : 0 < η
  g_le_n : ∀ n t k, D.g n t k ≤ n
  g_prime_le : ∀ n t b k, D.g' n t b k ≤ n
  g_supp : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < depth2
  g_prime_supp : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < depth2
  parameter_bounds : (depth2 : ℝ) * η ≤ β₀
  betaLeLogTwo : β₀ ≤ Real.log 2
  beta_zero_le_one : β₀ ≤ 1

theorem sum_buckets_correlation_eq (D : ProfileCodeData F) (e : ι → F) (he : Function.Injective e)
    (component2 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {depth2 K0 : ℕ} {η β₀ T : ℝ}
    (hDepthParams : AdmissibleProfileHyp D depth2 K0 η β₀) (sh : (L ≃ₐ[ℚ] L) → ℕ → ℝ) :
    ∑ b, primeShiftCorrelation sh K0 T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b) =
      (Fintype.card F : ℝ) ^ 2 * primeShiftCorrelation sh K0 T (averagedWeightedSum L D depth2 η component2 num start) := by
  classical
  rw [Fintype.sum_sum_type]
  have hball : ∀ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.GaloisTransferData (num k))),
      primeShiftCorrelation sh K0 T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2)
        (.inr x)) = 0 := by
    rintro ⟨k, a, r, t⟩
    rw [bucketProfileSum_inr_eq, primeShiftCorrelation_eq_bilinear_diag]
    have hz := fun τ : L ≃ₐ[ℚ] L => firstVariableCoeff_reverse_props hDepthParams.etaPos hDepthParams.parameter_bounds
      (hDepthParams.g_prime_supp (num k) t (decide (τ = component2 k))) (hDepthParams.g_prime_le (num k) t (decide (τ = component2 k)))
      (start k)
    exact primeShiftBilinear_eq_zero_of_short_support sh T hDepthParams.betaLeLogTwo (fun τ u hu => (hz τ).2.2.2 u hu)
      (fun τ u hu => (hz τ).2.2.2 u hu)
  rw [Finset.sum_eq_zero (fun x _ => hball x), add_zero]
  have key := pairAverage_correlation_lineMatrix_eq sh K0 T hDepthParams.etaPos hDepthParams.betaLeLogTwo (fun n => Fin (D.rowCount n))
    (reversedProfileReal D depth2) D.ρ (fun n t j hj => reverse_eq_zero_of_large_index hDepthParams.etaPos hDepthParams.parameter_bounds (hDepthParams.g_supp n t) j hj)
    (fun n t j => by
      show |(reverseShift depth2 (D.g n t) j : ℝ)| ≤ n
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hDepthParams.g_le_n n t ((depth2 : ℤ) - 1 - j)) component2 num start e he
  calc ∑ selectedCoordinates : F × F, primeShiftCorrelation sh K0 T
        (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inl selectedCoordinates))
      = ∑ selectedCoordinates : F × F, primeShiftCorrelation sh K0 T (affineLineSum e
          (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start) selectedCoordinates) := by
        refine Finset.sum_congr rfl fun selectedCoordinates _ => ?_
        obtain ⟨a, b⟩ := selectedCoordinates
        rw [bucketProfileSum_inl_eq_affineLineSum L D e he component2 num start depth2 η a b]
    _ = _ := by rw [sum_eq_card_sq_mul_pairAverage, key]; rfl

theorem sum_buckets_dampedMass_eq_add_error (D : ProfileCodeData F) (e : ι → F) (he : Function.Injective e)
    (component2 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {depth2 K0 : ℕ} {η β₀ T : ℝ}
    (hDepthParams : AdmissibleProfileHyp D depth2 K0 η β₀) (hT : 0 ≤ T) :
    ∃ E : ℝ, 0 ≤ E ∧
      E ≤ ∑ k, (Fintype.card F * D.Q (num k) * D.GaloisTransferData (num k) : ℕ) * (num k : ℝ) * β₀ *
        Real.exp (-((start k : ℝ) * η)) * Fintype.card (L ≃ₐ[ℚ] L) ∧
      ∑ b, dampedMass T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b) =
        (Fintype.card F : ℝ) ^ 2 * dampedMass T (averagedWeightedSum L D depth2 η component2 num start) + E := by
  classical
  have hL := fun i => lineMatrix_props L D hDepthParams.etaPos hDepthParams.parameter_bounds hDepthParams.g_le_n hDepthParams.g_supp component2 num start T i
  have hB := secondary_bucket_mass_bounds L D e component2 num start hDepthParams.etaPos hDepthParams.parameter_bounds hDepthParams.g_prime_le hDepthParams.g_prime_supp T
  refine ⟨∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.GaloisTransferData (num k))),
      dampedMass T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inr x)),
    Finset.sum_nonneg fun x _ => (hB x).1 hT, ?_, ?_⟩
  · calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.GaloisTransferData (num k))),
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η))) :=
          Finset.sum_le_sum fun x _ => (le_abs_self _).trans (hB x).2.1
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  · rw [Fintype.sum_sum_type]
    congr 1
    calc ∑ selectedCoordinates : F × F, dampedMass T
          (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inl selectedCoordinates))
        = ∑ selectedCoordinates : F × F, dampedMass T (affineLineSum e
            (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start) selectedCoordinates) := by
          refine Finset.sum_congr rfl fun selectedCoordinates _ => ?_
          obtain ⟨a, b⟩ := selectedCoordinates
          rw [bucketProfileSum_inl_eq_affineLineSum L D e he component2 num start depth2 η a b]
      _ = _ := by
          rw [sum_affine_dampedMass_eq T e _ fun i u => (hL i).1 u, sum_fiberAverage_lineMatrix_eq_weightedSum]
          rfl

theorem sum_buckets_massProduct_le (D : ProfileCodeData F) (e : ι → F) (he : Function.Injective e)
    (component2 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {depth2 K0 : ℕ} {η β₀ T : ℝ}
    (hDepthParams : AdmissibleProfileHyp D depth2 K0 η β₀) (hT : 0 ≤ T) :
    ∑ b, dampedMass T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b) *
        mass2 T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b) ≤
      (Fintype.card F : ℝ) ^ 2 * (dampedMass T (averagedWeightedSum L D depth2 η component2 num start) *
          mass2 T (averagedWeightedSum L D depth2 η component2 num start)) +
        ∑ k, (Fintype.card F * D.Q (num k) *
            (D.rowCount (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.GaloisTransferData (num k)) : ℕ) *
          (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) := by
  classical
  have hL := fun i => lineMatrix_props L D hDepthParams.etaPos hDepthParams.parameter_bounds hDepthParams.g_le_n hDepthParams.g_supp component2 num start T i
  have hB := secondary_bucket_mass_bounds L D e component2 num start hDepthParams.etaPos hDepthParams.parameter_bounds hDepthParams.g_prime_le hDepthParams.g_prime_supp T
  set cG := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hMonoEq
  set cF := (Fintype.card F : ℝ) with hcF
  have hc : cF ≠ 0 := by rw [hcF]; exact_mod_cast Fintype.card_ne_zero
  have hw : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) hDepthParams.etaPos.le) hDepthParams.parameter_bounds
  rw [Fintype.sum_sum_type]
  have hPairSumBound : ∑ selectedCoordinates : F × F, dampedMass T
        (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inl selectedCoordinates)) *
        mass2 T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inl selectedCoordinates)) ≤
      cF ^ 2 * (dampedMass T (averagedWeightedSum L D depth2 η component2 num start) * mass2 T (averagedWeightedSum L D depth2 η component2 num start)) +
        ∑ k, cF * ((D.rowCount (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    have hm := pairAverage_massProduct_le T hT e he
      (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start)
      (fun i u => (hL i).1 u) (fun i u => (hL i).2.1 u)
    rw [sum_fiberAverage_lineMatrix_eq_weightedSum] at hm
    calc _ = ∑ selectedCoordinates : F × F, dampedMass T (affineLineSum e
            (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start) selectedCoordinates) *
          mass2 T (affineLineSum e
            (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start) selectedCoordinates) := by
          refine Finset.sum_congr rfl fun selectedCoordinates _ => ?_
          obtain ⟨a, b⟩ := selectedCoordinates
          rw [bucketProfileSum_inl_eq_affineLineSum L D e he component2 num start depth2 η a b]
      _ = cF ^ 2 * pairAverage (fun selectedCoordinates => dampedMass T (affineLineSum e
            (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start) selectedCoordinates) *
          mass2 T (affineLineSum e
            (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start) selectedCoordinates)) :=
          sum_eq_card_sq_mul_pairAverage _
      _ ≤ cF ^ 2 * (dampedMass T (averagedWeightedSum L D depth2 η component2 num start) *
            mass2 T (averagedWeightedSum L D depth2 η component2 num start) +
          ∑ i, cF⁻¹ * ∑ u, dampedMass T (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ
              component2 num start i u) * mass2 T (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2)
              D.ρ component2 num start i u)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
          rw [mul_add, Finset.mul_sum]
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]
          exact mul_le_mul_of_nonneg_left (hL i).2.2 (by positivity)
  have hball : ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.GaloisTransferData (num k))),
        dampedMass T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inr x)) *
        mass2 T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inr x)) ≤
      ∑ k, ((Fintype.card F * D.Q (num k) * D.GaloisTransferData (num k) : ℕ) : ℝ) *
        (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.GaloisTransferData (num k))),
          cG ^ 2 * ((num x.1 : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start x.1 : ℝ) * η))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          obtain ⟨-, h1, h2⟩ := hB x
          calc _ ≤ |dampedMass T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1)
                  (profileAssignment L D num component2 depth2) (.inr x)) * mass2 T (bucketProfileSum L η (bucketMap D e num)
                  (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inr x))| := le_abs_self _
            _ = _ := abs_mul _ _
            _ ≤ (cG * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η)))) * (cG * (num x.1 * β₀)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw) (Real.exp_pos _).le))
            _ = _ := by ring
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have heq : ∑ k, ((Fintype.card F * D.Q (num k) *
        (D.rowCount (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.GaloisTransferData (num k)) : ℕ) : ℝ) *
        (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) =
      ∑ k, cF * ((D.rowCount (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) +
        ∑ k, ((Fintype.card F * D.Q (num k) * D.GaloisTransferData (num k) : ℕ) : ℝ) *
          (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcF, hMonoEq]
    push_cast
    ring
  rw [heq]
  linarith

theorem sum_buckets_dampedMass_expand (D : ProfileCodeData F) (e : ι → F) (component2 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) {depth2 K0 : ℕ} {η β₀ T : ℝ} (hDepthParams : AdmissibleProfileHyp D depth2 K0 η β₀) :
    ∑ b, dampedMass T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) b) =
      ∑ k, ∑ a : F, ∑ r : Fin (D.Q (num k)), ∑ ν : Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, ∫ u in (0 : ℝ)..T,
          shiftedStepFunction η (fun j => (profileAssignment L D num component2 depth2 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  classical
  rw [sum_buckets_dampedMass_eq_sum L T η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2)
    (assignment_coeff_shiftChain L D num component2 start hDepthParams.etaPos hDepthParams.parameter_bounds hDepthParams.g_le_n hDepthParams.g_prime_le hDepthParams.g_supp hDepthParams.g_prime_supp)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem sum_labels_weight_eq (D : ProfileCodeData F) (num start : ι → ℕ) (η : ℝ) :
    ∑ n : LabelIndex D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) =
      ∑ k, (Fintype.card F * D.Q (num k) * (D.rowCount (num k) + D.GaloisTransferData (num k)) : ℕ) *
        ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η))) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

open Classical in
theorem gridWeight_shifted_eq_integral (D : ProfileCodeData F) (component2 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {depth2 K0 K : ℕ}
    {η β₀ h x : ℝ} (hDepthParams : AdmissibleProfileHyp D depth2 K0 η β₀) (hx : 0 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + depth2 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k))) :
    shiftedHeight3 h η K (start k) depth2 * ∑ ν : Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, WeightSystem.wt (WeightSystem.indicatorBelow (combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ'))
          η (num k) 0 depth2 =
      h * x * ∑ ν : Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
        ∫ u in (0 : ℝ)..Real.log x,
          shiftedStepFunction η (fun j => (profileAssignment L D num component2 depth2 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  obtain ⟨hle, hsupp⟩ := combineProfiles_bounds L D hDepthParams.g_le_n hDepthParams.g_prime_le hDepthParams.g_supp hDepthParams.g_prime_supp (num k)
    (component2 k) ν τ'
  rw [profileAssignment_eq_reverse, shiftedHeight3, mul_assoc, shifted_gridWeight_eq_integral hx hDepthParams.etaPos hK (hs k) _ hsupp hle, mul_assoc]

end ZetaTheory.ParameterEstimates
