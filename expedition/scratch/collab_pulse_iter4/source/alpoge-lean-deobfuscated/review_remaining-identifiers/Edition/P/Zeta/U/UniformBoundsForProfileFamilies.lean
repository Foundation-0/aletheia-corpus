/- Reading edition
Checks unit bounds, support windows and cardinality inequalities, then shows scaled
profile families and tilted weights satisfy the uniform profile bounds needed later.
-/

module

public import P.Zeta.I.IntegralCoordinateToleranceAndEntry
public import P.Zeta.B.BaseUniformConeApproximation
public import P.Zeta.D.DecreasingStageWeightProfiles
public import P.Zeta.S.ShiftedIndicatorProfileProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace ZetaTheory.GridApproximation.SliceAssembly.UniformBoundChecks
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation ZetaTheory.GridApproximation.RenamingEquivariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem to_bounded_step_of_height_le_one2 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j μ ≤ 1 := by
  unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
  split_ifs <;> simp

theorem shiftedIndicatorProfile_le_one {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    profile2 f h η β j μ ≤ 1 := by
  rcases shifted_indicator_zero_or_one f h η β j μ with h0 | h1
  · rw [h0]; exact zero_le_one
  · rw [h1]

theorem profile_of_height_apply2 {N k : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    totalIndicatorProfile (n := k) f h η t j μ ≤ k := by
  unfold totalIndicatorProfile
  simp only [Finset.sum_apply]
  calc ∑ c : Fin k, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun x => f t x - (c : ℕ)) h η j μ
        ≤ ∑ _c : Fin k, (1 : ℝ≥0) := Finset.sum_le_sum fun c _ => to_bounded_step_of_height_le_one2 _ _ _ _ _
    _ = k := by simp

theorem add_le_card_product {N k M r G : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : 1 ≤ M) (hG : 1 ≤ G) :
    r + k ≤ N * (k * M) * (r + 1) * G := by
  have h1 : k ≤ N * (k * M) := by
    calc k = 1 * (k * 1) := by ring
      _ ≤ N * (k * M) := by gcongr
  calc r + k ≤ k * (r + 1) := by nlinarith
    _ ≤ N * (k * M) * (r + 1) := by gcongr
    _ = N * (k * M) * (r + 1) * 1 := by ring
    _ ≤ N * (k * M) * (r + 1) * G := by gcongr

omit [IsGalois ℚ L] in
theorem add_le_of_card_le {N k M r : ℕ} {S : ℝ}
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (β : Fin N × Fin k × Fin M) : (r : ℝ) + k ≤ S := by
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos_iff.2 ⟨AlgEquiv.refl⟩
  have := add_le_card_product (r := r) (Fin.pos β.1) (Fin.pos β.2.1) (Fin.pos β.2.2) hG
  calc (r : ℝ) + k = ((r + k : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast this
    _ ≤ S := hcard

theorem rho_weight_to_nnreal_le2 {r : ℕ} {h μ : ℝ} (hh : 0 < h) (h1 : h ≤ μ) (h2 : μ ≤ 1.4 * h) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ZetaTheory.ProjectiveLineShells.rho2 r i).toNNReal ≤ (r : ℝ≥0) := by
  have hx1 : 2 * μ / (3 * h) ≤ 1 := by
    rw [div_le_one (by positivity)]; norm_num at h2; linarith
  have hx0 : 0 ≤ 2 * μ / (3 * h) := div_nonneg (by linarith) (by positivity)
  have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
  unfold ZetaTheory.ProjectiveLineShells.rho2
  nlinarith [mul_nonneg (sub_nonneg.2 hx1) hi, mul_nonneg hx0 hr]

theorem shiftedProfile_support_window (hW : ZeroEstimates.StandardWindowConventions) {ω : PrimeWeights2} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : UnitIntervalModel ω n k f β₀ h η) {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ)
    (hNonzero : profile2 f h η β j μ ≠ 0) : 0 ≤ μ ∧ μ ≤ 2 * h := by
  obtain ⟨-, h1, h2⟩ := mem_window_and_bounds_of_profile_ne_zero hW hw hP β j μ hNonzero
  have hh : 0 < h := hw.1
  norm_num at h2
  constructor <;> linarith

theorem profileFamily_uniformBounds (w : Setup2 L) {ω : PrimeWeights2} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (hCZeroLeOne2 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (hAdmissible22 : UnitIntervalModel ω n k f β₀ h η) (hLogPowLe : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    HasUniformProfileBounds ω S n fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • profileMonomialTable (n := k) f h η r ν.1 ν.2.1 := by
  have hD : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Module.finrank_eq_card_basis w.b, Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L),
      IsGalois.card_aut_eq_finrank]
  refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP => hLogPowLe P hP⟩
  · exact is_decreasing_profile_smul (linear_stage_weights_decreasing (shifted_indicator_decreasing hAdmissible22 α.1) (total_indicator_decreasing hAdmissible22 α.1.1) α.2.1) c₀
  · have hWitness : (c₀ • profileMonomialTable (n := k) f h η r α.1 α.2.1) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le hCZeroLeOne2).trans ?_
      simp only [profileMonomialTable, linearStageWeights]
      have hb := shiftedIndicatorProfile_le_one f h η α.1 m μ
      have hs : ((r - (α.2.1 : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r _
      exact add_le_add ((mul_le_of_le_one_right zero_le hb).trans hs) (profile_of_height_apply2 f h η α.1.1 m μ)
    calc ((c₀ • profileMonomialTable (n := k) f h η r α.1 α.2.1) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast hWitness
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := add_le_of_card_le hcard α.1
  · calc (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) : ℝ)
        = (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) := by
          simp only [Fintype.card_prod, Fintype.card_fin, hD]; push_cast; ring
      _ ≤ S := hcard

theorem tiltedWeights_uniformBounds (hW : ZeroEstimates.StandardWindowConventions) {ω : PrimeWeights2} {S : ℝ} {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)
    {c₀ : ℝ≥0} (hCZeroLeOne2 : c₀ ≤ 1)
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (hAdmissible22 : UnitIntervalModel ω n k f β₀ h η) (hLogPowLe : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S) :
    HasUniformProfileBounds ω S n fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • tiltedProfileWeights (n := k) f h η r h ν.1.1 ν.1.2 := by
  have hh : 0 < h := hAdmissible22.1
  refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, hcard, fun P hP => hLogPowLe P hP⟩
  · exact is_decreasing_profile_smul (tilted_stage_weights_decreasing hh (shifted_indicator_decreasing hAdmissible22 α.1.1) (total_indicator_decreasing hAdmissible22 α.1.1.1)
      (fun j μ hNonzero => shiftedProfile_support_window hW hAdmissible22 hP α.1.1 j μ hNonzero) α.1.2) c₀
  · have hWitness : (c₀ • tiltedProfileWeights (n := k) f h η r h α.1.1 α.1.2) m μ ≤ (r : ℝ≥0) + k := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine (mul_le_of_le_one_left zero_le hCZeroLeOne2).trans ?_
      simp only [tiltedProfileWeights, tiltedStageWeights]
      rw [add_comm (r : ℝ≥0)]
      refine add_le_add (profile_of_height_apply2 f h η α.1.1.1 m μ) ?_
      rcases shifted_indicator_zero_or_one f h η α.1.1 m μ with h0 | h1
      · rw [h0, mul_zero]; exact zero_le
      · obtain ⟨-, hμ1, hMuProp⟩ := mem_window_and_bounds_of_profile_ne_zero hW hAdmissible22 hP α.1.1 m μ (by rw [h1]; exact one_ne_zero)
        rw [h1, mul_one]; exact rho_weight_to_nnreal_le2 hh hμ1 hMuProp α.1.2
    calc ((c₀ • tiltedProfileWeights (n := k) f h η r h α.1.1 α.1.2) m μ : ℝ) ≤ (((r : ℝ≥0) + k : ℝ≥0) : ℝ) := by
          exact_mod_cast hWitness
      _ = (r : ℝ) + k := by push_cast; ring
      _ ≤ S := add_le_of_card_le hcard α.1.1

end ZetaTheory.GridApproximation.SliceAssembly.UniformBoundChecks
