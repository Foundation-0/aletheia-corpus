/- Reading edition
For M.mass2 = 1 over algebraically closed K, builds EquivariantFamilyData for
gradedPencilPoint at large j, ϱ and θ ∈ [0, 1), equates corrected original and swapped
basis values to gradedJetSpace, and pushes data along invariant cancelling cells.
-/

module

public import P.PrimeCoordinates.P.PrimeFieldPencilPoints
import P.PrimeCoordinates.P.ProjectiveLineJetHeightEstimates
import P.PrimeCoordinates.P.PushforwardDefectAndPlaneBounds
import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair VectorJetEstimates
variable [IsAlgClosed K] (hM : M.mass2 = 1) (X : EquivariantFiltrationPair a)
include hM
theorem exists_uniform_approx_step_fiber {ε : ℝ} (hε : 0 < ε) : ∃ j₀ rhoThreshold, ∀ j ≥ j₀, ∀ ϱ ≥ rhoThreshold, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : EquivariantFamilyData X ε, Φ.H = X.gradedPencilPoint j θ ϱ ∧ (∀ Z, Φ.HasPairingLowerBound 0 Z) ∧ (∀ Y, Φ.HasThresholdUpperBound ε Y) ∧ Φ.HasUniversalPairingLowerBound 0 := by
  have hS := normOf_nonneg X.vectorStarAtInfinity
  obtain ⟨η, hLeftEstimate, hRightEstimate, hη⟩ := ((eventually_le_of_continuous_zero (E := fun η => 4 * (p + 1) * η * norm2 X.vectorStarAtInfinity)
    (by fun_prop) (by simp) hε).and ((eventually_le_of_continuous_zero (E := fun η =>
      (p + 1) * (2 * η * norm2 X.vectorStarAtInfinity) + p * (2 * η * norm2 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * norm2 X.vectorStarAtInfinity + p * norm2 (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have hEtaBound : 2 * η * norm2 X.vectorStarAtInfinity ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have hTendstoZero : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, hTailLeHalfEta⟩ := eventually_atTop.1 (hTendstoZero.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨rhoThreshold, hDistLeHalfEta⟩ :=
    eventually_atTop.1 ((Filtration2.tendsto_dist_truncate (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, rhoThreshold, fun j hj ϱ hRhoLower θ hθ => ?_⟩
  have hApproxAux := invariantJetApproximation_primePowerCell hM X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).truncate2 ϱ) + 2 / p ^ j ≤ η := by linarith [hTailLeHalfEta j hj, hDistLeHalfEta ϱ hRhoLower]
  have h : InvariantJetApproximation X j (primePowerCell p X.isOpposite_base j θ ϱ) η := ⟨hApproxAux.inv, hApproxAux.cancelsOnSteps, hApproxAux.approx_f_zero.trans le, hApproxAux.approx_h_zero.trans le⟩
  refine ⟨{ H := vectorJet X j (primePowerCell p X.isOpposite_base j θ ϱ)
            G_equivariant := fun g _ => h.vectorJet_equivariant g
            H_smul_invariant := fun _ v hr => vectorJet_smul X j _ hr v
            tail := fun A => by rw [vectorJet_dist_truncate]; linarith
            norm := by rw [vectorJet_basis_zero_norm, sub_self, abs_zero]; exact hε.le
            mean := by rw [vectorJet_basis_zero_firstMoment, abs_zero]; exact hε.le
            defect_bound := fun i hi => (h.sectionMassDefect_le i hi).trans hEtaBound
            compatibility := h.vectorJet_gram_sum_error_le.trans hEtaBound
            projectiveStarNorm_lower_bound := h.projectiveStarNorm_lower_bound.trans (add_le_add le_rfl hRightEstimate) }, rfl, fun Z hZ => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.sum_pairing_le_vectorJet hZ
  · refine (h.vectorStarNormSq_le_of_cancelsAt_zero hY).trans (add_le_add le_rfl (hLeftEstimate.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (normOf_nonneg _)))
  · simpa using sum_map_pairing_le_vectorJet X j θ ϱ φ (hφ Unit) hn hk
theorem corrected_basis_value_eq_graded_jet (j θ ϱ) : X.gradedPencilPoint j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (primeFieldInterp X.projectiveHalfBoxSum).gradedJetSpace j (0 : K) (primePowerCell p X.isOpposite_base j θ ϱ) := by
  have keep := graded_jet_space_shift_cancel j (0 : K) X.opposite_V (fun s => (X.compatible_refl.cancels_plane_projective_values s).1)
    (rounded_pair_cancels_on_steps (p := p) X.isOpposite_base j θ ϱ (compatible_zero_vector_sum X)) (rounded_pair_cancels_on_steps X.isOpposite_base j θ ϱ (compatible_zero_dual_sum X)) (1 / 2)
  simp only [(X.midpoint_box_half_plane _).1, mul_one_div] at keep
  rw [gradedPencilPoint, incident_line_basis_zero, keep]
theorem swapped_basis_value_eq_graded_jet (h : Filtration2.IsOpposite (X.h 1) (X.f 1)) (j θ ϱ) :
    a.toFiltration3 (swapCoords p 0 1) (X.dual.gradedPencilPoint j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.dual.V') =
      (primeFieldInterp X.projectiveHalfBoxSum).gradedJetSpace j (0 : K) (primePowerCell p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := exists_projective_scaling (p := p) (neg_ne_zero.2 one_ne_zero)
  have hOppositePair := (mapFiltration_isOpposite_iff (a.hom (swapCoords p 0 1)) (a.size2 _ Unit)).2 X.dual.isOpposite_base
  have cells := map_rounded_pair_of_opposite (p := p) X.dual.isOpposite_base j θ ϱ _ _ hOppositePair
  have hf : a.toFiltration3 (swapCoords p 0 1) (X.dual.f 0) = X.h 1 := by rw [dual_f, swap_action_h, Equiv.swap_apply_left]
  have hh : a.toFiltration3 (swapCoords p 0 1) (X.dual.h 0) = X.f 1 := by rw [dual_h, swap_action_f, Equiv.swap_apply_left]
  rw [primePowerCell_congr (p := p) hOppositePair h hf hh] at cells
  have hActionEq : (fun s => FiniteRankModel.mapFiltration (a.hom (swapCoords p 0 1)) (a.size2 _ Unit) (X.dual.projectiveHalfBoxSum s)) = fun s => X.projectiveHalfBoxSum (γ • s) :=
    funext (swap_dual_line_neg_reparam X h₁ h₂)
  rw [corrected_basis_value_eq_graded_jet hM, GroupAction2.toFiltration3, graded_jet_space_map _ _ _ _ _ _ _ cells.1 cells.2, hActionEq, ← projective_embedding_zero (p := p), graded_jet_space_change_coordinates,
    h₂, mul_zero]
theorem EquivariantFamilyData.exists_cell_pushforward {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : EquivariantFamilyData X η) (c : LocalModels.CellDecomposition M),
    (∀ g, a.toFiltration3 (reindexHom p succEmbedding g) c.z = c.z ∧ a.toFiltration3 (reindexHom p succEmbedding g) c.z' = c.z') →
    (∀ i ≤ 1, Filtration2.CancelsOnSteps c.z c.z' (X.f i) ∧ Filtration2.CancelsOnSteps c.z c.z' (X.h i)) →
    ∃ Φ' : EquivariantFamilyData X ε, (∀ v, Φ'.H v = c.pushforward2.toFiltration3 (Φ.H v)) ∧ ∀ δ, Φ.HasUniversalPairingLowerBound δ → Φ'.HasUniversalPairingLowerBound δ := by
  obtain ⟨η, hLeftEstimate, hRightEstimate, hη⟩ := ((eventually_le_of_continuous_zero (E := fun η => 3 * η) (by fun_prop) (by simp) hε).and
    ((eventually_le_of_continuous_zero (E := fun η => η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (norm2 X.vectorStarAtInfinity + η + norm2 (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have le : η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv hCancels => ?_⟩
  have h : InvariantCancellingPair X c := ⟨inv, hCancels⟩
  have tail (A : ℝ≥0) : dist (c.pushforward2.toFiltration3 Φ.H₀) ((c.pushforward2.toFiltration3 Φ.H₀).truncate2 A) = dist Φ.H₀ (Φ.H₀.truncate2 A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, Filtration2.dist_truncate_sq, Filtration2.dist_truncate_sq, law_toFiltration]
  refine ⟨{ H := fun v => c.pushforward2.toFiltration3 (Φ.H v)
            G_equivariant := fun g v hV => by rw [h.action_pushforward_comm, Φ.G_equivariant g v hV]
            H_smul_invariant := fun r v hr => by rw [Φ.H_smul_invariant r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [norm_toFiltration]; exact Φ.norm.trans le
            mean := by rw [firstMoment_toFiltration]; exact Φ.mean.trans le
            defect_bound := fun i hi => (h.sectionMassDefect_le Φ i hi).trans le
            compatibility := (h.vectorJet_gram_sum_error_le Φ).trans hLeftEstimate
            projectiveStarNorm_lower_bound := (h.projectiveStarNorm_lower_bound Φ hM).trans (add_le_add le_rfl hRightEstimate) }, fun _ => rfl,
    fun δ hDeltaBound N φ hφ n n' hn hk => ?_⟩
  exact (hDeltaBound N φ hφ n n' hn hk).trans (gram_mapFiltration_le_mapFiltration_pushforward c φ (hφ Unit) hn hk _)

end AuxiliaryTheory.PrimeCoordinates
