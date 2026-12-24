/- Reading edition
Constructs step fibers whose generating vectors are pencil points for large indices, with
prescribed cancellation and bound properties. It also transports step fibers along
equivariant maps that fix the relevant vectors.
-/

module

public import P.PrimeCoordinates.I.IncidentLinesAndPrimeFieldInterpolation
import P.PrimeCoordinates.P.PencilLineStarNormEstimates
import P.PrimeCoordinates.P.PushforwardGramAndMassDefects
import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair Analytic4
variable [IsAlgClosed K] (hM : M.mass2 = 1) (X : EquivariantFiltrationPair a)
include hM
theorem exists_uniform_approx_step_fiber {ε : ℝ} (hε : 0 < ε) : ∃ j₀ constC2, ∀ j ≥ j₀, ∀ ϱ ≥ constC2, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : EquivariantFamilyData X ε, Φ.H = X.gradedPencilPoint j θ ϱ ∧ (∀ Z, Φ.SlotIndex 0 Z) ∧ (∀ Y, Φ.CoordIndex ε Y) ∧ Φ.BoundedTensorSublattice 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e₁ := eventually_le_of_continuous_zero (E := fun η => 2 * η * norm2 X.vectorStarAtInfinity) (by fun_prop) (by simp) hε
  have e₂ := eventually_le_of_continuous_zero (E := fun η => 4 * (p + 1) * η * norm2 X.vectorStarAtInfinity) (by fun_prop)
    (by simp) hε
  have e₃ := eventually_le_of_continuous_zero (E := fun η => (p + 1) * (2 * η * norm2 X.vectorStarAtInfinity) +
    p * (2 * η * norm2 (X.f 0) + η ^ 2) + 2 * ((2 * p + 1) * η) * ((p + 1) * norm2 X.vectorStarAtInfinity +
      p * norm2 (X.f 0)) + ((2 * p + 1) * η) ^ 2) (by fun_prop) (by simp) hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e₁.and (e₂.and e₃))
  obtain ⟨j₀, hEventuallyAbove⟩ := eventually_atTop.1 ((tendsto_order.1
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))).2
      (δ / 2) (half_pos hδ))
  obtain ⟨constC2, hEventuallyBelowHalf⟩ := eventually_atTop.1
    ((tendsto_order.1 (Filtration2.tendsto_dist_truncate (X.f 0))).2 (δ / 2) (half_pos hδ))
  refine ⟨j₀, constC2, fun j hj ϱ hRho θ hθ => ?_⟩
  have hF := chosen_weights_vanishing hM X j hθ ϱ
  obtain ⟨b₁, b₂, b₃⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg
    (div_pos two_pos (pow_pos (one_pos.trans hp) j)), by linarith [hEventuallyAbove j hj, hEventuallyBelowHalf ϱ hRho]⟩
  refine ⟨{
    H := vectorJet X j (primePowerCell p X.of_equiv2 j θ ϱ)
    H_equivariant g v hWitness := hF.vectorJet_equivariant g hWitness
    H_smul_weight r v hr := vectorJet_smul X j _ hr v
    tail A := (vectorJet_dist_truncate X j _ A).trans_le (le_add_of_nonneg_right hε.le)
    norm := by simp [vectorJet_basis_zero_norm, hε.le]
    mean := by simp [vectorJet_basis_zero_firstMoment, hε.le]
    admissibleMultiplicityFamilies i hi := (hF.admissibleMultiplicityFamilies i hi).trans b₁
    tendsto_bound2 := hF.vectorJet_gram_sum_error_le.trans b₁
    projectiveStarNormBound := hF.projectiveStarNormBound.trans (by linarith) }, rfl, fun Z hZ => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using hF.scaled_adjoint_product_nonneg hZ
  · linarith [hF.coord3 hY, le_mul_of_one_le_right hε.le
      (one_le_pow₀ (le_add_of_nonneg_right (normOf_nonneg _)) : 1 ≤ (1 + norm2 (Y.f 0 ⊞₂ X.h 0)) ^ 2)]
  · simpa using chosen_weights_map X j θ ϱ φ (hφ Unit) hn hk

theorem corrected_basis_value_eq_graded_jet (j θ ϱ) : X.gradedPencilPoint j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (primeFieldInterp X.coordinateSetoid).gradedJetSpace j (0 : K) (primePowerCell p X.of_equiv2 j θ ϱ) := by
  have key := graded_jet_space_shift_cancel (c := primePowerCell p X.of_equiv2 j θ ϱ) j (0 : K) X.opposite_V
    (fun s => (X.compatible_refl.cancels_plane_projective_values s).1) (rounded_pair_cancels_on_steps X.of_equiv2 j θ ϱ (compatible_zero_vector_sum X))
    (rounded_pair_cancels_on_steps X.of_equiv2 j θ ϱ (compatible_zero_dual_sum X)) (1 / 2 : ℝ≥0)
  have pair_compatibility : (fun s => X.coordinateSetoid s ⊞₂ (1 / 2 : ℝ≥0) • X.V) = fun s => X.F (incidentLine (e p 0) s) := by
    funext s; rw [incident_line_basis_zero]; exact (X.midpoint_box_half_plane s).1
  rwa [pair_compatibility, mul_one_div] at key

theorem swapped_basis_value_eq_graded_jet (h : Filtration2.IsOpposite (X.h 1) (X.f 1)) (j θ ϱ) :
    a.toFiltration3 (swapCoords p 0 1) (X.dualValuation.gradedPencilPoint j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.dualValuation.V') =
      (primeFieldInterp X.coordinateSetoid).gradedJetSpace j (0 : K) (primePowerCell p h j θ ϱ) := by
  obtain ⟨γ, hinf, hγ⟩ := exists_projective_scaling (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hz : a.toFiltration3 (swapCoords p 0 1) (X.dualValuation.f 0) = X.h 1 := by rw [dual_f, swap_action_h]; rfl
  have hz' : a.toFiltration3 (swapCoords p 0 1) (X.dualValuation.h 0) = X.f 1 := by rw [dual_h, swap_action_f]; rfl
  have h' : Filtration2.IsOpposite (a.toFiltration3 (swapCoords p 0 1) (X.dualValuation.f 0))
      (a.toFiltration3 (swapCoords p 0 1) (X.dualValuation.h 0)) := hz ▸ hz' ▸ h
  have hc := map_rounded_pair_of_opposite (p := p) X.dualValuation.of_equiv2 j θ ϱ (a.hom (swapCoords p 0 1)) (a.size2 (swapCoords p 0 1) Unit) h'
  rw [chosen_weights_congr h h' hz.symm hz'.symm, corrected_basis_value_eq_graded_jet hM X.dualValuation, GroupAction2.toFiltration3,
    graded_jet_space_map (p := p) _ _ _ _ _ _ _ hc.1 hc.2]
  have pair_compatibility : (fun s => FiniteRankModel.mapFiltration _ _ (X.dualValuation.coordinateSetoid s)) = fun s => X.coordinateSetoid (γ • s) :=
    funext (swap_dual_line_neg_reparam X hinf hγ)
  rw [pair_compatibility, ← projective_embedding_zero (K := K) (p := p), graded_jet_space_change_coordinates, hγ, mul_zero]
  rfl

theorem EquivariantFamilyData.exists_glb_finite_approx {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : EquivariantFamilyData X η) (c : LocalModels.CellDecomposition M),
    (∀ g, a.toFiltration3 (reindexHom p succEmbedding g) c.z = c.z ∧ a.toFiltration3 (reindexHom p succEmbedding g) c.z' = c.z') →
    (∀ i ≤ 1, Filtration2.CancelsOnSteps c.z c.z' (X.f i) ∧ Filtration2.CancelsOnSteps c.z c.z' (X.h i)) →
    ∃ Φ' : EquivariantFamilyData X ε, (∀ v, Φ'.H v = c.pushforward2.toFiltration3 (Φ.H v)) ∧ ∀ δ, Φ.BoundedTensorSublattice δ → Φ'.BoundedTensorSublattice δ := by
  have e₁ := eventually_le_of_continuous_zero (E := fun η => 3 * η) (by fun_prop) (by simp) hε
  have e₂ := eventually_le_of_continuous_zero (E := fun η => η + 2 * ((p + 1) * √(2 * η)) *
    ((p + 1) * (norm2 X.vectorStarAtInfinity + η + norm2 (X.f 0)))) (by fun_prop) (by simp) hε
  obtain ⟨η, ⟨b₁, b₂⟩, hη⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun Φ c inv hInv => ?_⟩
  have hc : InvariantCancellingPair X c := ⟨inv, hInv⟩
  refine ⟨{
    H := fun v => c.pushforward2.toFiltration3 (Φ.H v)
    H_equivariant g v hWitness := by rw [hc.action_pushforward_comm, Φ.H_equivariant g v hWitness]
    H_smul_weight r v hr := by rw [Φ.H_smul_weight r v hr]
    tail A := by
      have e := Filtration2.dist_truncate_sq A (c.pushforward2.toFiltration3 Φ.H₀)
      rw [law_toFiltration, ← Filtration2.dist_truncate_sq, sq_eq_sq₀ dist_nonneg dist_nonneg] at e
      linarith [Φ.tail A]
    norm := by rw [norm_toFiltration]; linarith [Φ.norm]
    mean := by rw [firstMoment_toFiltration]; linarith [Φ.mean]
    admissibleMultiplicityFamilies i hi := (hc.admissibleMultiplicityFamilies Φ i hi).trans (by linarith)
    tendsto_bound2 := (hc.vectorJet_gram_sum_error_le Φ).trans (by linarith)
    projectiveStarNormBound := (hc.projectiveStarNormBound Φ hM).trans (by linarith) }, fun _ => rfl,
    fun δ hs N φ hφ n n' hn hk =>
      (hs N φ hφ n n' hn hk).trans (pushforward_hom_compatibility c φ (hφ Unit) hn hk _)⟩

end AuxiliaryTheory.PrimeCoordinates
