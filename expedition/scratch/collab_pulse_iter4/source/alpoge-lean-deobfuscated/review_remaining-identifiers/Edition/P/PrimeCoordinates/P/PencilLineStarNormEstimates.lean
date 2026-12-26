/- Reading edition
Studies affine point values, pencil lines and transverse lines over ZMod p, shows their
projective star norms equal the vector star norm, and assembles approximations into a
quadratic plane height inequality.
-/

module

public import P.PrimeCoordinates.V.VectorJetDefectEstimates
import P.PrimeCoordinates.P.PlaneHeightFirstMomentBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
namespace Analytic4
variable (X : EquivariantFiltrationPair a)
def affinePointValue (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (embedVector succEmbedding (projectiveVector i) + r • e p 0)
def pencilLine2 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F :=
  t.elim y (affinePointValue X i)
def transverseLine (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (affinePointValue X OnePoint.infty r') fun s => affinePointValue X s (r + s * r')
section AdmissibleFamily
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem norm_affine_point_value (i r) : norm2 (affinePointValue X i r) = norm2 (X.f 0) := by
  refine X.norm_from_zero_filtration_eq fun h0 => ?_
  obtain rfl : r = 0 := by simpa [shifted_vector_coord_zero] using congrArg (coordForm2 p 0) h0
  rw [zero_smul, add_zero, ← map_zero (embedVector (p := p) succEmbedding)] at h0
  exact projective_vector_ne_zero i (up_injective succEmbedding h0)
theorem exists_pencil_reparametrization : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, pencilLine2 X (X.f 0) i = fun t => X.F (incidentLine (projectiveVector i) (γ • t)) := by
  obtain ⟨γ, hinf, h0, hs⟩ := exists_projective_inversion (p := p)
  refine ⟨γ, hinf, fun i => funext fun t => ?_⟩
  induction t using OnePoint.rec with
  | infty => simp [pencilLine2, hinf, incidentLine]
  | coe s =>
    by_cases hs0 : s = 0
    · subst hs0; simp [pencilLine2, affinePointValue, h0, incidentLine]
    · rw [hs s hs0]
      simp only [pencilLine2, affinePointValue, OnePoint.elim_some, incidentLine]
      conv_rhs => rw [← X.F_smul_weight s _ hs0]
      rw [smul_add, _root_.smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
theorem transverse_line_eq_matrix_pair (r r' : ZMod p) :
    transverseLine X r r' = fun t => X.F (projectiveCombination (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  induction t using OnePoint.rec with
  | infty => simp [transverseLine, affinePointValue, projectiveCombination, projectiveVector]
  | coe s =>
    simp only [transverseLine, affinePointValue, projectiveCombination, projectiveVector, OnePoint.elim_some, map_add, map_smul, embedVector_e,
      succEmbedding_apply]
    congr 1
    module
theorem sum_dist_pencil_line (y y' : M.F) (i) :
    ∑ t, dist (pencilLine2 X y i t) (pencilLine2 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty (fun t _ ht => ?_) (by simp)]
  · rfl
  · induction t using OnePoint.rec with
    | infty => exact absurd rfl ht
    | coe s => simp [pencilLine2]
end AdmissibleFamily
private theorem action_star_norm_eq (g : finitaryGL p) : projectiveStarNorm (fun s => a.toFiltration3 g (X.F (projectiveVector s))) = norm2 X.vectorStarAtInfinity :=
  fiber_norm_map (fun s => X.F (projectiveVector s)) (a.hom g) (a.size2 g Unit)
theorem line_norm_eq_of_group_action (g : finitaryGL p) :
    projectiveStarNorm (fun s => X.F (projectiveCombination (g.1 (e p 0)) (g.1 (e p 1)) s)) = norm2 X.vectorStarAtInfinity := by
  rw [← action_star_norm_eq X g]
  congr 1 with s
  rw [X.F_equivariant2 g _ (projective_vector_ne_zero s), projective_vector_eq_basis_combination, map_matrix_pair]
theorem transverse_line_norm (r r' : ZMod p) : projectiveStarNorm (transverseLine X r r') = norm2 X.vectorStarAtInfinity := by
  obtain ⟨g, hg0, hg1⟩ := exists_map_basis_pair_of_coords (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0)
    (i := 1) (k := 2) (by simp) (by simp) (by simp) (by simp)
  rw [transverse_line_eq_matrix_pair, ← hg0, ← hg1]
  exact line_norm_eq_of_group_action X g
private theorem incident_line_star_norm_eq (i : OnePoint (ZMod p)) :
    projectiveStarNorm (fun s => X.F (incidentLine (projectiveVector i) s)) = norm2 X.vectorStarAtInfinity := by
  obtain ⟨g, hg⟩ := exists_map_basis_zero_standard_line (p := p) i
  rw [← action_star_norm_eq X (reindexHom p succEmbedding g)]
  congr 1 with s
  rw [X.F_equivariant2 _ _ (projective_vector_ne_zero s), ← hg, ← shift_action_incident_line, incident_line_basis_zero]
private theorem pencil_plane_height_bound (j : ℕ) (c : CellDecomposition M) :
    ∑ i, projectiveStarNorm (pencilLine2 X (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z) i) ^ 2 + ∑ r, ∑ r', projectiveStarNorm (transverseLine X r r') ^ 2 -
        p * (norm2 (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z) ^ 2 + ∑ i, ∑ r, norm2 (affinePointValue X i r) ^ 2) ≤
      norm2 (projectiveStar (fun i => (primeFieldInterp (pencilLine2 X (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z) i)).gradedJetSpace j
        OnePoint.infty c) OnePoint.infty ⊞₂ (p : ℝ≥0) • ((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z') ^ 2 := by
  simp only [← norm_projective_sum, projective_sum_eq_support_limit]
  exact _root_.AuxiliaryTheory.PrimeCoordinates.importedPlaneHeightTheorem j c (affinePointValue X) OnePoint.infty
omit [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem small_quotient_mul : (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * (p + 1) = p := by
  push_cast
  field_simp
namespace VanishingWeights
variable {X} {j : ℕ} {c : CellDecomposition M} {η : ℝ} (h : VanishingWeights X j c η)
include h
theorem norm_directional_jet (i) : norm2 (vectorJet X j c (projectiveVector i)) = norm2 X.vectorStarAtInfinity := by
  rw [vectorJet, norm_graded_jet_space_eq_fiber_norm, incident_line_star_norm_eq]
theorem pencil_line_norm_lower_bound (i) : norm2 X.vectorStarAtInfinity - η ≤ projectiveStarNorm (pencilLine2 X (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, hγ⟩ := exists_pencil_reparametrization X
  have h1 := fiber_norm_le_add_sum_dist (pencilLine2 X (X.f 0) i) (pencilLine2 X (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z) i)
  rw [sum_dist_pencil_line, dist_comm, hγ i, projectiveStarNorm_gl_invariant (fun t => X.F (incidentLine (projectiveVector i) t)) γ,
    incident_line_star_norm_eq] at h1
  linarith [h.controlled_approx_of_same_point]
theorem dist_pencil_jet_le (i) :
    dist ((primeFieldInterp (pencilLine2 X (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z) i)).gradedJetSpace j OnePoint.infty c)
      (vectorJet X j c (projectiveVector i)) ≤ η := by
  obtain ⟨γ, hinf, hγ⟩ := exists_pencil_reparametrization X
  have e := graded_jet_space_change_coordinates (K := K) (fun t => X.F (incidentLine (projectiveVector i) t)) j c γ OnePoint.infty
  rw [projective_embedding_infty, hinf, projective_embedding_zero, ← hγ i] at e
  rw [vectorJet, ← e]
  refine (ProjectiveFiltration.dist_gradedJetSpace_le _ _ j _ c).trans ((dist_projective_sum_le _ _).trans ?_)
  exact (sum_dist_pencil_line X _ _ i).trans_le h.controlled_approx_of_same_point
theorem logHeight_le_bound :
    norm2 (projectiveStar (fun i => (primeFieldInterp (pencilLine2 X (((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z) i)).gradedJetSpace j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z') ≤
    projectiveStarNorm (fun s => vectorJet X j c (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set q := ((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  set G := fun i => (primeFieldInterp (pencilLine2 X (q • c.z) i)).gradedJetSpace j OnePoint.infty c
  have hTMulSucc : (t : ℝ) * (p + 1) = p := small_quotient_mul
  have hk := fiber_add_const_smul G (c.of_equiv2.symm.smul q)
    (fun s => Filtration2.IsOpposite.compatible_smul_pair c.of_equiv2.symm (ProjectiveFiltration.gradedJetSpace_cancels _ j _ c).symm q) t OnePoint.infty
  rw [show ((p : ℝ≥0) + 1) * t = p from mul_div_cancel₀ _ (by positivity)] at hk
  rw [← hk]
  have hd : ∀ s, dist (G s ⊞₂ t • (q • c.z')) (vectorJet X j c (projectiveVector s) ⊞₂ t • X.h 0) ≤
      η + t * η := fun s => by
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add (dist_pencil_jet_le h s) ?_)
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h.hApproxBound2 t.2
  have hsum := Finset.sum_le_sum (s := .univ) fun s _ => hd s
  rw [sum_const_prime_projective_line] at hsum
  have hle := fiber_norm_le_add_sum_dist (fun s => G s ⊞₂ t • (q • c.z'))
    fun s => vectorJet X j c (projectiveVector s) ⊞₂ t • X.h 0
  change projectiveStarNorm _ ≤ _
  nlinarith [h.nonneg2]
theorem shifted_jet_line_norm_le : projectiveStarNorm (fun s => vectorJet X j c (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * norm2 X.vectorStarAtInfinity + p * norm2 (X.f 0) := by
  have hs := Finset.sum_le_sum (s := .univ) fun s _ => by
    have hb := MetricCone.dist_box_eq_of_compatible (vectorJet X j c (projectiveVector s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [MetricCone.box_zero] at hb
    change norm2 _ ≤ norm2 _ + norm2 _ at hb
    rwa [norm_directional_jet h, MetricCone.normOf_smul, X.norm_H_eq (admissible_coordForm 0)] at hb
  rw [sum_const_prime_projective_line] at hs
  refine (fiber_norm_le_sum_norm _).trans (hs.trans (le_of_eq ?_))
  linear_combination (norm2 (X.f 0)) * small_quotient_mul (p := p)
theorem projectiveStarNormBound : (p ^ 2 + p + 1) * (X.doubleLowerThreshold - p * norm2 (X.f 0) ^ 2) ≤
    projectiveStarNorm (fun s => vectorJet X j c (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * norm2 X.vectorStarAtInfinity) + p * (2 * η * norm2 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * norm2 X.vectorStarAtInfinity + p * norm2 (X.f 0)) +
        ((2 * p + 1) * η) ^ 2) := by
  set z₀ := ((FrobeniusData.iterateFrobenius2 K p).Q j)⁻¹ • c.z
  have hBound := pencil_plane_height_bound X j c
  have hs := Finset.sum_le_sum (s := .univ) fun i _ => (by
    nlinarith [sq_nonneg (projectiveStarNorm (pencilLine2 X z₀ i) - norm2 X.vectorStarAtInfinity),
      mul_nonneg (MetricCone.normOf_nonneg X.vectorStarAtInfinity) (sub_nonneg.2 (pencil_line_norm_lower_bound h i))] :
    norm2 X.vectorStarAtInfinity ^ 2 - 2 * η * norm2 X.vectorStarAtInfinity ≤ projectiveStarNorm (pencilLine2 X z₀ i) ^ 2)
  have hz : norm2 z₀ ≤ norm2 (X.f 0) + η := by unfold norm2; linarith [dist_triangle z₀ (X.f 0) 0, h.controlled_approx_of_same_point]
  simp only [transverse_line_norm, norm_affine_point_value, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    card_prime_projective_line] at hBound hs
  have hz2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (MetricCone.normOf_nonneg _) hz 2) p.cast_nonneg
  have hN2 := pow_le_pow_left₀ (MetricCone.normOf_nonneg _) (logHeight_le_bound h) 2
  have hE := mul_le_mul_of_nonneg_left (shifted_jet_line_norm_le h)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p + 1) h.nonneg2)
  change _ * (norm2 X.vectorStarAtInfinity ^ 2 - _) ≤ _
  push_cast at hBound hs
  nlinarith
end VanishingWeights
end Analytic4
end AuxiliaryTheory.PrimeCoordinates
