/- Reading edition
Parametrizes pencil and transverse lines for X and, under InvariantJetApproximation X j
c η, uses plane-height counting and jet estimates to bound (p^2+p+1)*(X.vectorStarNormSq
- p*norm2 (X.f 0)^2) by squared shifted-jet star norm plus η errors.
-/

module

public import P.PrimeCoordinates.V.VanishingWeightsAndJetDefects
import P.PrimeCoordinates.P.PlaneFiltrationMomentCounting

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
namespace VectorJetEstimates
variable (X : EquivariantFiltrationPair a)

def affinePointValue (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (embedVector succEmbedding (projectiveVector i) + r • e p 0)
def pencilLine2 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F := t.elim y (affinePointValue X i)
def transverseLine (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (affinePointValue X OnePoint.infty r') fun s => affinePointValue X s (r + s * r')

section PencilAndTransverseLines
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem norm_affine_point_value (i r) : norm2 (affinePointValue X i r) = norm2 (X.f 0) := by
  refine X.norm_F_eq fun h => ?_
  cases i with
  | infty => simpa [projectiveVector] using congrArg (coordForm2 p 2) h
  | coe s => simpa [projectiveVector] using congrArg (coordForm2 p 1) h
theorem exists_pencil_reparametrization : ∃ γ : GL (Fin 2) (ZMod p), γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, pencilLine2 X (X.f 0) i = fun t => X.F (incidentLine (projectiveVector i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := exists_projective_inversion (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, pencilLine2, incidentLine]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, pencilLine2, incidentLine, affinePointValue]
    · rw [h₃ t ht, ← X.F_smul_invariant t _ ht]
      simp [pencilLine2, incidentLine, affinePointValue, smul_inv_smul₀ ht, add_comm]
theorem transverse_line_eq_projectiveCombination (r r' : ZMod p) :
    transverseLine X r r' = fun t => X.F (projectiveCombination (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [transverseLine, affinePointValue, projectiveCombination, projectiveVector]
  | coe t =>
    simp only [transverseLine, affinePointValue, projectiveCombination, projectiveVector, OnePoint.elim_some, map_add, _root_.map_smul, embedVector_e, succEmbedding_apply]
    congr 1
    module
theorem sum_dist_pencil_line (y y' : M.F) (i) : ∑ t, dist (pencilLine2 X y i t) (pencilLine2 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end PencilAndTransverseLines

theorem line_norm_eq_of_group_action (g : finitaryGL p) : projectiveStarNorm (fun s => X.F (projectiveCombination (g.1 (e p 0)) (g.1 (e p 1)) s)) = norm2 X.vectorStarAtInfinity := by
  rw [norm_at_infty_eq_family_norm, ← fiber_norm_map (fun s => X.F (projectiveVector s)) (a.hom g) (a.size2 g Unit)]
  refine congrArg projectiveStarNorm (funext fun s => ?_)
  rw [← map_projectiveCombination, ← projective_vector_eq_basis_combination, ← X.F_equivariant g _ (projectiveVector_ne_zero s), GroupAction2.toFiltration3]
theorem transverse_line_norm (r r' : ZMod p) : projectiveStarNorm (transverseLine X r r') = norm2 X.vectorStarAtInfinity := by
  obtain ⟨g, h₁, h₂⟩ := exists_map_basis_pair_of_coords (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [transverse_line_eq_projectiveCombination, ← h₁, ← h₂, line_norm_eq_of_group_action]

namespace InvariantJetApproximation
variable {X} {j : ℕ} {c : CellDecomposition M} {η : ℝ} (h : InvariantJetApproximation X j c η)
include h
theorem norm_directional_jet (i) : norm2 (vectorJet X j c (projectiveVector i)) = norm2 X.vectorStarAtInfinity := by
  obtain ⟨g, hg⟩ := exists_map_basis_zero_standard_line i
  rw [← hg, ← h.vectorJet_equivariant g (e_ne_zero2 0), GroupAction2.toFiltration3, norm_mapFiltration, vectorJet_basis_zero_norm]
theorem pencil_line_norm_lower_bound (i) : norm2 X.vectorStarAtInfinity - η ≤ projectiveStarNorm (pencilLine2 X (((FrobeniusData.ofCharP K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := exists_pencil_reparametrization X
  have hPencilLineComparison := fiber_norm_le_add_sum_dist (pencilLine2 X (X.f 0) i) (pencilLine2 X (((FrobeniusData.ofCharP K p).Q j)⁻¹ • c.z) i)
  rw [sum_dist_pencil_line, dist_comm, eq, projectiveStarNorm_gl_invariant fun s => X.F (incidentLine (projectiveVector i) s), ← norm_graded_jet_space_eq_fiber_norm _ j (0 : K) c,
    ← vectorJet, h.norm_directional_jet] at hPencilLineComparison
  linarith [h.approx_f_zero]
theorem dist_pencil_jet_le (i) : dist ((primeFieldInterp (pencilLine2 X (((FrobeniusData.ofCharP K p).Q j)⁻¹ • c.z) i)).gradedJetSpace j OnePoint.infty c)
    (vectorJet X j c (projectiveVector i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := exists_pencil_reparametrization X
  have fib : vectorJet X j c (projectiveVector i) = (primeFieldInterp (pencilLine2 X (X.f 0) i)).gradedJetSpace j OnePoint.infty c := by
    rw [eq, ← projective_embedding_infty (p := p), graded_jet_space_change_coordinates fun s => X.F (incidentLine (projectiveVector i) s), hγ, projective_embedding_zero, vectorJet]
  rw [fib]
  exact (ProjectiveFiltration.dist_gradedJetSpace_le ..).trans ((dist_projective_sum_le ..).trans ((sum_dist_pencil_line ..).trans_le h.approx_f_zero))
theorem norm_jet_sum_le_add_error : norm2 (projectiveStar (fun i => (primeFieldInterp (pencilLine2 X (((FrobeniusData.ofCharP K p).Q j)⁻¹ • c.z) i)).gradedJetSpace j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((FrobeniusData.ofCharP K p).Q j)⁻¹ • c.z') ≤
    projectiveStarNorm (fun s => vectorJet X j c (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set δ := ((FrobeniusData.ofCharP K p).Q j)⁻¹
  set t : ℝ≥0 := p / (p + 1)
  set H := fun i => (primeFieldInterp (pencilLine2 X (δ • c.z) i)).gradedJetSpace j OnePoint.infty c
  have ht : (p + 1) * t = p := mul_div_cancel₀ _ (by positivity)
  have ht' : ((p : ℝ) + 1) * t = p := by exact_mod_cast ht
  have of_equiv2 : Filtration2.IsOpposite (δ • c.z') (δ • c.z) := smul_box_eq_zero ((box_comm _ _).trans c.isOpposite) δ
  have hScaledFiltration (i) : Filtration2.CancelsOnSteps (δ • c.z') (δ • c.z) (H i) :=
    (of_equiv2.compatible_iff_inner_add_eq_zero _).2 (PairingSumZero.smul_left2 (PairingSumZero.symm ((c.isOpposite.compatible_iff_inner_add_eq_zero _).1 (ProjectiveFiltration.gradedJetSpace_cancels _ _ _ _))) δ)
  have hShiftedJetDist (i) : dist (H i ⊞₂ t • δ • c.z') (vectorJet X j c (projectiveVector i) ⊞₂ t • X.h 0) ≤ η + t * η := by
    refine (dist_box_le_add_dist ..).trans (add_le_add (h.dist_pencil_jet_le i) ?_)
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left h.approx_h_zero t.2
  have keep := fiber_add_const_smul H of_equiv2 hScaledFiltration t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← projectiveStarNorm]
  refine (fiber_norm_le_add_sum_dist _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => hShiftedJetDist i).trans_eq ?_))
  rw [sum_const_prime_projective_line, mul_add, ← mul_assoc, ht']; ring
theorem shifted_jet_line_norm_le : projectiveStarNorm (fun s => vectorJet X j c (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * norm2 X.vectorStarAtInfinity + p * norm2 (X.f 0) := by
  have label (s) : norm2 (vectorJet X j c (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
      norm2 X.vectorStarAtInfinity + p / (p + 1) * norm2 (X.f 0) := by
    have := dist_box_le_add_dist (vectorJet X j c (projectiveVector s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [box_zero, ← norm2, ← norm2, ← norm2, h.norm_directional_jet, normOf_smul, X.norm_H_eq (admissible_coordForm 0)] at this
    exact_mod_cast this
  refine (fiber_norm_le_sum_norm _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [sum_const_prime_projective_line]; field_simp
theorem projectiveStarNorm_lower_bound : (p ^ 2 + p + 1) * (X.vectorStarNormSq - p * norm2 (X.f 0) ^ 2) ≤
    projectiveStarNorm (fun s => vectorJet X j c (projectiveVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * norm2 X.vectorStarAtInfinity) + p * (2 * η * norm2 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * norm2 X.vectorStarAtInfinity + p * norm2 (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((FrobeniusData.ofCharP K p).Q j)⁻¹
  have count : ∑ i, norm2 (primeFieldInterp (pencilLine2 X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', norm2 (primeFieldInterp (transverseLine X r r')) ^ 2 -
      p * (norm2 (δ • c.z) ^ 2 + ∑ i, ∑ r, norm2 (affinePointValue X i r) ^ 2) ≤
      norm2 (projectiveStar (fun i => (primeFieldInterp (pencilLine2 X (δ • c.z) i)).gradedJetSpace j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := PrimeCoordinates.projectivePlane_line_norms_bound j c (affinePointValue X) OnePoint.infty
  have hη := h.nonneg2
  have hS := normOf_nonneg X.vectorStarAtInfinity
  have hf := normOf_nonneg (X.f 0)
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : norm2 X.vectorStarAtInfinity ^ 2 - 2 * η * norm2 X.vectorStarAtInfinity ≤ norm2 (primeFieldInterp (pencilLine2 X (δ • c.z) i)) ^ 2 := by
    have h₁ := h.pencil_line_norm_lower_bound i
    rw [← norm_projective_sum] at h₁
    nlinarith [normOf_nonneg (primeFieldInterp (pencilLine2 X (δ • c.z) i)), sq_nonneg (norm2 X.vectorStarAtInfinity - norm2 (primeFieldInterp (pencilLine2 X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : norm2 (δ • c.z) ^ 2 ≤ (norm2 (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ (normOf_nonneg _) ?_ 2
    unfold norm2
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.approx_f_zero]
  have upper := pow_le_pow_left₀ (normOf_nonneg _) h.norm_jet_sum_le_add_error 2
  have bound := mul_le_mul_of_nonneg_left h.shifted_jet_line_norm_le (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [norm_projective_sum (transverseLine X _ _), transverse_line_norm, norm_affine_point_value, sum_const_prime_projective_line] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [vectorStarNormSq]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end InvariantJetApproximation

end VectorJetEstimates
end AuxiliaryTheory.PrimeCoordinates
