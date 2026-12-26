/- Reading edition
Constructs finitary linear transformations and projective reparametrizations, then derives
cancellation, orthogonality and Gram identities for filtrations along the standard
projective line.
-/

module

public import P.PrimeCoordinates.P.PrimeFieldPencilPoints

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
namespace VectorJetEstimates

def projectiveCombination (u w : CoordSpace p) (s : OnePoint (ZMod p)) : CoordSpace p := s.elim w fun t => u + t • w
theorem incident_line_eq_projectiveCombination (v : CoordSpace p) : incidentLine v = projectiveCombination (e p 0) (embedVector succEmbedding v) := funext fun s => by cases s <;> rfl
theorem projective_vector_eq_basis_combination : projectiveVector = projectiveCombination (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
theorem incident_line_basis_zero : incidentLine (e p 0) = projectiveVector := by rw [incident_line_eq_projectiveCombination, projective_vector_eq_basis_combination, embedVector_e, succEmbedding_apply]
theorem standard_line_zero : projectiveVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [projectiveVector]
theorem map_projectiveCombination (g : finitaryGL p) (u w : CoordSpace p) (s) : g.1 (projectiveCombination u w s) = projectiveCombination (g.1 u) (g.1 w) s := by
  cases s <;> simp [projectiveCombination]
theorem shifted_vector_coord_zero (v : CoordSpace p) : coordForm2 p 0 (embedVector succEmbedding v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
theorem incident_line_ne_zero {v : CoordSpace p} (hvNeZero : v ≠ 0) (s) : incidentLine v s ≠ 0 := by
  cases s with
  | infty => exact fun h => hvNeZero (map_injective2 succEmbedding (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [incidentLine, shifted_vector_coord_zero] using congrArg (coordForm2 p 0) h
theorem exists_map_basis_zero_of_coord_one {u : CoordSpace p} {i : ℕ} (h : coordForm2 p i u = 1) : ∃ g : finitaryGL p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_map_dual_frame ![u] ![coordForm2 p i] (by simp [admissible_coordForm]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
theorem exists_map_basis_zero_standard_line (s : OnePoint (ZMod p)) : ∃ g : finitaryGL p, g.1 (e p 0) = projectiveVector s := by
  cases s with
  | infty => exact exists_map_basis_zero_of_coord_one (i := 1) (by simp [projectiveVector])
  | coe s => exact exists_map_basis_zero_of_coord_one (i := 0) (by simp [projectiveVector])
theorem exists_map_basis_pair_of_coords {u w : CoordSpace p} {i k : ℕ} (h₁ : coordForm2 p i u = 1) (h₂ : coordForm2 p i w = 0) (h₃ : coordForm2 p k u = 0)
    (h₄ : coordForm2 p k w = 1) : ∃ g : finitaryGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_map_dual_frame ![u, w] ![coordForm2 p i, coordForm2 p k] (by simp [admissible_coordForm])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
theorem shift_action_incident_line (g : finitaryGL p) (v : CoordSpace p) (s) : (reindexHom p succEmbedding g).1 (incidentLine v s) = incidentLine (g.1 v) s := by
  rw [incident_line_eq_projectiveCombination, incident_line_eq_projectiveCombination, map_projectiveCombination, reindexHom_embedVector, reindexHom_e_of_notMem_range succEmbedding g (by simp)]

theorem exists_two_other_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s + 1 : ZMod p), by simp⟩
theorem exists_projective_scaling {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
theorem exists_projective_inversion : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
theorem exists_reparam_standard_line_from_zero (s : OnePoint (ZMod p)) : ∃ (g : finitaryGL p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : EquivariantFiltrationPair a) c, a.toFiltration3 g (Y.F (projectiveVector c)) = Y.F (projectiveVector (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_points ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other_points s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := finitaryGL.exists_lift_projective_triple h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.F_equivariant g _ (projectiveVector_ne_zero c), eq, Y.F_smul_invariant r _ hr, hπ]

variable (X : EquivariantFiltrationPair a)
theorem shift_action_f_zero (g : finitaryGL p) : a.toFiltration3 (reindexHom p succEmbedding g) (X.f 0) = X.f 0 := by
  rw [f, X.F_equivariant _ _ (e_ne_zero2 0), reindexHom_e_of_notMem_range succEmbedding g (by simp)]
theorem shift_action_h_zero (g : finitaryGL p) : a.toFiltration3 (reindexHom p succEmbedding g) (X.h 0) = X.h 0 :=
  (X.G_equivariant _ _ (admissible_coordForm 0)).trans (congrArg X.H (reindexHom_fix_coordForm_off_range succEmbedding g (by simp)))
theorem swap_action_f (i k n : ℕ) : a.toFiltration3 (swapCoords p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.F_equivariant _ _ (e_ne_zero2 n), swapCoords, ofFinitaryPerm_e]
theorem swap_action_h (i k n : ℕ) : a.toFiltration3 (swapCoords p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.G_equivariant _ _ (admissible_coordForm n)).trans (congrArg X.H (dualAction_ofFinitaryPerm_coordForm _ _ n))
theorem incident_line_smul_reparam {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : CoordSpace p) (s) :
    X.F (incidentLine (r • v) s) = X.F (incidentLine v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, incidentLine, _root_.map_smul, X.F_smul_invariant r _ hr]
  | coe s => simp only [h₂, incidentLine, _root_.map_smul, _root_.smul_smul, mul_comm]
theorem swap_dual_line_neg_reparam {γ : GL (Fin 2) (ZMod p)} (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.toFiltration3 (swapCoords p 0 1) (X.dual.projectiveHalfBoxSum s) = X.projectiveHalfBoxSum (γ • s) := by
  have form := admissible_vectorToForm (projectiveVector_ne_zero s)
  have vec := formToVector_ne_zero (admissible_projectiveForm s)
  rw [projectiveHalfBoxSum, projectiveHalfBoxSum, dual_F, dual_H X (admissible_projectiveForm s), GroupAction2.toFiltration3, isoTransfer_smul, isoTransfer_add, box_comm]
  change _ • (a.toFiltration3 _ _ ⊞₂ a.toFiltration3 _ _) = _
  rw [X.F_equivariant _ _ vec, X.G_equivariant _ _ form]
  have he (n) : (swapCoords p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := ofFinitaryPerm_e _ _ n
  have hs (n) : coordForm2 p n ∘ₗ (swapCoords p 0 1).1.symm.toLinearMap = coordForm2 p (Equiv.swap 0 1 n) := dualAction_ofFinitaryPerm_coordForm _ _ n
  cases s with
  | infty => simp [h₁, projectiveVector, projectiveForm2, he, hs]
  | coe s =>
    have ne : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (coordForm2 p 1) h
    have vec : formToVector (projectiveForm2 (s : OnePoint (ZMod p))) = s • e p 0 + (-1 : ZMod p) • e p 1 := by
      rw [← formToVector_vectorToForm ne, vectorToForm_add, vectorToForm_smul, vectorToForm_smul, vectorToForm_e, vectorToForm_e, neg_one_smul,
        ← sub_eq_add_neg]
      rfl
    have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.F_smul_invariant (-1) (projectiveVector _) neg, ← X.H_smul_invariant (-1) (projectiveForm2 _) neg]
    simp [projectiveVector, projectiveForm2, he, hs, vectorToForm_add, vectorToForm_smul, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]

theorem compatible_zero_f (i : ℕ) : X.cancelsAt 0 (X.f i) := by
  refine X.compatible_refl.cancelsOnSteps_F (admissible_coordForm 0) (by simp) (e_ne_zero2 i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem compatible_zero_h (i : ℕ) : X.cancelsAt 0 (X.h i) := by
  refine X.compatible_refl.cancelsOnSteps_H (admissible_coordForm 0) (by simp) (admissible_coordForm i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem orthogonal_zero_pair_f (i : ℕ) : PairingSumZero (X.f 0) (X.h 0) (X.f i) := (X.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 (compatible_zero_f X i)
theorem orthogonal_zero_pair_h (i : ℕ) : PairingSumZero (X.f 0) (X.h 0) (X.h i) := (X.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 (compatible_zero_h X i)
theorem compatible_zero_vector_sum : X.cancelsAt 0 X.V := (X.isOpposite_base.compatible_iff_inner_add_eq_zero _).2 (PairingSumZero.box X.isOpposite_base (orthogonal_zero_pair_f X 0) (orthogonal_zero_pair_f X 1))
theorem compatible_zero_dual_sum : X.cancelsAt 0 X.V' := (X.isOpposite_base.compatible_iff_inner_add_eq_zero _).2 (PairingSumZero.box X.isOpposite_base (orthogonal_zero_pair_h X 0) (orthogonal_zero_pair_h X 1))
theorem cancels_on_steps_standard_line (s) : Filtration2.CancelsOnSteps X.V X.V' (X.F (projectiveVector s)) := (X.compatible_refl.cancels_plane_projective_values s).2.1
theorem orthogonal_sum_pair_f_zero : PairingSumZero X.V X.V' (X.f 0) := by
  have := cancels_on_steps_standard_line X (0 : ZMod p)
  rw [standard_line_zero] at this
  exact (X.opposite_V.compatible_iff_inner_add_eq_zero _).1 this
theorem orthogonal_sum_pair_h_zero : PairingSumZero X.V X.V' (X.h 0) := (X.opposite_V.compatible_iff_inner_add_eq_zero _).1 (X.compatible_refl.cancels_plane_projective_values OnePoint.infty).2.2
theorem f_one_eq_h_zero_box_vector_sum : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [box_comm, V, box_comm (X.f 0), PairingSumZero.box_add_cancel_of_orthogonal X.isOpposite_base (orthogonal_zero_pair_f X 1)]
theorem h_one_eq_f_zero_box_dual_sum : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [box_comm, V', box_comm (X.h 0), PairingSumZero.box_add_cancel_of_orthogonal ((box_comm _ _).trans X.isOpposite_base) (orthogonal_zero_pair_h X 1).symm]
theorem gram_vector_sum_line_eq_zero (s) : pairing2 X.V (X.projectiveHalfBoxSum s) = 0 := by
  have par (s) : PairingSumZero X.V X.V' (X.projectiveHalfBoxSum s) := (X.opposite_V.compatible_iff_inner_add_eq_zero _).1 (X.compatible_refl.cancels_plane_projective_values s).1
  have pair {s t} (h : s ≠ t) : pairing2 X.V (X.projectiveHalfBoxSum s) + pairing2 X.V (X.projectiveHalfBoxSum t) = 0 := by
    rw [← PairingSumZero.inner_box_of_compatible X.opposite_V (par s) (par t), show X.projectiveHalfBoxSum s ⊞₂ X.projectiveHalfBoxSum t = 0 from X.opposite_projective_midpoints h, inner_zero_right2]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_points s
  linarith [pair h₁, pair h₂, pair h₃]
theorem gram_standard_line_vector_sum (s) : pairing2 (X.F (projectiveVector s)) X.V = norm2 (X.f 0) ^ 2 := by
  have par : PairingSumZero X.V X.V' (X.projectiveHalfBoxSum s) := (X.opposite_V.compatible_iff_inner_add_eq_zero _).1 (X.compatible_refl.cancels_plane_projective_values s).1
  have hNormSq6 : norm2 X.V ^ 2 = 2 * norm2 (X.f 0) ^ 2 := by
    rw [V, normOf_box_sq, X.inner_zero_left3, X.norm_F_eq (e_ne_zero2 1)]; ring
  rw [← (X.midpoint_box_half_plane s).1, inner_comm, PairingSumZero.inner_box_of_compatible X.opposite_V par ((compatible_self_of_box_eq_zero X.opposite_V).smul _), gram_vector_sum_line_eq_zero,
    inner_smul_right2, inner_self, hNormSq6]
  push_cast; ring
theorem gram_standard_line_f_two_eq_zero (s) : pairing2 (X.F (projectiveVector s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩ : ∃ g : finitaryGL p, g.1 (e p 0) = projectiveVector s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact exists_map_basis_pair_of_coords (i := 1) (k := 2) (by simp [projectiveVector]) (by simp) (by simp [projectiveVector]) (by simp)
    | coe s => exact exists_map_basis_pair_of_coords (i := 0) (k := 2) (by simp [projectiveVector]) (by simp) (by simp [projectiveVector]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.F_equivariant _ _ (e_ne_zero2 0), ← X.F_equivariant _ _ (e_ne_zero2 1), GroupAction2.toFiltration3, GroupAction2.toFiltration3, gram_mapFiltration, X.inner_zero_left3]
theorem gram_standard_line_h_two_eq_zero (s) : pairing2 (X.F (projectiveVector s)) (X.h 2) = 0 := by
  classical
  rw [h, X.compatible_refl.gram_F_H_of_ne_zero (admissible_coordForm 2) (projectiveVector_ne_zero s), ite_eq_left (by cases s <;> simp [projectiveVector])]

end VectorJetEstimates
end AuxiliaryTheory.PrimeCoordinates
