/- Reading edition
Uses transitivity and isometric group actions to show that coordinate distances and norms
are independent of the projective point and derives compatible Gram identities.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

theorem card_prime_projective_line : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem exists_two_other_projective_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out : p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, card_prime_projective_line]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
theorem GroupAction2.dist_to_filtration {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (x y : M.F) :
    dist (a.toFiltration3 g x) (a.toFiltration3 g y) = dist x y := (isometry_mapFiltration _ _).dist_eq x y

namespace EquivariantFiltrationPair
variable {X Y : EquivariantFiltrationPair a}
theorem action_coordinate_formula (X : EquivariantFiltrationPair a) (g : finitaryGL p) (s) :
    a.toFiltration3 g (X.projectiveHalfBoxSum s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (projectiveVector s)) ⊞₂ X.H (dualAction g (projectiveForm2 s))) := by
  rw [← X.F_equivariant g _ (projectiveVector_ne_zero s), ← X.G_equivariant g _ (admissible_projectiveForm s), projectiveHalfBoxSum, GroupAction2.toFiltration3, isoTransfer_smul, isoTransfer_add]
  rfl
theorem exists_action_map_coordinate (s s' : OnePoint (ZMod p)) :
    ∃ g : finitaryGL p, ∀ X : EquivariantFiltrationPair a, a.toFiltration3 g (X.projectiveHalfBoxSum s) = X.projectiveHalfBoxSum s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other_projective_points s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other_projective_points s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := finitaryGL.exists_lift_projective_triple h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [action_coordinate_formula, e, e', X.F_smul_invariant r _ hr, X.H_smul_invariant r' _ hr', hs, projectiveHalfBoxSum]⟩
theorem dist_coordinate_eq (X Y : EquivariantFiltrationPair a) (s s') : dist (X.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum s) = dist (X.projectiveHalfBoxSum s') (Y.projectiveHalfBoxSum s') := by
  obtain ⟨g, h⟩ := exists_action_map_coordinate (a := a) s s'
  rw [← h, ← h, GroupAction2.dist_to_filtration]
theorem norm_coordinate_sq_eq_half (X : EquivariantFiltrationPair a) (s) : norm2 (X.projectiveHalfBoxSum s) ^ 2 = norm2 (X.f 0) ^ 2 / 2 := by
  classical
  rw [← inner_self, X.compatible_refl.gram_projective_midpoints, ite_eq_left rfl, pairing4, inner_self]
theorem norm_coordinate_eq (X : EquivariantFiltrationPair a) (s s') : norm2 (X.projectiveHalfBoxSum s) = norm2 (X.projectiveHalfBoxSum s') :=
  (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by rw [norm_coordinate_sq_eq_half, norm_coordinate_sq_eq_half])
theorem Compatible3.gram_coordinate_same (h : Compatible3 X Y) (s) : pairing2 (X.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum s) = pairing4 X Y / 2 := by
  classical
  rw [h.gram_projective_midpoints, ite_eq_left rfl]
theorem Compatible3.gram_coordinate_eq_zero (h : Compatible3 X Y) (h0 : pairing4 X Y = 0) (s t) : pairing2 (X.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum t) = 0 := by
  classical
  rw [h.gram_projective_midpoints, h0]
  simp
theorem norm_V_sq (X : EquivariantFiltrationPair a) : norm2 X.V ^ 2 = 2 * norm2 (X.f 0) ^ 2 := by
  rw [V, normOf_box_sq, X.inner_zero_left3, X.norm_F_eq (e_ne_zero2 1)]
  ring
theorem gram_coordinate_half_V_eq_zero (X : EquivariantFiltrationPair a) (s) : pairing2 (X.projectiveHalfBoxSum s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := normOf_box_sq (X.projectiveHalfBoxSum s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.midpoint_box_half_plane s).1, X.norm_F_eq (projectiveVector_ne_zero s), norm_coordinate_sq_eq_half, normOf_smul, mul_pow, norm_V_sq] at h
  push_cast at h
  linarith
theorem dist_coordinate_le_average (X Y : EquivariantFiltrationPair a) (s) :
    dist (X.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e : (swapCoords p 0 1).1 (e p 0) = e p 1 := by simp [swapCoords]
    rw [f, f, ← e, ← X.F_equivariant _ _ (e_ne_zero2 0), ← Y.F_equivariant _ _ (e_ne_zero2 0), GroupAction2.dist_to_filtration]
  have h₂ := dist_box_le_add_dist (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [dist_coordinate_eq X Y s OnePoint.infty, projectiveHalfBoxSum, projectiveHalfBoxSum, MetricCone.dist_smul_smul]
  change _ * dist (X.f 1 ⊞₂ X.h 0) (Y.f 1 ⊞₂ Y.h 0) ≤ _
  push_cast
  linarith
theorem exists_action_reindex_coords (ι : ℕ ↪ ℕ) : ∃ g : finitaryGL p, ∀ (X : EquivariantFiltrationPair a) s, (X.reindex ι).projectiveHalfBoxSum s = a.toFiltration3 g (X.projectiveHalfBoxSum s) := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_map_dual_frame (p := p) (n := 2) (fun i => e p (ι i)) (fun i => coordForm2 p (ι i))
    (fun i => admissible_coordForm _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have hgEq : ∀ s, g.1 (projectiveVector s) = embedVector ι (projectiveVector s) := by
    rintro (_ | s)
    · exact h₁.1.trans (embedVector_e ι 1).symm
    · change g.1 (e p 0 + s • e p 1) = embedVector ι (e p 0 + s • e p 1)
      rw [map_add, map_add, _root_.map_smul, _root_.map_smul, h₀.1, h₁.1, embedVector_e, embedVector_e]
  have hφ : ∀ s, dualAction g (projectiveForm2 s) = embedForm ι (projectiveForm2 s) := by
    rintro (_ | s)
    · exact h₀.2.trans (embedForm_coordForm ι 0).symm
    · change dualAction g (s • coordForm2 p 0 - coordForm2 p 1) = embedForm ι (s • coordForm2 p 0 - coordForm2 p 1)
      rw [← embedForm_coordForm] at h₀ h₁
      rw [dualAction, embedForm, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [action_coordinate_formula, hgEq, hφ]; rfl⟩
end EquivariantFiltrationPair

end AuxiliaryTheory.PrimeCoordinates
