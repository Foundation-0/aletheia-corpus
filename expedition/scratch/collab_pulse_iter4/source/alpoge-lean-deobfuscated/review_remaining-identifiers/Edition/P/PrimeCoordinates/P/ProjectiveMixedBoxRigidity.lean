/- Reading edition
Proves finitaryGL p triple transitivity, Compatible3 box and Gram identities,
single-triple mixed box equality from a Gram bound, and MixedBoxConstant.dual.
-/

module

public import P.PrimeCoordinates.P.ProjectiveCoordinateMetricIdentities
public import P.Auxiliary.O.OrthogonalBoxCancellation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveComparison
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X Y Z : EquivariantFiltrationPair a}

theorem projective_zero_ne_infty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := OnePoint.coe_injective.ne zero_ne_one
theorem projective_infty_ne_one : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := OnePoint.infty_ne_coe _
theorem standard_line_zero : projectiveVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by
  change e p 0 + (0 : ZMod p) • e p 1 = _
  rw [_root_.zero_smul, add_zero]
theorem projectiveVector_one : projectiveVector ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by
  change e p 0 + (1 : ZMod p) • e p 1 = _
  rw [_root_.one_smul]
theorem projectiveForm_one2 : projectiveForm2 ((1 : ZMod p) : OnePoint (ZMod p)) = coordForm2 p 0 - coordForm2 p 1 := by
  change (1 : ZMod p) • coordForm2 p 0 - coordForm2 p 1 = _
  rw [_root_.one_smul]
theorem H_projectiveForm_zero (X : EquivariantFiltrationPair a) : X.H (projectiveForm2 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  change X.H ((0 : ZMod p) • coordForm2 p 0 - coordForm2 p 1) = _
  rw [_root_.zero_smul, zero_sub, ← neg_one_smul (ZMod p), X.H_smul_invariant _ _ (neg_ne_zero.2 one_ne_zero)]

theorem exists_gl_map_projective_triple {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : finitaryGL p, ∀ X : EquivariantFiltrationPair a,
      a.toFiltration3 g (X.projectiveHalfBoxSum s) = X.projectiveHalfBoxSum s' ∧ a.toFiltration3 g (X.projectiveHalfBoxSum t) = X.projectiveHalfBoxSum t' ∧ a.toFiltration3 g (X.projectiveHalfBoxSum u) = X.projectiveHalfBoxSum u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, h⟩ := finitaryGL.exists_lift_projective_triple h₁ h₂ h₃ h₁' h₂' h₃'
  have move : ∀ (X : EquivariantFiltrationPair a) c, a.toFiltration3 g (X.projectiveHalfBoxSum c) = X.projectiveHalfBoxSum (π c) := fun X c => by
    obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h c
    rw [action_coordinate_formula, e, e', X.F_smul_invariant r _ hr, X.H_smul_invariant r' _ hr', projectiveHalfBoxSum]
  exact ⟨g, fun X => by simp only [move, hs, ht, hu, and_self]⟩
theorem toFiltration3_box (g : finitaryGL p) (x y : M.F) : a.toFiltration3 g (x ⊞₂ y) = a.toFiltration3 g x ⊞₂ a.toFiltration3 g y := isoTransfer_add _ _ x y
theorem gram_to_filtration_action (g : finitaryGL p) (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y := gram_mapFiltration _ _ x y

theorem gram_distinct_coordinates (h : Compatible3 X Y) {s t} (hst : s ≠ t) : pairing2 (X.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum t) = -pairing4 X Y / 2 := by
  classical
  rw [h.gram_projective_midpoints, ite_eq_right hst]
theorem orthogonal_of_distinct_coordinates (h : Compatible3 X Y) {s t} (hst : s ≠ t) : PairingSumZero (Y.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum t) (X.projectiveHalfBoxSum s) :=
  (Y.opposite_projective_midpoints hst).cancelsOnSteps_iff_innerCancels.1 (h.cancels_projective_midpoints hst).1
theorem orthogonal_projective_pair_right (h : Compatible3 X Y) {s t} (hst : s ≠ t) : PairingSumZero (Y.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum t) (X.projectiveHalfBoxSum t) :=
  (Y.opposite_projective_midpoints hst).cancelsOnSteps_iff_innerCancels.1 (h.cancels_projective_midpoints hst).2
theorem box_projective_pair_cancel (h : Compatible3 Z X) {s t} (hst : s ≠ t) : Z.projectiveHalfBoxSum s ⊞₂ X.projectiveHalfBoxSum t ⊞₂ X.projectiveHalfBoxSum s = Z.projectiveHalfBoxSum s :=
  PairingSumZero.box_add_cancel_of_orthogonal (X.opposite_projective_midpoints hst.symm) (orthogonal_of_distinct_coordinates h hst).symm
theorem gram_mixed_box_eq_pairing_sub (h : Compatible3 Z X) {s t} (hst : s ≠ t) :
    pairing2 (Z.projectiveHalfBoxSum s ⊞₂ X.projectiveHalfBoxSum t) (X.projectiveHalfBoxSum s) = (pairing4 Z X - pairing4 X X) / 2 := by
  rw [inner_comm, PairingSumZero.inner_box_right_of_pairingSumZero (X.opposite_projective_midpoints hst.symm) (orthogonal_of_distinct_coordinates h hst).symm (orthogonal_of_distinct_coordinates X.compatible_refl hst).symm,
    gram_distinct_coordinates X.compatible_refl hst, inner_comm, h.gram_coordinate_same]
  ring

def MixedBoxConstant (Z X : EquivariantFiltrationPair a) : Prop := ∀ s t u, s ≠ t → s ≠ u → Z.projectiveHalfBoxSum s ⊞₂ X.projectiveHalfBoxSum t = Z.projectiveHalfBoxSum s ⊞₂ X.projectiveHalfBoxSum u

theorem mixed_box_eq_of_neg_gram_le (h : Compatible3 Z X) {s t u} (hst : s ≠ t) (hsu : s ≠ u)
    (hN : -pairing2 (X.projectiveHalfBoxSum u) (Z.projectiveHalfBoxSum s ⊞₂ X.projectiveHalfBoxSum t) ≤ (pairing4 Z X - pairing4 X X) / 2) :
    Z.projectiveHalfBoxSum s ⊞₂ X.projectiveHalfBoxSum t = Z.projectiveHalfBoxSum s ⊞₂ X.projectiveHalfBoxSum u := by
  have hX := X.opposite_projective_midpoints hsu
  refine hX.box_right_cancel ((hX.compatible_iff_inner_add_eq_zero _).2 (le_antisymm (hX.inner_add_inner_nonpos _) ?_))
    (hX.compatible_box (h.cancels_projective_midpoints hsu).1 hX.compatible_right) ?_
  · rw [gram_mixed_box_eq_pairing_sub h hst, inner_comm]
    linarith
  · rw [box_projective_pair_cancel h hst, box_projective_pair_cancel h hsu]

theorem MixedBoxConstant.dual (h : MixedBoxConstant Z X) : MixedBoxConstant Z.dual X.dual := by
  obtain ⟨γ, hγ⟩ := exists_gl_dual_coordinates (K := K) (p := p)
  intro s t u hst hsu
  simp only [hγ]
  exact h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne hsu)

end AuxiliaryTheory.PrimeCoordinates.ProjectiveComparison
