/- Reading edition
From MixedBoxConstant Z X and Compatible3 Z X, proves Z.F d ⊞₂ X.H φ is independent
of admissible φ (φ d ≠ 0), builds a VectorFiltrationSystem, and deduces Le X Z.
-/

module

public import P.PrimeCoordinates.P.ProjectiveMixedBoxRigidity
import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveComparison
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X Y Z : EquivariantFiltrationPair a}

theorem orthogonal_half_pair_projective (h : Compatible3 Z X) (s) : PairingSumZero ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.projectiveHalfBoxSum s) :=
  (X.opposite_V.cancelsOnSteps_iff_innerCancels.1 (h.cancels_plane_projective_values s).1).smul_left2 _
theorem orthogonal_half_pair_halves (h : Compatible3 Z X) : PairingSumZero ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    PairingSumZero ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.cancels_plane_projective_values (0 : ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.cancels_plane_projective_values OnePoint.infty
  rw [standard_line_zero] at f₀
  rw [H_projectiveForm_zero] at h₁
  exact ⟨((X.opposite_V.cancelsOnSteps_iff_innerCancels.1 (X.opposite_V.compatible_box f₀ f₁)).smul_left2 _).smul _,
    ((X.opposite_V.cancelsOnSteps_iff_innerCancels.1 (X.opposite_V.compatible_box h₀ h₁)).smul_left2 _).smul _⟩

def mixedHalfSum (Z X : EquivariantFiltrationPair a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem box_F_H_eq_projective_box_mixed (h : Compatible3 Z X) (s t) :
    Z.F (projectiveVector s) ⊞₂ X.H (projectiveForm2 t) = (Z.projectiveHalfBoxSum s ⊞₂ X.projectiveHalfBoxSum t) ⊞₂ mixedHalfSum Z X := by
  rw [← (Z.midpoint_box_half_plane s).1, ← (X.midpoint_box_half_plane t).2]
  exact PairingSumZero.box_box_comm2 (Z.opposite_V.smul _) (X.opposite_V.smul _).symm (orthogonal_half_pair_projective Z.compatible_refl s) (orthogonal_half_pair_projective h.symm t)
    (orthogonal_half_pair_projective h s).symm (orthogonal_half_pair_projective X.compatible_refl t).symm (orthogonal_half_pair_halves h).1.symm

theorem box_swapped_pairs_eq_double_mixed (h : Compatible3 Z X) {s t} (hst : s ≠ t) :
    (Z.F (projectiveVector s) ⊞₂ X.H (projectiveForm2 t)) ⊞₂ (Z.F (projectiveVector t) ⊞₂ X.H (projectiveForm2 s)) = mixedHalfSum Z X ⊞₂ mixedHalfSum Z X := by
  obtain ⟨hOppHalf, par⟩ := box_opposite_pairs_compatible (X.opposite_V.smul (1 / 2)).symm (Z.opposite_V.smul (1 / 2)) (orthogonal_half_pair_halves h).1.symm
    (orthogonal_half_pair_halves h).2.symm
  have hPairProj := fun s t => PairingSumZero.box hOppHalf (par _ (orthogonal_half_pair_projective h s).symm (orthogonal_half_pair_projective Z.compatible_refl s))
    (par _ (orthogonal_half_pair_projective X.compatible_refl t).symm (orthogonal_half_pair_projective h.symm t))
  have zero := (box_opposite_pairs_compatible (X.opposite_projective_midpoints hst.symm) (Z.opposite_projective_midpoints hst) (orthogonal_of_distinct_coordinates h hst).symm (orthogonal_of_distinct_coordinates h hst.symm)).1
  rw [box_F_H_eq_projective_box_mixed h, box_F_H_eq_projective_box_mixed h, mixedHalfSum,
    PairingSumZero.box_box_comm2 hOppHalf hOppHalf (hPairProj s t) (hPairProj t s) (hPairProj s t) (hPairProj t s) (compatible_self_of_box_eq_zero hOppHalf), zero, zero_box]

theorem MixedBoxConstant.box_F_H_projective_eq (hf : MixedBoxConstant Z X) (h : Compatible3 Z X) {s t u} (hst : s ≠ t) (hsu : s ≠ u) :
    Z.F (projectiveVector s) ⊞₂ X.H (projectiveForm2 t) = Z.F (projectiveVector s) ⊞₂ X.H (projectiveForm2 u) := by
  rw [box_F_H_eq_projective_box_mixed h, box_F_H_eq_projective_box_mixed h, hf s t u hst hsu]

theorem exists_gl_vector_two_forms {d : CoordSpace p} {φ φ' : CoordDual p} (hφ : IsAdmissibleForm p φ) (hφ' : IsAdmissibleForm p φ') (hd : φ d = 1)
    (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : finitaryGL p, g.1 (e p 0) = d ∧ dualAction g (coordForm2 p 0) = φ ∧ dualAction g (coordForm2 p 0 - coordForm2 p 1) = φ' := by
  have hψ : IsAdmissibleForm p (φ - φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, hvEq⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := finitaryGL.exists_map_dual_frame ![d, v - φ v • d] ![φ, φ - φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using hvEq)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [dualAction, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')

theorem MixedBoxConstant.box_F_H_eq (hf : MixedBoxConstant Z X) (h : Compatible3 Z X) {d : CoordSpace p} {φ φ' : CoordDual p} (hφ : IsAdmissibleForm p φ)
    (hφ' : IsAdmissibleForm p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) : Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.H_smul_invariant _ φ (inv_ne_zero hd), ← X.H_smul_invariant _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_gl_vector_two_forms (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.toFiltration3 g) (hf.box_F_H_projective_eq h projective_zero_ne_infty zero_ne_one')
  rw [toFiltration3_box, toFiltration3_box, Z.F_equivariant g _ (projectiveVector_ne_zero _), X.G_equivariant g _ (admissible_projectiveForm _), X.G_equivariant g _ (admissible_projectiveForm _),
    standard_line_zero, projectiveForm_one2, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)

def chosenNonvanishingForm (d : CoordSpace p) : CoordDual p := Classical.epsilon fun φ => IsAdmissibleForm p φ ∧ φ d ≠ 0
theorem chosenNonvanishingForm_spec {d : CoordSpace p} (hd : d ≠ 0) : IsAdmissibleForm p (chosenNonvanishingForm d) ∧ chosenNonvanishingForm d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := exists_admissible_dual_forms ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => IsAdmissibleForm p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
def mixedVectorFiltration (Z X : EquivariantFiltrationPair a) (d : CoordSpace p) : M.F := Z.F d ⊞₂ X.H (chosenNonvanishingForm d)

section VectorFiltrationSystem
variable (hf : MixedBoxConstant Z X) (h : Compatible3 Z X)
include hf h
theorem MixedBoxConstant.mixedVectorFiltration_eq_box {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) :
    mixedVectorFiltration Z X d = Z.F d ⊞₂ X.H φ := by
  have hd' := chosenNonvanishingForm_spec (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.box_F_H_eq h hd'.1 hφ hd'.2 hd
theorem MixedBoxConstant.mixedVectorFiltration_basis (i : ℕ) : mixedVectorFiltration Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.mixedVectorFiltration_eq_box h (admissible_coordForm i) (by simp)
theorem MixedBoxConstant.mixedVectorFiltration_equivariant (g : finitaryGL p) (d) (hd : d ≠ 0) : a.toFiltration3 g (mixedVectorFiltration Z X d) = mixedVectorFiltration Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := chosenNonvanishingForm_spec hd
  rw [hf.mixedVectorFiltration_eq_box h (d := g.1 d) (hφ.dualAction g) (by simpa using h₁), mixedVectorFiltration, toFiltration3_box, Z.F_equivariant g d hd, X.G_equivariant g _ hφ]
theorem MixedBoxConstant.mixedVectorFiltration_smul (c : ZMod p) (d) (hc : c ≠ 0) : mixedVectorFiltration Z X (c • d) = mixedVectorFiltration Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [_root_.smul_zero]
  obtain ⟨hφ, h₁⟩ := chosenNonvanishingForm_spec hd
  rw [hf.mixedVectorFiltration_eq_box h hφ (by simp [hc, h₁]), Z.F_smul_invariant c d hc, mixedVectorFiltration]
theorem MixedBoxConstant.mixedVectorFiltration_basis_add_box : mixedVectorFiltration Z X (e p 0 + e p 1) ⊞₂ mixedVectorFiltration Z X (e p 1) =
    mixedVectorFiltration Z X (e p 0) ⊞₂ mixedVectorFiltration Z X (e p 1) := by
  have key : ∀ {s t}, s ≠ t → mixedVectorFiltration Z X (projectiveVector s) ⊞₂ mixedVectorFiltration Z X (projectiveVector t) = mixedHalfSum Z X ⊞₂ mixedHalfSum Z X := fun hst => by
    rw [hf.mixedVectorFiltration_eq_box h (admissible_projectiveForm _) (mt projectiveForm_vector_eq_zero_iff.1 hst.symm),
      hf.mixedVectorFiltration_eq_box h (admissible_projectiveForm _) (mt projectiveForm_vector_eq_zero_iff.1 hst), box_swapped_pairs_eq_double_mixed h hst]
  have := (key projective_infty_ne_one.symm).trans (key projective_zero_ne_infty).symm
  rwa [standard_line_zero, projectiveVector_one] at this
end VectorFiltrationSystem

theorem isOpposite_f_h (X : EquivariantFiltrationPair a) (i : ℕ) : Filtration2.IsOpposite (X.f i) (X.h i) := X.isOpposite_F_H (admissible_coordForm i) (by simp)
theorem orthogonal_basis_pair_f (h : Compatible3 Z X) (i j : ℕ) : PairingSumZero (X.f i) (X.h i) (Z.f j) :=
  (isOpposite_f_h X i).cancelsOnSteps_iff_innerCancels.1 (h.cancelsOnSteps_F (admissible_coordForm i) (by simp) (e_ne_zero2 j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem orthogonal_basis_pair_h (h : Compatible3 Z X) (i j : ℕ) : PairingSumZero (X.f i) (X.h i) (Z.h j) :=
  (isOpposite_f_h X i).cancelsOnSteps_iff_innerCancels.1 (h.cancelsOnSteps_H (admissible_coordForm i) (by simp) (admissible_coordForm j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem gram_f_h_eq_zero_of_ne2 (h : Compatible3 Z X) {i j : ℕ} (ne : j ≠ i) : pairing2 (Z.f i) (X.h j) = 0 := by
  rw [h.gram_F_H_of_ne_zero (admissible_coordForm j) (e_ne_zero2 i), ite_eq_left (by simp [ne])]
theorem gram_f_zero_f_one_eq_zero (h : Compatible3 Z X) : pairing2 (Z.f 0) (X.f 1) = 0 := by
  have := orthogonal_basis_pair_f h 1 0
  rwa [PairingSumZero, gram_f_h_eq_zero_of_ne2 h one_ne_zero, add_zero] at this
theorem gram_h_zero_h_one_eq_zero (h : Compatible3 Z X) : pairing2 (Z.h 0) (X.h 1) = 0 := by
  have := orthogonal_basis_pair_h h 1 0
  rwa [PairingSumZero, inner_comm, gram_f_h_eq_zero_of_ne2 h.symm zero_ne_one, zero_add] at this

def MixedBoxConstant.toVectorFiltrationSystem (hf : MixedBoxConstant Z X) (h : Compatible3 Z X) : VectorFiltrationSystem a where
  F := mixedVectorFiltration Z X
  F_equivariant := hf.mixedVectorFiltration_equivariant h
  F_smul_invariant := hf.mixedVectorFiltration_smul h
  mean := by rw [hf.mixedVectorFiltration_basis h, Filtration2.firstMoment_box, Z.mean, X.firstMoment_H_eq_zero (admissible_coordForm 0), add_zero]
  inner_zero_left3 := by
    rw [hf.mixedVectorFiltration_basis h, hf.mixedVectorFiltration_basis h, PairingSumZero.gram_add_add (isOpposite_f_h X 0).symm (isOpposite_f_h X 1).symm (orthogonal_basis_pair_f h 0 0).symm
      (orthogonal_basis_pair_f h 0 1).symm (orthogonal_basis_pair_h X.compatible_refl 0 1).symm (orthogonal_basis_pair_f h 1 0).symm (orthogonal_basis_pair_f h 1 1).symm
      (orthogonal_basis_pair_h X.compatible_refl 1 0).symm, Z.inner_zero_left3, X.inner_zero_right3, inner_comm, gram_f_h_eq_zero_of_ne2 h zero_ne_one, gram_f_h_eq_zero_of_ne2 h one_ne_zero]
    ring
  F_add_box_eq := hf.mixedVectorFiltration_basis_add_box h

theorem MixedBoxConstant.le (hf : MixedBoxConstant Z X) (h : Compatible3 Z X) : Le X Z := by
  have hFEq : ∀ i, (hf.toVectorFiltrationSystem h).F (e p i) = Z.f i ⊞₂ X.h i := hf.mixedVectorFiltration_basis h
  have hDualFEq : ∀ i, (hf.dual.toVectorFiltrationSystem h.dual).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.dual.mixedVectorFiltration_basis h.dual i).trans (by rw [dual_f, dual_h])
  refine (exists_pair_of_opposite_families (hf.toVectorFiltrationSystem h) (hf.dual.toVectorFiltrationSystem h.dual) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have hYEq : ∀ i, Y.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (hFEq i)
    have yh : ∀ i, Y.h i = Z.h i ⊞₂ X.f i := fun i => by rw [← hDualFEq, EquivariantFiltrationPair.h, hH _ (admissible_coordForm i), formToVector_coordForm]
    have kf : ∀ i, X.cancelsAt 0 (Y.f i) := fun i => X.isOpposite_base.cancelsOnSteps_iff_innerCancels.2 <|
      hYEq i ▸ PairingSumZero.box X.isOpposite_base (orthogonal_basis_pair_f h 0 i) (orthogonal_basis_pair_h X.compatible_refl 0 i)
    have hCancelsH : ∀ i, X.cancelsAt 0 (Y.h i) := fun i => X.isOpposite_base.cancelsOnSteps_iff_innerCancels.2 <|
      yh i ▸ PairingSumZero.box X.isOpposite_base (orthogonal_basis_pair_h h 0 i) (orthogonal_basis_pair_f X.compatible_refl 0 i)
    refine ⟨Y, Compatible3.symm ⟨kf 0, hCancelsH 0, kf 1, hCancelsH 1⟩, ?_, ?_⟩
    · rw [hYEq, box_comm, PairingSumZero.box_add_cancel_of_orthogonal X.isOpposite_base.symm (orthogonal_basis_pair_f h 0 0).symm]
    · rw [yh, box_comm, PairingSumZero.box_add_cancel_of_orthogonal X.isOpposite_base (orthogonal_basis_pair_h h 0 0)]
  · rw [hFEq, hDualFEq]
    exact (box_opposite_pairs_compatible X.isOpposite_base.symm Z.isOpposite_base (orthogonal_basis_pair_f h 0 0).symm (orthogonal_basis_pair_h h 0 0).symm).1
  · rw [hFEq, hDualFEq, PairingSumZero.gram_add_add (isOpposite_f_h X 0).symm (isOpposite_f_h X 1) (orthogonal_basis_pair_f h 0 0).symm (orthogonal_basis_pair_h h 0 1).symm
      (orthogonal_basis_pair_f X.compatible_refl 0 1).symm (orthogonal_basis_pair_f h 1 0) (orthogonal_basis_pair_h h 1 1) (orthogonal_basis_pair_h X.compatible_refl 1 0), Z.inner_zero_middle,
      gram_h_zero_h_one_eq_zero h.symm, gram_f_zero_f_one_eq_zero h, inner_comm, gram_f_h_eq_zero_of_ne2 X.compatible_refl zero_ne_one]
    ring

end AuxiliaryTheory.PrimeCoordinates.ProjectiveComparison
