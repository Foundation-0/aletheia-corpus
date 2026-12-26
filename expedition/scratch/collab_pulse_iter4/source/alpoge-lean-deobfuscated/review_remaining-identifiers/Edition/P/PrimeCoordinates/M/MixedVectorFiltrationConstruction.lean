/- Reading edition
Builds a mixed vector filtration from two compatible filtration pairs using a chosen
admissible nonvanishing form, proving it is equivariant, scale invariant and orthogonal,
and concluding an ordering between the pairs.
-/

module

public import P.PrimeCoordinates.P.ProjectiveLineCompatibilityLemmas
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePoints
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
  {X Y Z : EquivariantFiltrationPair a}

theorem orthogonal_half_pair_projective (h : Compatible3 Z X) (s) :
    Orthogonal2 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.coordinateSetoid s) :=
  (X.opposite_V.compatible_iff_params_ok.1 (h.cancels_plane_projective_values s).1).smul_left2 _

theorem orthogonal_half_pair_halves (h : Compatible3 Z X) :
    Orthogonal2 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    Orthogonal2 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  have k := fun s => (h.cancels_plane_projective_values s).2
  have hZeroInftyAux := X.opposite_V.compatible_box (k ((0 : ZMod p) : OnePoint (ZMod p))).1 (k OnePoint.infty).1
  have hCompatibleBox := X.opposite_V.compatible_box (k OnePoint.infty).2 (k ((0 : ZMod p) : OnePoint (ZMod p))).2
  simp only [standard_line_zero, H_projectiveForm_zero] at hZeroInftyAux hCompatibleBox
  exact ⟨((X.opposite_V.compatible_iff_params_ok.1 hZeroInftyAux).smul _).smul_left2 _,
    ((X.opposite_V.compatible_iff_params_ok.1 hCompatibleBox).smul _).smul_left2 _⟩

def mixedHalfSum (Z X : EquivariantFiltrationPair a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem box_F_H_eq_projective_box_mixed (h : Compatible3 Z X) (s t) :
    Z.F (projectiveVector s) ⊞₂ X.H (projectiveForm2 t) = (Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t) ⊞₂ mixedHalfSum Z X := by
  rw [← (Z.midpoint_box_half_plane s).1, ← (X.midpoint_box_half_plane t).2, Orthogonal2.box_box_comm2 (Z.opposite_V.smul _)
    (X.opposite_V.symm.smul _) (orthogonal_half_pair_projective Z.compatible_refl s) (orthogonal_half_pair_projective h.symm t) (orthogonal_half_pair_projective h s).symm
    (orthogonal_half_pair_projective X.compatible_refl t).symm (orthogonal_half_pair_halves h).1.symm, mixedHalfSum]

theorem box_swapped_pairs_eq_double_mixed (h : Compatible3 Z X) {s t} (hst : s ≠ t) :
    (Z.F (projectiveVector s) ⊞₂ X.H (projectiveForm2 t)) ⊞₂ (Z.F (projectiveVector t) ⊞₂ X.H (projectiveForm2 s)) =
      mixedHalfSum Z X ⊞₂ mixedHalfSum Z X := by
  have o : mixedHalfSum Z X ⊞₂ ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V) = 0 :=
    (box_opposite_pairs_compatible (X.opposite_V.symm.smul _) (Z.opposite_V.smul _) (orthogonal_half_pair_halves h).1.symm (orthogonal_half_pair_halves h).2.symm).1
  have k : ∀ s t, Orthogonal2 (mixedHalfSum Z X) ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V)
      (Z.coordinateSetoid s ⊞₂ X.coordinateSetoid t) := fun s t =>
    (box_opposite_pairs_compatible (X.opposite_V.symm.smul _) (Z.opposite_V.smul _) (orthogonal_half_pair_halves h).1.symm (orthogonal_half_pair_halves h).2.symm).2 _
      (Orthogonal2.box (X.opposite_V.smul _) (orthogonal_half_pair_projective h s) (orthogonal_half_pair_projective X.compatible_refl t)).symm
      (Orthogonal2.box (Z.opposite_V.smul _) (orthogonal_half_pair_projective Z.compatible_refl s) (orthogonal_half_pair_projective h.symm t))
  rw [box_F_H_eq_projective_box_mixed h, box_F_H_eq_projective_box_mixed h, Orthogonal2.box_box_comm2 o o (k s t) (k t s) (k s t) (k t s) (compatible_self_of_box_eq_zero o),
    (box_opposite_pairs_compatible (X.opposite_projective_midpoints hst.symm) (Z.opposite_projective_midpoints hst) (orthogonal_projective_pair_right h hst.symm) (orthogonal_of_distinct_coordinates h hst.symm)).1,
    zero_box]

theorem MixedBoxConstant.box_F_H_eq (hf : MixedBoxConstant Z X) (h : Compatible3 Z X) {s t u} (hst : s ≠ t) (hsu : s ≠ u) :
    Z.F (projectiveVector s) ⊞₂ X.H (projectiveForm2 t) = Z.F (projectiveVector s) ⊞₂ X.H (projectiveForm2 u) := by
  rw [box_F_H_eq_projective_box_mixed h, box_F_H_eq_projective_box_mixed h, hf s t u hst hsu]

theorem exists_gl_vector_two_forms {d : CoordSpace p} {φ φ' : CoordDual p} (hφ : IsAdmissibleForm p φ) (hφ' : IsAdmissibleForm p φ')
    (hd : φ d = 1) (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : finitaryGL p, g.1 (e p 0) = d ∧ dualAction g (coordForm2 p 0) = φ ∧
      dualAction g (coordForm2 p 0 - coordForm2 p 1) = φ' := by
  obtain ⟨v, hEvalNe⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 ne)
  obtain ⟨w, hw⟩ : ∃ w, φ w - φ' w = 1 := ⟨((φ - φ') v)⁻¹ • v, by
    rw [← LinearMap.sub_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ hEvalNe]⟩
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization ![d, w - φ w • d] ![φ, φ - φ'] (fun i => by
      fin_cases i
      exacts [hφ, ⟨sub_ne_zero.2 ne, (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩])
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hd, hd']
      linear_combination hw
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  simpa [LinearMap.sub_comp] using congrArg₂ (· - ·) (hg 0).2 (hg 1).2

theorem MixedBoxConstant.tripleForm (hf : MixedBoxConstant Z X) (h : Compatible3 Z X) {d : CoordSpace p} {φ φ' : CoordDual p}
    (hφ : IsAdmissibleForm p φ) (hφ' : IsAdmissibleForm p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.H_smul_weight _ φ (inv_ne_zero hd), ← X.H_smul_weight _ φ' (inv_ne_zero hd')]
  by_cases hc : (φ d)⁻¹ • φ = (φ' d)⁻¹ • φ'
  · rw [hc]
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_gl_vector_two_forms (d := d) (hφ.smul (inv_ne_zero hd))
    (hφ'.smul (inv_ne_zero hd')) (by simp [hd]) (by simp [hd']) hc
  have key := hf.box_F_H_eq h projective_zero_ne_infty (zero_ne_one' (p := p))
  have e₁ : X.H ((φ d)⁻¹ • φ) = a.toFiltration3 g (X.H (projectiveForm2 OnePoint.infty)) :=
    (congrArg X.H h₁.symm).trans (X.H_equivariant g (projectiveForm2 OnePoint.infty) (admissible_projectiveForm _)).symm
  have e₂ : X.H ((φ' d)⁻¹ • φ') = a.toFiltration3 g (X.H (projectiveForm2 ((1 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [X.H_equivariant g _ (admissible_projectiveForm _), projectiveForm_one2]; exact congrArg X.H h₂.symm
  rw [standard_line_zero] at key; rw [e₁, e₂, ← h₀, ← Z.F_equivariant2 g _ (e_ne_zero2 0), ← transfer_add_of_inner_eq, ← transfer_add_of_inner_eq, key]

def chosenNonvanishingForm (d : CoordSpace p) : CoordDual p := Classical.epsilon fun φ => IsAdmissibleForm p φ ∧ φ d ≠ 0
theorem chosenNonvanishingForm_spec {d : CoordSpace p} (hd : d ≠ 0) : IsAdmissibleForm p (chosenNonvanishingForm d) ∧ chosenNonvanishingForm d d ≠ 0 := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hd
  exact Classical.epsilon_spec (p := fun φ : CoordDual p => IsAdmissibleForm p φ ∧ φ d ≠ 0)
    ⟨coordForm2 p n, admissible_coordForm n, hn⟩

def mixedVectorFiltration (Z X : EquivariantFiltrationPair a) (d : CoordSpace p) : M.F := Z.F d ⊞₂ X.H (chosenNonvanishingForm d)

section VectorFiltrationSystem
variable (hf : MixedBoxConstant Z X) (h : Compatible3 Z X)
include hf h
theorem MixedBoxConstant.mixedVectorFiltration_eq_box {d : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) :
    mixedVectorFiltration Z X d = Z.F d ⊞₂ X.H φ :=
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd (map_zero φ)
  hf.tripleForm h (chosenNonvanishingForm_spec hd₀).1 hφ (chosenNonvanishingForm_spec hd₀).2 hd

theorem MixedBoxConstant.mixedVectorFiltration_basis (i : ℕ) : mixedVectorFiltration Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.mixedVectorFiltration_eq_box h (admissible_coordForm i) (by simp)

theorem MixedBoxConstant.mixedVectorFiltration_equivariant (g : finitaryGL p) (d) (hd : d ≠ 0) :
    a.toFiltration3 g (mixedVectorFiltration Z X d) = mixedVectorFiltration Z X (g.1 d) := by
  obtain ⟨hφ, hDiff5⟩ := chosenNonvanishingForm_spec hd
  rw [mixedVectorFiltration, transfer_add_of_inner_eq, Z.F_equivariant2 g d hd, X.H_equivariant g _ hφ]
  exact (hf.mixedVectorFiltration_eq_box h (hφ.dualAction g) (by simpa using hDiff5)).symm

theorem MixedBoxConstant.mixedVectorFiltration_smul (c : ZMod p) (d) (hc : c ≠ 0) : mixedVectorFiltration Z X (c • d) = mixedVectorFiltration Z X d := by
  by_cases hd : d = 0
  · rw [hd, _root_.smul_zero]
  obtain ⟨hφ, hDiff5⟩ := chosenNonvanishingForm_spec hd
  rw [hf.mixedVectorFiltration_eq_box h hφ (by simp [hDiff5, hc]), Z.F_smul_weight c d hc, mixedVectorFiltration]

theorem MixedBoxConstant.mixedVectorFiltration_basis_add_box : mixedVectorFiltration Z X (e p 0 + e p 1) ⊞₂ mixedVectorFiltration Z X (e p 1) =
    mixedVectorFiltration Z X (e p 0) ⊞₂ mixedVectorFiltration Z X (e p 1) := by
  have k : ∀ s t, s ≠ t → mixedVectorFiltration Z X (projectiveVector s) ⊞₂ mixedVectorFiltration Z X (projectiveVector t) = mixedHalfSum Z X ⊞₂ mixedHalfSum Z X :=
    fun s t hst => by
      rw [hf.mixedVectorFiltration_eq_box h (admissible_projectiveForm t) (mt projectiveForm_vector_eq_zero_iff.1 hst.symm),
        hf.mixedVectorFiltration_eq_box h (admissible_projectiveForm s) (mt projectiveForm_vector_eq_zero_iff.1 hst), box_swapped_pairs_eq_double_mixed h hst]
  rw [← projectiveVector_one, ← standard_line_zero]
  exact (k _ _ projective_infty_ne_one.symm).trans (k _ _ projective_zero_ne_infty).symm

end VectorFiltrationSystem

theorem isOpposite_f_h (X : EquivariantFiltrationPair a) (i : ℕ) : Filtration2.IsOpposite (X.f i) (X.h i) :=
  X.filtration_compatible (admissible_coordForm i) (by simp)

theorem orthogonal_correction_lift (h : Compatible3 Z X) (i j : ℕ) : Orthogonal2 (X.f i) (X.h i) (Z.f j) := by
  refine (isOpposite_f_h X i).compatible_iff_params_ok.1 (h.cancelsOnSteps_F (admissible_coordForm i) (by simp) (e_ne_zero2 j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [hij])]

theorem orthogonal_basis_pair_h (h : Compatible3 Z X) (i j : ℕ) : Orthogonal2 (X.f i) (X.h i) (Z.h j) := by
  refine (isOpposite_f_h X i).compatible_iff_params_ok.1 (h.cancelsOnSteps_H (admissible_coordForm i) (by simp) (admissible_coordForm j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [Ne.symm hij])]

theorem gram_f_h_eq_zero_of_ne2 (h : Compatible3 Z X) {i j : ℕ} (ne : j ≠ i) : pairing2 (Z.f i) (X.h j) = 0 := by
  rw [h.gram_F_H_of_ne_zero (admissible_coordForm j) (e_ne_zero2 i)]; simp [ne]

theorem gram_f_zero_f_one_eq_zero (h : Compatible3 Z X) : pairing2 (Z.f 0) (X.f 1) = 0 :=
  h.gram_F_F_of_linearIndependent (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using congrArg (coordForm2 p 0) hst, by simpa using congrArg (coordForm2 p 1) hst⟩)

theorem gram_h_zero_h_one_eq_zero (h : Compatible3 Z X) : pairing2 (Z.h 0) (X.h 1) = 0 :=
  h.gram_H_H_of_linearIndependent (admissible_coordForm 0) (admissible_coordForm 1) (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using LinearMap.congr_fun hst (e p 0),
      by simpa using LinearMap.congr_fun hst (e p 1)⟩)

def MixedBoxConstant.cellsFromWires (hf : MixedBoxConstant Z X) (h : Compatible3 Z X) : VectorFiltrationSystem a where
  F := mixedVectorFiltration Z X
  F_equivariant2 := hf.mixedVectorFiltration_equivariant h
  F_smul_weight := hf.mixedVectorFiltration_smul h
  mean := by rw [hf.mixedVectorFiltration_basis h, Filtration2.degree_box, Z.mean, X.firstMoment_H_eq_zero (admissible_coordForm 0), add_zero]
  gram_F_F_eq_zero := by
    rw [hf.mixedVectorFiltration_basis h, hf.mixedVectorFiltration_basis h, Orthogonal2.gram_add_add (isOpposite_f_h X 0).symm (isOpposite_f_h X 1).symm
      (orthogonal_correction_lift h 0 0).symm (orthogonal_correction_lift h 0 1).symm (orthogonal_basis_pair_h X.compatible_refl 0 1).symm (orthogonal_correction_lift h 1 0).symm
      (orthogonal_correction_lift h 1 1).symm (orthogonal_basis_pair_h X.compatible_refl 1 0).symm, Z.gram_F_F_eq_zero, X.gram_H_H_eq_zero, inner_comm,
      gram_f_h_eq_zero_of_ne2 h zero_ne_one, gram_f_h_eq_zero_of_ne2 h one_ne_zero]; ring
  F_add_box_eq := hf.mixedVectorFiltration_basis_add_box h

theorem MixedBoxConstant.le (hf : MixedBoxConstant Z X) (h : Compatible3 Z X) : Le X Z := by
  have hQ : ∀ i, (hf.cellsFromWires h).F (e p i) = Z.f i ⊞₂ X.h i := hf.mixedVectorFiltration_basis h
  have hQ' : ∀ i, (hf.dualValuation.cellsFromWires h.dualValuation).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.dualValuation.mixedVectorFiltration_basis h.dualValuation i).trans (by rw [dual_f, dual_h])
  have o : Filtration2.IsOpposite (Z.f 0 ⊞₂ X.h 0) (Z.h 0 ⊞₂ X.f 0) :=
    (box_opposite_pairs_compatible (isOpposite_f_h X 0).symm Z.of_equiv2 (orthogonal_correction_lift h 0 0).symm (orthogonal_basis_pair_h h 0 0).symm).1
  obtain ⟨D, hF, hH⟩ := exists_pair_of_opposite_families (hf.cellsFromWires h) (hf.dualValuation.cellsFromWires h.dualValuation)
    (by rw [hQ, hQ']; exact o)
    (by
      rw [hQ, hQ', Orthogonal2.gram_add_add (isOpposite_f_h X 0).symm (isOpposite_f_h X 1) (orthogonal_correction_lift h 0 0).symm
        (orthogonal_basis_pair_h h 0 1).symm (orthogonal_correction_lift X.compatible_refl 0 1).symm (orthogonal_correction_lift h 1 0) (orthogonal_basis_pair_h h 1 1)
        (orthogonal_basis_pair_h X.compatible_refl 1 0), Z.gram_F_H_eq_zero, gram_h_zero_h_one_eq_zero h.symm, gram_f_zero_f_one_eq_zero h, inner_comm (X.h 0),
        gram_f_h_eq_zero_of_ne2 X.compatible_refl zero_ne_one]; simp)
  have hD : ∀ i, D.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = Z.h i ⊞₂ X.f i := fun i => by
    show D.H (coordForm2 p i) = _; rw [hH _ (admissible_coordForm i), formToVector_coordForm, hQ']
  have k : ∀ z, Orthogonal2 (Z.f 0) (Z.h 0) z → Orthogonal2 (X.h 0) (X.f 0) z → D.cancelsAt 0 z := fun z hz hx => by
    show Filtration2.CancelsOnSteps (D.f 0) (D.h 0) z; rw [hD, hD']
    exact o.compatible_iff_params_ok.2
      ((box_opposite_pairs_compatible (isOpposite_f_h X 0).symm Z.of_equiv2 (orthogonal_correction_lift h 0 0).symm (orthogonal_basis_pair_h h 0 0).symm).2 _ hx hz)
  refine ⟨D, ⟨k _ (orthogonal_correction_lift h.symm 0 0) (orthogonal_correction_lift X.compatible_refl 0 0).symm,
    k _ (orthogonal_basis_pair_h h.symm 0 0) (orthogonal_basis_pair_h X.compatible_refl 0 0).symm, k _ (orthogonal_correction_lift h.symm 0 1)
    (orthogonal_correction_lift X.compatible_refl 0 1).symm, k _ (orthogonal_basis_pair_h h.symm 0 1) (orthogonal_basis_pair_h X.compatible_refl 0 1).symm⟩, ?_, ?_⟩
  · rw [hD, box_comm (X.f 0), Orthogonal2.field_point_ext_of_base_change (isOpposite_f_h X 0).symm (orthogonal_correction_lift h 0 0).symm]
  · rw [hD', box_comm (X.h 0), Orthogonal2.field_point_ext_of_base_change (isOpposite_f_h X 0) (orthogonal_basis_pair_h h 0 0)]

end AuxiliaryTheory.PrimeCoordinates.ProjectivePoints
