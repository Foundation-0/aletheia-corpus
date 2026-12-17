/- Reading edition
Studies the plane spanned by the first two basis vectors, proving finite generation,
complementarity with the tail, index dimension 2m+2, and squared-norm bounds (8m+5)κ for
three-point limits.
-/

module
public import P.CoordinateModels.T.TameSubmoduleFiltrationLawsPart2
public import P.CoordinateModels.C.CATZeroMidpointLimitBoundsPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TensorConstruction
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] (g : LinearGroup p m)

abbrev coordinatePlane : Condition p m := .span _ {PrimeCoordinates.survives g 0, PrimeCoordinates.survives g 1}
theorem coordinatePlane_fg : (coordinatePlane g).FG := by rw [coordinatePlane, span_two_eq_diagonal]; exact diagonal_fg g _
theorem isCompl_coordinatePlane_tail : IsCompl (coordinatePlane g) (eventually_low_gap_top g 2) := by
  rw [coordinatePlane, span_two_eq_diagonal]; convert isCompl_diagonal_tail g 2 using 2; ext i; fin_cases i <;> rfl
theorem logIndex_coordinatePlane_bot : logRelIndex (coordinatePlane g) ⊥ = 2 * m + 2 := by
  rw [coordinatePlane, span_two_eq_diagonal, logIndex_diagonal (by simp [Fin.forall_fin_two])]; simp; ring
omit [Fact p.Prime] in
theorem slopeLine_le_coordinatePlane (s : ZMod (p ^ (m + 1))) :
    (.span _ {PrimeCoordinates.survives g 0 + s • PrimeCoordinates.survives g 1} : Condition p m) ≤ coordinatePlane g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 <| add_mem (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
omit [Fact p.Prime] in
theorem slopeBlock_le_coordinatePlane (s) : skewLattice g s ≤ coordinatePlane g := by
  refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
  · exact (Submodule.span_singleton_le_iff_mem _ _).1 (slopeLine_le_coordinatePlane g s)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
theorem slopeBlock_fg2 (s) : (skewLattice g s).FG := let ⟨g', _, _, e⟩ := exists_shear_diagonal g s; e ▸ diagonal_fg g' _
theorem logIndex_slopeBlock_bot (s) : logRelIndex (skewLattice g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := exists_shear_diagonal g s
  rw [e, logIndex_diagonal (by simp [Fin.forall_fin_two])]; simp; ring
theorem isCompl_slopeLine_hyp_zero (s : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {PrimeCoordinates.survives g 0 + s • PrimeCoordinates.survives g 1}) (hyp g 0) := by
  obtain ⟨g', zero, off, -⟩ := exists_shear_diagonal g s
  have e : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => off l hl)
  rw [← zero, ← e]; exact isCompl_span_hyp g' 0
omit [Fact p.Prime] in
theorem tail_two_le_hyp_zero : eventually_low_gap_top g 2 ≤ hyp g 0 :=
  Submodule.span_mono <| Set.image_mono fun l (hl : 2 ≤ l) =>
    Set.mem_compl_singleton_iff.2 (by omega)
theorem codisjoint_hyp_zero_coordinatePlane : Codisjoint (hyp g 0) (coordinatePlane g) :=
  (Codisjoint.mono_right (tail_two_le_hyp_zero g) (isCompl_coordinatePlane_tail g).codisjoint).symm
theorem hyp_zero_inf_coordinatePlane : hyp g 0 ⊓ coordinatePlane g = .span _ {PrimeCoordinates.survives g 1} := by
  have le : (.span _ {PrimeCoordinates.survives g 1} : Condition p m) ≤ hyp g 0 :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨1, one_ne_zero, rfl⟩)
  rw [coordinatePlane, Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    (isCompl_span_hyp g 0).inf_eq_bot, sup_bot_eq]

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : Condition p m → M.F} (h : IsModularEmbedding m κ ζ)
include h
theorem norm_plane_box_slopeBlock_sq (s) : norm2 (ζ (coordinatePlane g) ⊞₂ ζ (skewLattice g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [normOf_box_sq, h.normSq_zeta (coordinatePlane_fg g), h.normSq_zeta (slopeBlock_fg2 g s), h.gram_fg_fg _ _ (coordinatePlane_fg g)
    (slopeBlock_fg2 g s), inf_eq_right.2 (slopeBlock_le_coordinatePlane g s), logIndex_coordinatePlane_bot, logIndex_slopeBlock_bot]; ring
theorem secondLine_eq_hyp_box_plane : ζ (.span _ {PrimeCoordinates.survives g 1}) = ζ (hyp g 0) ⊞₂ ζ (coordinatePlane g) := by
  rw [h.zeta_inf_of_codisjoint (.inr (cofinite_hyp g 0)) (.inl (coordinatePlane_fg g)) (codisjoint_hyp_zero_coordinatePlane g),
    hyp_zero_inf_coordinatePlane]
theorem opposite_coordinatePlane_tail : Filtration2.IsOpposite (ζ (coordinatePlane g)) (ζ (eventually_low_gap_top g 2)) :=
  h.of_equiv2 (.inl (coordinatePlane_fg g)) (.inr (cofinite_tail g 2)) (isCompl_coordinatePlane_tail g)
theorem span_add_smul_compatible_hyp (s : ZMod (p ^ (m + 1))) :
    Filtration2.IsOpposite (ζ (.span _ {PrimeCoordinates.survives g 0 + s • PrimeCoordinates.survives g 1})) (ζ (hyp g 0)) :=
  h.of_equiv2 (.inl (Submodule.fg_span_singleton _)) (.inr (cofinite_hyp g 0)) (isCompl_slopeLine_hyp_zero g s)
theorem cancels_of_le_coordinatePlane {N : Condition p m} (le : N ≤ coordinatePlane g) :
    Filtration2.CancelsOnSteps (ζ (coordinatePlane g)) (ζ (eventually_low_gap_top g 2)) (ζ N) :=
  h.cancels_of_le_either (coordinatePlane_fg g) (cofinite_tail g 2) (isCompl_coordinatePlane_tail g) (.inl (fg_of_le (coordinatePlane_fg g) le))
    (.inl le)
theorem cancels_hyp_zero : Filtration2.CancelsOnSteps (ζ (coordinatePlane g)) (ζ (eventually_low_gap_top g 2)) (ζ (hyp g 0)) :=
  h.cancels_of_ge_either (coordinatePlane_fg g) (cofinite_tail g 2) (isCompl_coordinatePlane_tail g) (.inr (cofinite_hyp g 0))
    (.inr (tail_two_le_hyp_zero g))
theorem norm_limit_slopeBlock_one_sq_le :
    norm2 (projectiveLimit p (threePoints p) (threePointFun (ζ (.span _ {PrimeCoordinates.survives g 0})) (ζ (skewLattice g 1))
      (ζ (.span _ {PrimeCoordinates.survives g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [secondLine_eq_hyp_box_plane g h, ← norm_plane_box_slopeBlock_sq g h 1]
  refine pow_le_pow_left₀ (normOf_nonneg _) (norm_limit_le_of_opposite_first (opposite_coordinatePlane_tail g h)
    (cancels_of_le_coordinatePlane g h (Submodule.span_mono (by simp))) (cancels_of_le_coordinatePlane g h (slopeBlock_le_coordinatePlane g 1))
    (cancels_hyp_zero g h) ?_) 2
  simpa using span_add_smul_compatible_hyp g h 0
theorem norm_limit_slopeBlock_zero_sq_le :
    norm2 (projectiveLimit p (threePoints p) (threePointFun (ζ (skewLattice g 0)) (ζ (.span _ {PrimeCoordinates.survives g 0 + PrimeCoordinates.survives g 1}))
      (ζ (.span _ {PrimeCoordinates.survives g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [secondLine_eq_hyp_box_plane g h, ← norm_plane_box_slopeBlock_sq g h 0]
  refine pow_le_pow_left₀ (normOf_nonneg _) (norm_limit_le_of_opposite_second (opposite_coordinatePlane_tail g h)
    (cancels_of_le_coordinatePlane g h (slopeBlock_le_coordinatePlane g 0)) (cancels_of_le_coordinatePlane g h ?_) (cancels_hyp_zero g h) ?_) 2
  · simpa using slopeLine_le_coordinatePlane g 1
  · simpa using span_add_smul_compatible_hyp g h 1
end AuxiliaryTheory.CoordinateModels.TensorConstruction
