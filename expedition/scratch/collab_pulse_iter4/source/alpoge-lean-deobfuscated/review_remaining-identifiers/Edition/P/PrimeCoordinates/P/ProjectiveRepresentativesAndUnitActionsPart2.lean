/- Reading edition
Constructs special linear matrices representing distinct projective points and proves that
unit actions preserve opposite filtrations and cell splitting of stabilized submodules.
-/

module
public import P.PrimeCoordinates.G.GradedSL2ModelData
public import P.PrimeCoordinates.S.StabilizersAndGradedLeadingSpaces

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem projective_rep_infty_val : (weylOrUnipotent (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem projective_rep_coe_val (a : K) : (weylOrUnipotent (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem projective_rep_infty_eq_product : weylOrUnipotent (K := K) OnePoint.infty = weylElement lowerUnipotent upperUnipotent 1 := by
  apply Subtype.ext
  rw [projective_rep_infty_val]
  change _ = (lowerUnipotent (1 : K)).1 * (upperUnipotent (-1⁻¹ : K)).1 * (lowerUnipotent (1 : K)).1
  simp [lowerUnipotent, upperUnipotent]

theorem inv_projective_rep_mul_entry_eq_zero (g : SpecialLinearGroup (Fin 2) K) : ((weylOrUnipotent (projectiveRatio (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  by_cases h : g 0 0 = 0
  · rw [show projectiveRatio (g 0 0) (g 1 0) = OnePoint.infty by simp [projectiveRatio, h]]
    simp [projective_rep_infty_val, adjugate_fin_two, Matrix.mul_apply, h]
  · rw [show projectiveRatio (g 0 0) (g 1 0) = ((g 1 0 / g 0 0 : K) : OnePoint K) by simp [projectiveRatio, h]]
    simp [projective_rep_coe_val, adjugate_fin_two, Matrix.mul_apply]
    field_simp
    ring

theorem exists_sl2_of_distinct_column_ratios {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, projectiveRatio (g 0 0) (g 1 0) = s ∧ projectiveRatio (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b =>
      exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [projectiveRatio], by simp [projectiveRatio]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨lowerUnipotent a, by simp [projectiveRatio, lowerUnipotent], by simp [projectiveRatio, lowerUnipotent]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], by simp [det_fin_two]; field_simp⟩, ?_, ?_⟩
      · simp [projectiveRatio]
      · simp [projectiveRatio, hab]
        field_simp

theorem unit_action_zero (u : M.toSubmoduleModel.endomorphismAlgebraˣ) : unitAction u (0 : M.F) = 0 := FiniteRankModel.isoTransfer_zero _ _

theorem unit_action_bool_indicator_of_stab {u : M.toSubmoduleModel.endomorphismAlgebraˣ} {T : M.Sub Unit} (h : Stab u.1 T) : unitAction u (Filtration2.indicator2 T) = Filtration2.indicator2 T :=
  unitAction_eq_of_stab fun a => by
    rw [Filtration2.step_indicator]
    split_ifs
    exacts [le_top, h, (SubmoduleModel.Sub.endoMap_bot _).le]

theorem is_opposite_unit_action (u : M.toSubmoduleModel.endomorphismAlgebraˣ) {x x' : M.F} (h : Filtration2.IsOpposite x x') : Filtration2.IsOpposite (unitAction u x) (unitAction u x') := by
  unfold Filtration2.IsOpposite at h ⊢
  rw [← unitAction_box, h, unit_action_zero]

theorem is_cell_split_unit_action_of_stab {u : M.toSubmoduleModel.endomorphismAlgebraˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : Filtration2.IsCellSplit x x' T) : Filtration2.IsCellSplit (unitAction u x) (unitAction u x') T := by
  unfold Filtration2.IsCellSplit at h ⊢
  rw [← unit_action_bool_indicator_of_stab hT, unitAction_gram, unitAction_gram]
  exact h
end AuxiliaryTheory.PrimeCoordinates
