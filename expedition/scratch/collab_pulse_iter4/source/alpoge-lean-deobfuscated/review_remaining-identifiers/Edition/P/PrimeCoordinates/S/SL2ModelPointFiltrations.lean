/- Reading edition
Shows that graded SL2 data lift to an SL2 model and that point filtrations at distinct
points of the projective line are opposite. It also restricts models to bounded truncated
sublattices.
-/

module

public import P.PrimeCoordinates.G.GradedSL2ModelData
public import P.Auxiliary.S.SubquotientFiltrationContraction
import P.PrimeCoordinates.I.IntegerGradingTorusAndSL2Action
import P.PrimeCoordinates.C.CoordinateTailDimensionDecay
import P.PrimeCoordinates.Q.QuotientGradedSL2Models
import P.PrimeCoordinates.P.ProjectiveRepresentativesAndUnitActionsPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

omit [Infinite K] in
theorem GradedSL2Data.exists_sl_two_representation (S : GradedSL2Data M) : ∃ S' : SL2GradedModel M, S'.toGradedSL2Data = S := by
  obtain ⟨ρ, hu, hvUnit, hd⟩ := S.exists_measurable_rep
  exact ⟨⟨S, ρ, fun α => congrArg Units.val (hu α), fun β => congrArg Units.val (hvUnit β),
    fun t => congrArg Units.val (hd t)⟩, rfl⟩

theorem GradedSL2Data.exists_small_invariant_covering_tails (S : GradedSL2Data M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ),
    S.BoundedTensorSublattice O ∧ FiniteRankModel.size2 O ≤ ε ∧ S.toIntegerGrading.upperTail n ≤ O ∧ S.toIntegerGrading.lowerTail (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.exists_coordinateTail_dim_le hε
  exact ⟨S.upperTailAggregate N, N, S.coordinateTail_invariant N, hN, S.upperTail_le_coordinateTail N, S.lowerTail_le_coordinateTail N⟩

namespace SL2GradedModel
variable (S : SL2GradedModel M)
omit [Infinite K]

private theorem rho_upper_eq_unit (α : K) : S.ρ (lowerUnipotent α) = S.upperUnit α := Units.ext (S.rho_lower_unipotent α)
private theorem rho_lower_eq_unit (β : K) : S.ρ (upperUnipotent β) = S.lowerUnit β := Units.ext (S.rho_upper_unipotent β)
private theorem unitAction_filtration_of_fixes_base {u : M.toSubmoduleModel.endomorphismAlgebraˣ} (h : u • S.toIntegerGrading.w₀ = S.toIntegerGrading.w₀) :
    unitAction u S.toIntegerGrading.filtration = S.toIntegerGrading.filtration := unitAction_eq_of_stab fun a => (congrFun h ⌈a - 1 / 2⌉).le

theorem stab_of_invariant {T : M.Sub Unit} (h : S.BoundedTensorSublattice T) (g : SpecialLinearGroup (Fin 2) K) :
    Stab (S.ρ g).1 T := by
  refine (Subgroup.closure_induction (p := fun x _ => Stab (S.ρ x).1 T ∧ Stab (S.ρ x⁻¹).1 T)
    ?_ (by simp [Stab.one2]) (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_)
    (closure_unipotents_eq_top (A := K) ▸ Subgroup.mem_top g)).1
  · rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;>
      simp only [map_inv, rho_upper_eq_unit, rho_lower_eq_unit, GradedSL2Data.upperUnit, GradedSL2Data.lowerUnit, ← SignedGradedFamily.scale_parameter_neg]
    exacts [⟨h.stab_lower_unipotent α, h.stab_lower_unipotent (-α)⟩, ⟨h.stab_upper_unipotent α, h.stab_upper_unipotent (-α)⟩]
  · simpa only [_root_.mul_inv_rev, map_mul] using ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
  · simpa only [inv_inv] using hx.symm

theorem projective_filtration_zero : S.pointFiltration (0 : K) = S.toIntegerGrading.filtration :=
  (congrArg (unitAction · _) (S.rho_upper_eq_unit 0)).trans (S.unitAction_filtration_of_fixes_base (S.upper_unit_zero_smul _))

theorem projective_filtration_infty : S.pointFiltration OnePoint.infty = S.toIntegerGrading.w' := Filtration2.ext (funext fun a => by
  rw [pointFiltration, unitAction_step, projective_rep_infty_eq_product]
  simp only [weylElement, map_mul, rho_upper_eq_unit, rho_lower_eq_unit]
  exact congrFun (S.weyl_smul_upper_flag one_ne_zero) _)

theorem projective_filtration_one_step (a : ℝ) : (S.pointFiltration (1 : K)).step a = (S.toIntegerGrading.upperTail ⌈a - 1 / 2⌉).mapEnd (S.u 1) := by
  rw [pointFiltration, unitAction_step]; exact congrArg (SubmoduleModel.Sub.mapEnd · _) (S.rho_lower_unipotent 1)

theorem unit_action_eq_projective_filtration (g : SpecialLinearGroup (Fin 2) K) :
    unitAction (S.ρ g) S.toIntegerGrading.filtration = S.pointFiltration (projectiveRatio (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, hb⟩ := factor_of_lower_left_eq_zero _ (inv_projective_rep_mul_entry_eq_zero g)
  have hd : S.ρ (diagonalTorus t) = S.toIntegerGrading.tor (fun i => -2 * i - 1) t := Units.ext (S.rho_diagonal_torus t)
  conv_lhs => rw [← mul_inv_cancel_left (weylOrUnipotent (projectiveRatio (g 0 0) (g 1 0))) g, map_mul, unitAction_mul]
  rw [S.unitAction_filtration_of_fixes_base (by rw [hb, map_mul, mul_smul, rho_lower_eq_unit, S.lower_unit_smul_upper_flag, hd, IntegerGrading.tor_smul_upper_flag]), pointFiltration]

private theorem exists_sl_map_pair_of_ne {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.pointFiltration s = unitAction (S.ρ g) S.toIntegerGrading.filtration ∧ S.pointFiltration s' = unitAction (S.ρ g) S.toIntegerGrading.w' := by
  obtain ⟨g, hs, hs'⟩ := exists_sl2_of_distinct_column_ratios h
  refine ⟨g, by rw [unit_action_eq_projective_filtration, hs], ?_⟩
  let g' : SpecialLinearGroup (Fin 2) K := g * weylOrUnipotent OnePoint.infty
  have e : projectiveRatio (g' 0 0) (g' 1 0) = s' := by
    rw [← hs']; congr 1 <;> simp [g', projective_rep_infty_val, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← e, ← unit_action_eq_projective_filtration, map_mul, unitAction_mul]; exact congrArg _ S.projective_filtration_infty

theorem opposite_of_distinct_points {s s' : OnePoint K} (h : s ≠ s') : Filtration2.IsOpposite (S.pointFiltration s) (S.pointFiltration s') := by
  obtain ⟨g, hs, hs'⟩ := S.exists_sl_map_pair_of_ne h
  rw [hs, hs']; exact is_opposite_unit_action _ S.toIntegerGrading.isOpposite_filtrations

theorem cell_split_of_invariant {T : M.Sub Unit} (hT : S.BoundedTensorSublattice T) {s s' : OnePoint K} (h : s ≠ s') :
    Filtration2.IsCellSplit (S.pointFiltration s) (S.pointFiltration s') T := by
  obtain ⟨g, hs, hs'⟩ := S.exists_sl_map_pair_of_ne h
  rw [hs, hs']; exact is_cell_split_unit_action_of_stab (S.stab_of_invariant hT g) ((S.toIntegerGrading.isCellSplit_iff T).2 hT.1)

theorem exists_bounded_quotient_grading {O : M.Sub Unit} (hO : S.BoundedTensorSublattice O) {n : ℕ} (h₁ : S.toIntegerGrading.upperTail n ≤ O)
    (h₂ : S.toIntegerGrading.lowerTail (-n) ≤ O) :
    ∃ S' : SL2GradedModel (exists_lattice_matrix_factorization ⊤ O le_top), S'.toIntegerGrading.boundedStepSet n ∧ (∀ s, S'.pointFiltration s = subquotientFiltration ⊤ O le_top (S.pointFiltration s)) ∧
      ∀ T, S.BoundedTensorSublattice T → S'.BoundedTensorSublattice (upper_companion ⊤ O le_top Unit T) :=
  ⟨S.differenceQuotient hO (S.stab_of_invariant hO), S.toIntegerGrading.quotient_bounded_of_tails_le hO.1 h₁ h₂, S.quotient_projective_filtration hO (S.stab_of_invariant hO),
    fun _ hT => GradedSL2Data.BoundedTensorSublattice.differenceQuotient hO hT⟩

end SL2GradedModel
end AuxiliaryTheory.PrimeCoordinates
