module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs
public import AbcConjecture.Foundations.HarderNarasimhan.LaxMaps
import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.WeylElements
import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.Tails
import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.QuotientAction
import AbcConjecture.Foundations.HarderNarasimhan.SteinbergRelations.Lines

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K}

omit [Infinite K] in
theorem PreSL2Structure.exists_slStr (S : PreSL2Structure M) : ∃ S' : SL2Structure M, S'.toPreSL2Structure = S := by
  obtain ⟨ρ, hu, hv, ht⟩ := S.exists_rep
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (hv β), fun t => congrArg _ (ht t)⟩, rfl⟩
theorem PreSL2Structure.exists_tail (S : PreSL2Structure M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ), S.Stable O ∧
    FiniteLengthSystem.lg O ≤ ε ∧ S.toIntGrading.ge n ≤ O ∧ S.toIntGrading.lt (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.exists_length_tail_le hε
  exact ⟨S.tail N, N, S.stable_tail N, hN, S.ge_le_tail N, S.lt_le_tail N⟩
namespace SL2Structure
variable (S : SL2Structure M)
omit [Infinite K]
theorem stab_ρ {T : M.Sub Unit} (h : S.Stable T) (g : SpecialLinearGroup (Fin 2) K) : Stab (S.ρ g).1 T := by
  have hg : g ∈ Subgroup.closure (Set.range (lowerM (A := K)) ∪ Set.range upperM) :=
    closure_elementary (A := K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl⟩ | ⟨β, rfl⟩
    · exact S.ρ_lower α ▸ h.stab_u α
    · exact S.ρ_upper β ▸ h.stab_v β
  | one => simpa using Stab.one T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.inv
theorem flagAt_zero : S.wh (0 : K) = S.toIntGrading.w :=
  autFiltration_eq_of_stable fun _ => ((S.ρ_lower 0).trans S.rootGroup_one.u_zero).symm ▸ Stab.one _
theorem wh_infty_eq_toIntGrading : S.wh OnePoint.infty = S.toIntGrading.w' := by
  have hu : ∀ α, S.ρ (lowerM α) = S.uu α := fun α => Units.ext (S.ρ_lower α)
  have hv : ∀ β, S.ρ (upperM β) = S.vv β := fun β => Units.ext (S.ρ_upper β)
  have e : S.ρ (lineTransportMatrix OnePoint.infty) = weyl S.uu S.vv 1 := by simp only [lineMatrix_infty, weyl, map_mul, hu, hv]
  refine Fil.ext (funext fun a => ?_)
  rw [wh, autFiltration_step, e]
  exact congrFun (S.weyl_smul_w₀ one_ne_zero) _
theorem flagAt_one_step (a : ℝ) : (S.wh (1 : K)).step a = (S.toIntGrading.ge ⌈a - 1 / 2⌉).mapEnd (S.u 1) := by
  rw [wh, autFiltration_step, ← S.ρ_lower]
  rfl
theorem autFiltration_weight_eq_flagAt_ratio (g : SpecialLinearGroup (Fin 2) K) : autFiltration (S.ρ g) S.toIntGrading.w = S.wh (ratio (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, e⟩ := borel_eq _ (lineMatrix_inv_mul_apply_eq_zero g)
  have fix : autFiltration (S.ρ (diagonalSL2 t * upperM β)) S.toIntGrading.w = S.toIntGrading.w := autFiltration_eq_of_stable fun a => by
    rw [map_mul, Units.val_mul, S.ρ_diag, S.ρ_upper]
    exact (S.toIntGrading.stab_fn_cell _ _).mul ((S.uni_v β).stab _)
  rw [wh, ← congrArg (autFiltration (S.ρ (lineTransportMatrix _))) fix, ← autFiltration_mul, ← map_mul, ← e, mul_inv_cancel_left]
private theorem exists_pair {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.wh s = autFiltration (S.ρ g) S.toIntGrading.w ∧ S.wh s' = autFiltration (S.ρ g) S.toIntGrading.w' := by
  obtain ⟨g, rfl, rfl⟩ := exists_two_lines h
  refine ⟨g, (S.autFiltration_weight_eq_flagAt_ratio g).symm, ?_⟩
  have e := S.autFiltration_weight_eq_flagAt_ratio (g * lineTransportMatrix OnePoint.infty)
  rw [map_mul, autFiltration_mul, ← wh, S.wh_infty_eq_toIntGrading] at e
  simpa [coe_lineMatrix_infty, Matrix.mul_apply, Fin.sum_univ_two] using e.symm
theorem opp_flagAt {s s' : OnePoint K} (h : s ≠ s') : Fil.Opp (S.wh s) (S.wh s') := by
  obtain ⟨g, e, e'⟩ := S.exists_pair h
  rw [e, e']
  exact opp_automorphism _ S.toIntGrading.opp_w
theorem keepsSub_flagAt {T : M.Sub Unit} (hT : S.Stable T) {s s' : OnePoint K} (h : s ≠ s') :
    Fil.KeepsSub (S.wh s) (S.wh s') T := by
  obtain ⟨g, e, e'⟩ := S.exists_pair h
  rw [e, e']
  exact keepsSub_automorphism (S.stab_ρ hT g) ((S.toIntGrading.keepsSub_iff T).2 hT.1)
theorem exists_quot {O : M.Sub Unit} (hO : S.Stable O) {n : ℕ} (h₁ : S.toIntGrading.ge n ≤ O) (h₂ : S.toIntGrading.lt (-n) ≤ O) :
    ∃ S' : SL2Structure (sq ⊤ O le_top), S'.toIntGrading.Bdd n ∧ (∀ s, S'.wh s = inducedFiltration₂ ⊤ O le_top (S.wh s)) ∧
      ∀ T, S.Stable T → S'.Stable (res ⊤ O le_top Unit T) :=
  ⟨S.quot hO (S.stab_ρ hO), S.toIntGrading.quot_bdd hO.1 h₁ h₂, S.quot_flag_eq_restrict hO _, fun _ => hO.quot⟩
end SL2Structure
end AbcFoundations.JetTheory
