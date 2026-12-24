/- Reading edition
Defines nonnegative defects that compare section dimensions of graded data with those of
its reduction modulo a prime, then bounds norm and distance changes of generic fibres by
the total defect.
-/

module
public import P.Auxiliary.J.JointJetDegreeLowerBounds
import P.Auxiliary.L.LocalHeightsUnderMatrixOperations
import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SupportReduction
open MetricCone ArithmeticModel LocalModels SubmoduleModel.Sub
variable {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) {P : Nat.Primes} {E' E'' : Data2 (A.res P).M k}

theorem is_reduction_unique (h : E.IsReduction P E') (h' : E.IsReduction P E'') : E' = E'' := by
  obtain ⟨hg, hz, hR⟩ := h
  obtain ⟨hg', hz', hR'⟩ := h'
  cases E'
  cases E''
  congr
  exacts [funext fun v => (hg v).trans (hg' v).symm, funext fun v => (hz v).trans (hz' v).symm,
    hR.trans hR'.symm]

private theorem step_property_of_condition {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z : M.F} {r : ℕ} (h : IsIntegerStep z r) :
    z.SupportedIn r := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => eq_top_iff.2 (hlo.ge.trans (z.anti ha)), fun a ha => eq_bot_iff.2 ?_⟩
  have hr : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hc a, ← hhi]
  exact z.anti (by exact_mod_cast hr)

theorem reduction_radius_eq (h : E.IsReduction P E') : E'.degree2 = E.degree2 := by simp only [LocalModels.Data2.degree2, h.2.2]

theorem is_adapted_of_reduction (h : E.IsReduction P E') {p : ℤ × ℤ} (hp : E'.IsAdapted (p.1, p.2)) : E.IsAdapted (intPairToRat p) := by
  obtain ⟨hp0, hPForall⟩ := hp
  refine ⟨fun h0 => hp0 ?_, fun v hv => hPForall v ?_⟩
  · simp only [intPairToRat, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h0
    simp [h0.1, h0.2]
  · simp only [LocalModels.Data2.ratio_scalar_descends, intPairToRat, E.cast v, intMatrixCast, Matrix.map_apply] at hv
    have hu : E.mappedLift v 0 0 * p.1 + E.mappedLift v 0 1 * p.2 = 0 := by exact_mod_cast hv
    simp only [LocalModels.Data2.ratio_scalar_descends, h.1 v, intMatrixCast, Matrix.map_apply]
    exact_mod_cast congrArg (Int.cast : ℤ → algClosureZMod P) hu

def sectionMassDefect (E' : Data2 (A.res P).M k) (e : ℕ) : ℝ := FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)

theorem section_mass_defect_nonneg (h : E.IsReduction P E') (e : ℕ) : 0 ≤ sectionMassDefect E E' e :=
  sub_nonneg.2 (by simpa [A.dim_red] using FiniteRankModel.dim_mono (red_sections_le E h e))

open Classical in
def reductionDefect (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.IsReduction P E' then ∑ j ∈ Finset.range (2 * E.degree2), sectionMassDefect E h.choose (j + 1) else 0

theorem reductionDefect_eq_sum (h : E.IsReduction P E') : reductionDefect E P = ∑ j ∈ Finset.range (2 * E.degree2), sectionMassDefect E E' (j + 1) := by
  have hex : ∃ E'', E.IsReduction P E'' := ⟨E', h⟩
  rw [reductionDefect, dite_eq_left hex, is_reduction_unique E hex.choose_spec h]

theorem reductionDefect_nonneg (P : Nat.Primes) : 0 ≤ reductionDefect E P := by
  unfold reductionDefect
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => section_mass_defect_nonneg E h.choose_spec (j + 1), le_rfl]

theorem reductionDefect_le_sum_localDefect (d : DegreeTheory A) (P : Nat.Primes) :
    reductionDefect E P ≤ ∑ j ∈ Finset.range (2 * E.degree2), A.localDefect P (jointJetMatrix E (j + 1)) (jointJetDomain E (j + 1)) := by
  unfold reductionDefect
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => dim_sections_jump_le_localDefect E d h.choose_spec (j + 1),
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem norm_sq_eval_reduction (h : E.IsReduction P E') {p : ℚ × ℚ} {p' : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm2 (E'.supportFiltration.eval2 p') ^ 2 = norm2 (E.supportFiltration.eval2 p) ^ 2 + 2 * reductionDefect E P := by
  have hE := E.sum_dim_product_eq_norm_sq hp
  have hReducedMass := E'.sum_dim_product_eq_norm_sq hp'
  simp only [reduction_radius_eq E h, h.2.1, ArithmeticModel.degree_reduce, (A.res P).mass] at hReducedMass
  rw [A.mass] at hE
  simp only [reductionDefect_eq_sum E h, sectionMassDefect, Finset.sum_sub_distrib]
  linarith

theorem eval_rel_le_sectionMassDefect (h : E.IsReduction P E') (p : ℤ × ℤ) (e : ℕ) :
    ValuedLattice.rel ((E'.sectionSubmodule e).map (evalRow ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.sectionSubmodule e).map (evalRow (intPairToRat p) e))) ≤ sectionMassDefect E E' e := by
  have hq : intMatrixCast ℚ (evalRow p e) = evalRow (intPairToRat p) e := map_evalRow (Int.castRingHom ℚ) p e
  have hK : intMatrixCast (algClosureZMod P) (evalRow p e) = evalRow ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P)) e :=
    map_evalRow (Int.castRingHom (algClosureZMod P)) p e
  rw [← hq, ← hK]
  refine (ValuedLattice.rel_anti_right _ (A.red_shift_bounds P _ _).1).trans ?_
  rw [← FiniteRankModel.rel_toReal]
  refine (ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (MeasuredSystem.rel_map_le _ _ _ _)).trans_eq ?_
  rw [FiniteRankModel.rel_toReal_eq_dim_sub (red_sections_le E h e), A.dim_red]
  rfl

theorem eval_step_eq_map_evalRow {K : Type} [Field K] {M : FiniteRankModel.{0} K} (D : Data2 M k) {p : K × K} (hp : D.IsAdapted p) (j : ℕ) :
    (D.eval2 p).step (D.degree2 - j) = (D.sectionSubmodule (j + 1)).map (evalRow p (j + 1)) := by
  have hc : ⌈((D.degree2 : ℝ) - j)⌉ = (D.degree2 : ℤ) - j := by
    exact_mod_cast Int.ceil_intCast ((D.degree2 : ℤ) - j)
  rw [LocalModels.Data2.eval_step_eq_map D hp, show D.stepIndex (D.degree2 - j) = j + 1 by simp only [LocalModels.Data2.stepIndex, hc]; omega]

theorem dist_sq_reduce_eval_le (h : E.IsReduction P E') {p : ℤ × ℤ} (hp' : E'.IsAdapted (p.1, p.2)) :
    dist (A.restrictValue P (E.eval2 (intPairToRat p))) (E'.eval2 (p.1, p.2)) ^ 2 ≤ 4 * E.degree2 * reductionDefect E P := by
  have hoff := is_adapted_of_reduction E h hp'
  have hReductionRadiusEq := reduction_radius_eq E h
  have hxl : IsIntegerStep (E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P))) E.degree2 :=
    hReductionRadiusEq ▸ E'.supportFiltration_eval_of_adapted hp' ▸ E'.supportFiltration_eval_boundedBy hp'.1
  have hDiscFactorIntegerStep : IsIntegerStep (A.restrictValue P (E.eval2 (intPairToRat p))) E.degree2 :=
    E.supportFiltration_eval_of_adapted hoff ▸ ArithmeticModel.bounded_by_reduce P (E.supportFiltration_eval_boundedBy hoff.1)
  have hGenericFiberEq : Filtration2.mean2 (E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P))) =
      Filtration2.mean2 (A.restrictValue P (E.eval2 (intPairToRat p))) := by
    rw [ArithmeticModel.degree_reduce, ← E.supportFiltration_eval_of_adapted hoff, E.supportFiltration_degree_eq_sum hoff.1, ← E'.supportFiltration_eval_of_adapted hp',
      E'.supportFiltration_degree_eq_sum hp'.1]
    simp only [h.2.1, ArithmeticModel.degree_reduce]
  have hxw := step_property_of_condition hxl
  have hyw := step_property_of_condition hDiscFactorIntegerStep
  set x := E'.eval2 ((p.1 : algClosureZMod P), (p.2 : algClosureZMod P))
  set y := A.restrictValue P (E.eval2 (intPairToRat p)) with hy
  have hsum : ∫ a, ValuedLattice.rel (x.step a) (y.step a) ≤ reductionDefect E P := by
    have hStepRelation := integral_eq_sum_ceil_grid (f := fun a => ValuedLattice.rel (x.step a) (y.step a)) one_pos
      (r := E.degree2) (fun a => by simp only [div_one, one_mul]; rw [hxl.1 a, hDiscFactorIntegerStep.1 a])
      (fun a ha => ValuedLattice.rel_eq_zero_of_le ((hyw.low a (by simpa using ha)).symm ▸ le_top))
      (fun a ha => ValuedLattice.rel_eq_zero_of_le ((hxw.high a (by simpa using ha)).symm ▸ bot_le))
    simp only [one_mul, mul_one] at hStepRelation
    rw [hStepRelation.trans (sum_Ioc_eq_sum_fin E.degree2 fun a => ValuedLattice.rel (x.step a) (y.step a)), reductionDefect_eq_sum E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← hReductionRadiusEq, eval_step_eq_map_evalRow E' hp' j, hy, ArithmeticModel.step_reduce, hReductionRadiusEq, eval_step_eq_map_evalRow E.toData2 hoff j]
    exact eval_rel_le_sectionMassDefect E h p (j + 1)
  have hd := (Filtration2.dist_sq_and_norm_sq_sub_le hxw hyw).1
  rw [Filtration2.integral_abs_sub_of_degree_eq hGenericFiberEq] at hd
  rw [dist_comm]
  nlinarith [(Nat.cast_nonneg E.degree2 : (0 : ℝ) ≤ E.degree2)]

end SupportReduction
end AuxiliaryTheory
