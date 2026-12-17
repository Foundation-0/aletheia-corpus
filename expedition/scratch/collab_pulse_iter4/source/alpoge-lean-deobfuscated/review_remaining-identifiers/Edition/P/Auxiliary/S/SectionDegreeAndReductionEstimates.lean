/- Reading edition
Establishes generation and reduction properties of sections and combines degree and defect
estimates to obtain uniform bounds for sufficiently large constants.
-/

module

public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
import P.Auxiliary.S.SupportReductionDefectBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel} {k : ℕ}
theorem generated_sections_of_finite_basic (E : LocalModels.Data2 A.M k) (h : ∀ v, A.isFiniteBasic (E.z v)) (e : ℕ) : A.Generated (E.sectionSubmodule e) := by
  exact (E.word_saturatedFamily_and_sections (fun v => (h v).2) 0 e).2
theorem finite_basic_h_fiber_of_ne_zero (E : LocalModels.Data2 A.M k) (h : ∀ v, A.isFiniteBasic (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.isFiniteBasic ((E.h A.mass).eval2 p) := by
  refine isFiniteBasic.of_finite_step_set (E.generated_steps_finite_range.image fun b => b.eval2 p) ?_
    fun a => Or.inr (Or.inr ⟨_, ⟨a, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  simpa only [E.eval_generatedFamily_eq_diagonal _ hp] using generated_map _ (E.word_saturatedFamily_and_sections (fun v => (h v).2) _ _).1
theorem finite_basic_data_fiber (E : LocalModels.Data2 A.M k) (h : ∀ v, A.isFiniteBasic (E.z v)) (p : ℚ × ℚ) : A.isFiniteBasic (E.eval2 p) := by
  by_cases hp : E.IsAdapted p
  · refine (finite_basic_h_fiber_of_ne_zero E h hp.1).of_step_range_subset fun a => Or.inr (Or.inr ⟨a, ?_⟩)
    rw [E.eval_step_eq_map hp]
    exact E.eval_generatedFamily_off_support _ hp
  · simpa [LocalModels.Data2.eval2, hp] using isFiniteBasic.topPath
theorem IntegralSupportData.exists_reduction_of_distinct_rows_mod (E : IntegralSupportData A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.mappedLift v 0 0 * E.mappedLift w 0 1 - E.mappedLift v 0 1 * E.mappedLift w 0 0) :
    ∃ E', E.IsReduction P E' := by
  refine ⟨⟨(Int.castRingHom (algClosureZMod P)).mapMatrix ∘ E.mappedLift, fun v => ?_, ?_, A.restrictValue P ∘ E.z,
    E.R, fun v => bounded_by_reduce P (E.int v)⟩,
    fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [Function.comp_apply, ← RingHom.map_det, E.one, map_one]
    exact one_ne_zero
  · intro v w hvw heq
    refine h hvw ((CharP.intCast_eq_zero_iff (algClosureZMod P) P _).1 ?_)
    simpa [sub_eq_zero] using heq
theorem red_sections_le (E : IntegralSupportData A k) (P : Nat.Primes) (E' : LocalModels.Data2 (A.res P).M k) (h : E.IsReduction P E')
    (e : ℕ) :
    A.red P (E.sectionSubmodule e) ≤ E'.sectionSubmodule e := by
  exact SupportReduction.red_sections_le E h e
end ArithmeticModel

namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) (C : ℝ)

def AdjustedSectionDegreeBound : Prop := ∀ {k} (E : IntegralSupportData A k) (ν : LocalPointData A) (e : ℕ), 2 * E.degree2 ≤ e →
  ∑ v, -d.adjustedD ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.adjustedDegree2 ν (E.sectionSubmodule e)
def SectionDegreeAndDefectBound : Prop := ∀ {k} (E : IntegralSupportData A k) (e : ℕ), e ≤ 2 * E.degree2 + 1 → 1 ≤ E.degree2 →
  ∑ v, -d.D (E.z v) - C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) ≤ d.deg (E.sectionSubmodule e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)) ∧
    ∀ P (E' : LocalModels.Data2 (A.res P).M k), E.IsReduction P E' → FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) ≤ δ P

private theorem quadratic_log_cost_mono {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  gcongr
  exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
theorem eventually_adjusted_section_bound : ∀ᶠ C in atTop, d.AdjustedSectionDegreeBound C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [SupportReduction.adjustedDegree_sections_large_degree E d ν he, quadratic_log_cost_mono hC E.H e]
private theorem weighted_section_defect_sum_le {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : IntegralSupportData A k) (hR : 1 ≤ E.degree2) {e : ℕ}
    (he : e ≤ 2 * E.degree2 + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (SupportReduction.jointJetMatrix E e) (SupportReduction.jointJetDomain E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by
  have := SupportReduction.degree_sections_lower_with_defects E d hR he s
  rw [Finset.sum_neg_distrib] at this
  linarith [d.nonpos _ (generated_sections_of_finite_basic E.toData2 E.fin e), quadratic_log_cost_mono hC E.H E.degree2]
theorem eventually_section_degree_defect_bound : ∀ᶠ C in atTop, d.SectionDegreeAndDefectBound C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.localDefect P (SupportReduction.jointJetMatrix E e) (SupportReduction.jointJetDomain E e),
    fun P => ENNReal.toReal_nonneg, weighted_section_defect_sum_le d hC E hR he,
    fun P E' h => SupportReduction.dim_sections_jump_le_localDefect E d h e⟩
  have := SupportReduction.degree_sections_lower_with_defects E d hR he ∅
  simp only [Finset.sum_empty, add_zero] at this
  linarith [quadratic_log_cost_mono hC E.H E.degree2]
theorem eventually_good_reduction_bound : ∀ᶠ C in atTop, d.GoodReductionBound C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨SupportReduction.reductionDefect E, SupportReduction.reductionDefect_nonneg E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => SupportReduction.norm_sq_eval_reduction E h hp hp',
      fun p hp => SupportReduction.dist_sq_reduce_eval_le E h hp⟩⟩
  refine (Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_right (SupportReduction.reductionDefect_le_sum_localDefect E d P)
    (Real.log_natCast_nonneg _)).trans ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j hj => by
    simp at hj; exact weighted_section_defect_sum_le d hC E (by omega) (by omega) s).trans ?_
  simp [mul_add]
end DegreeTheory
end AuxiliaryTheory
