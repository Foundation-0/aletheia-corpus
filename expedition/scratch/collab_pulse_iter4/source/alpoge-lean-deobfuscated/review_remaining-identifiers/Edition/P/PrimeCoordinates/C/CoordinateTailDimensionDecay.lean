/- Reading edition
Defines a coordinate tail subspace from an integer grading, compares it with upper and
lower tails, bounds its dimension by a multiple of the upper tail, and shows it becomes
arbitrarily small.
-/

module
public import P.PrimeCoordinates.S.SignedGradedUnipotentFamilies

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem dim_finset_sup_le {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, FiniteRankModel.size2 (A j) ≤ c) : FiniteRankModel.size2 (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FiniteRankModel.dim_bot]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [FiniteRankModel.dim_sup_le_add (A j) (s.sup A), h j]

namespace GradedSL2Data
variable (S : GradedSL2Data M) (N : ℕ)

def upperTailAggregate : M.Sub Unit := ⨆ i, ((S.toIntegerGrading.upperTail N).mapEnd (S.u 1)).mapEnd (S.π i)

theorem coordinateTail_eq_upper : S.upperTailAggregate N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, endoRange (S.U m * S.π l) := by
  rw [upperTailAggregate, S.toIntegerGrading.upper_tail_eq_graded_span, S.upper_signed_family.proj_span_eval_one_eq_coeff_span]

theorem coordinateTail_eq_lower : S.upperTailAggregate N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, endoRange (S.V m * S.π l) := by
  rw [upperTailAggregate, S.join, S.toIntegerGrading.lower_tail_eq_graded_span, S.lower_signed_family.proj_span_eval_one_eq_coeff_span]

theorem coordinateTail_invariant [Infinite K] : S.BoundedTensorSublattice (S.upperTailAggregate N) := by
  have hU := S.upper_signed_family.coeff_span_stable (Set.Ici (N : ℤ))
  have hV := (S.lower_signed_family.coeff_span_stable (Set.Iio (-N : ℤ))).2
  exact ⟨fun i => S.coordinateTail_eq_upper N ▸ hU.1 i, fun l => ⟨S.coordinateTail_eq_upper N ▸ hU.2 l, S.coordinateTail_eq_lower N ▸ hV l⟩⟩

theorem upperTail_le_coordinateTail : S.toIntegerGrading.upperTail N ≤ S.upperTailAggregate N := by
  rw [coordinateTail_eq_upper]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Ici.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.U_zero, one_mul]

theorem lowerTail_le_coordinateTail : S.toIntegerGrading.lowerTail (-N) ≤ S.upperTailAggregate N := by
  rw [coordinateTail_eq_lower]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Iio.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.vertical_zero, one_mul]

theorem dim_lowerTail_eq_upperTail (i : ℤ) : FiniteRankModel.size2 (S.toIntegerGrading.lowerTail (-i)) = FiniteRankModel.size2 (S.toIntegerGrading.upperTail i) := by
  rw [← dim_endoMap_unit (S.lower_signed_family.scaleParameter 1), ← dim_endoMap_unit (S.upper_signed_family.scaleParameter 1) (S.toIntegerGrading.upperTail i)]
  exact congrArg FiniteRankModel.size2 (S.join i).symm

theorem dim_coordinateTail_le : FiniteRankModel.size2 (S.upperTailAggregate N) ≤ (2 * N + 2) * FiniteRankModel.size2 (S.toIntegerGrading.upperTail N) := by
  set P := (S.toIntegerGrading.upperTail N).mapEnd (S.u 1)
  have hP : ∀ i, FiniteRankModel.size2 (P.mapEnd (S.π i)) ≤ FiniteRankModel.size2 (S.toIntegerGrading.upperTail N) := fun i =>
    (FiniteRankModel.dim_endoMap_le _ _).trans (FiniteRankModel.dim_endoMap_le _ _)
  have le : S.upperTailAggregate N ≤ S.toIntegerGrading.upperTail N ⊔ S.toIntegerGrading.lowerTail (-N) ⊔
      (Finset.Ico (-N : ℤ) N).sup fun i => P.mapEnd (S.π i) := by
    refine iSup_le fun i => ?_
    by_cases h₁ : (N : ℤ) ≤ i
    · exact le_sup_of_le_left (le_sup_of_le_left ((endoMap_le_endoRange _ _).trans (S.toIntegerGrading.range_proj_le_upperTail h₁)))
    by_cases h₂ : i < -N
    · exact le_sup_of_le_left
        (le_sup_of_le_right ((endoMap_le_endoRange _ _).trans (S.toIntegerGrading.range_proj_le_lowerTail h₂)))
    exact le_sup_of_le_right
      (Finset.le_sup (f := fun i => P.mapEnd (S.π i)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  have card : ((Finset.Ico (-N : ℤ) N).card : ℝ) = 2 * N := by
    rw [Int.card_Ico, show ((N : ℤ) - -N).toNat = 2 * N by omega]
    push_cast
    ring
  calc FiniteRankModel.size2 (S.upperTailAggregate N) ≤ _ := FiniteRankModel.dim_mono le
    _ ≤ FiniteRankModel.size2 (S.toIntegerGrading.upperTail N) + FiniteRankModel.size2 (S.toIntegerGrading.lowerTail (-N)) +
        (Finset.Ico (-N : ℤ) N).card * FiniteRankModel.size2 (S.toIntegerGrading.upperTail N) :=
      (FiniteRankModel.dim_sup_le_add _ _).trans (add_le_add (FiniteRankModel.dim_sup_le_add _ _) (dim_finset_sup_le _ _ hP))
    _ = _ := by rw [card, S.dim_lowerTail_eq_upperTail]; ring

theorem exists_coordinateTail_dim_le {ε : ℝ} (hε : 0 < ε) : ∃ N, FiniteRankModel.size2 (S.upperTailAggregate N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    ((S.toIntegerGrading.mul_dim_upperTail_tendsto_zero.const_mul 4).eventually (ge_mem_nhds (by rwa [mul_zero])))).exists
  refine ⟨N, (S.dim_coordinateTail_le N).trans (le_trans ?_ h₂)⟩
  have : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  nlinarith [mul_nonneg (sub_nonneg.2 this) (FiniteRankModel.dim_nonneg (S.toIntegerGrading.upperTail N))]
end GradedSL2Data
end AuxiliaryTheory.PrimeCoordinates
