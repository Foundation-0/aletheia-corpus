import AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeDeterminantBound.Statements

noncomputable section
namespace AbcNumberFields.Relative
open NumberField Module

theorem columnSum : ColumnSum := by
  classical
  intro F L _ _ _ _ below m f exists_place_above₆ hf
  choose t ht hsum using exists_place_above₆
  have hsupp : Function.support (fun W => (m W : ℝ) * f (below W)) ⊆ ↑(hf.toFinset.biUnion t) := by
    intro W hW
    have hne : f (below W) ≠ 0 := right_ne_zero_of_mul hW
    rw [Finset.coe_biUnion]
    exact Set.mem_biUnion (hf.mem_toFinset.2 hne) ((ht _ W).2 rfl)
  have hdisj : (↑hf.toFinset : Set (FinitePlace F)).PairwiseDisjoint t := by
    intro v _ v' _ hvv'
    rw [Function.onFun, Finset.disjoint_left]
    intro W h h'
    exact hvv' (((ht v W).1 h).symm.trans ((ht v' W).1 h'))
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset f (fun v hv => hf.mem_toFinset.2 hv),
    Finset.sum_biUnion hdisj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcast : (finrank ℚ F : ℝ) * ∑ W ∈ t v, (m W : ℝ) = finrank ℚ L := by
    exact_mod_cast hsum v
  rw [Finset.sum_congr rfl fun W hW => by rw [(ht v W).1 hW], ← Finset.sum_mul, ← mul_assoc, hcast]

end AbcNumberFields.Relative
