/- Reading edition
Proves the height bound for complex structure matrix entries with an explicit factorial
constant depending on the squared dimension.
-/

import P.PureShimura.C.ComplexStructureAlgebraicBound
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.P.PeriodMapEffectiveStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
namespace PureShimura2.SubdataAndModularForms
open Matrix
theorem complex_entry_height_bound_holds : complexStructureEntryHeightBound := by
  intro m
  refine ⟨(m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2), ?_⟩
  intro Q A U B hQ hAProp hUProp hU
  classical
  obtain ⟨b, hbSub, hSpanEq, hli⟩ := exists_linearIndependent ℝ (Siegel2.intMatrixToReal2 '' U)
  have : Finite b := hli.finite
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ m * m := by
    have := hli.fintype_card_le_finrank
    rwa [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at this
  have hex : ∀ k : b, ∃ u, u ∈ U ∧ Siegel2.intMatrixToReal2 u = k.1 := fun k => hbSub k.2
  choose w hWMem11 hwk using hex
  have hIndep : LinearIndependent ℝ (fun k : b => (w k).map (Int.cast : ℤ → ℝ)) := by
    have e : (fun k : b => (w k).map (Int.cast : ℤ → ℝ)) = ((↑) : b → SquareMatrix m ℝ) := funext fun k => hwk k
    rw [e]; exact hli
  have hASpan : A ∈ Submodule.span ℝ (Set.range ((↑) : b → SquareMatrix m ℝ)) := by
    rw [Subtype.range_coe, hSpanEq]; exact hUProp
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hASpan
  have hA : ∑ k, t k • (w k).map (Int.cast : ℤ → ℝ) = A := by
    rw [← ht]; apply Finset.sum_congr rfl; intro k _; rw [← hwk k]; rfl
  obtain ⟨D, hD0, hDProp, hfin⟩ := exists_denominator_bounds Q A hQ hAProp B w t hA hIndep
    (fun k => (hU _ (hWMem11 k)).1) (fun k l => (hU _ (hWMem11 k)).2.1 _ (hWMem11 l)) (fun k => (hU _ (hWMem11 k)).2.2)
  obtain ⟨hb1, hb2⟩ := factorial_bounds_le_pow m B (Fintype.card b) hcard
  refine ⟨D.natAbs, Int.natAbs_pos.mpr hD0, ?_, fun i j => ?_⟩
  · have h := hDProp
    rw [← Int.natCast_natAbs] at h
    exact le_trans (by exact_mod_cast h) hb1
  · obtain ⟨hint, hσ⟩ := hfin i j
    have hdc : ((D.natAbs : ℕ) : ℂ) = (D : ℂ) ∨ ((D.natAbs : ℕ) : ℂ) = -(D : ℂ) := by
      rcases Int.natAbs_eq D with h | h
      · left; rw [← Int.cast_natCast, ← h]
      · right
        have h' : ((D.natAbs : ℕ) : ℤ) = -D := by omega
        rw [← Int.cast_natCast, h', Int.cast_neg]
    have hExpBound : Real.exp (((((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2) : ℕ)) : ℝ) *
        Real.log ((B : ℝ) + 2)) = (((B + 2) ^ ((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2)) : ℕ) : ℝ) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]; push_cast; ring
    have hz : IsIntegral ℤ (((D.natAbs : ℕ) : ℂ) * (Complex.I * (A i j : ℂ))) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (((D.natAbs : ℕ) : ℂ) * (Complex.I * (A i j : ℂ)))‖ ≤
          Real.exp (((((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2) : ℕ)) : ℝ) *
            Real.log ((B : ℝ) + 2)) := by
      refine ⟨?_, fun σ => ?_⟩
      · rcases hdc with h | h
        · rw [h]; exact hint
        · rw [h, neg_mul]; exact hint.neg
      · have hn : ‖σ (((D.natAbs : ℕ) : ℂ) * (Complex.I * (A i j : ℂ)))‖ =
            ‖σ ((D : ℂ) * (Complex.I * (A i j : ℂ)))‖ := by
          rcases hdc with h | h
          · rw [h]
          · rw [h, neg_mul, map_neg, norm_neg]
        rw [hn, hExpBound]
        exact le_trans (hσ σ).1 (by exact_mod_cast hb2)
    exact ⟨hz, fun σ => (hσ σ).2⟩
end PureShimura2.SubdataAndModularForms
