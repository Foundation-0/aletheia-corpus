/- Reading edition
Identifies the zeroth coordinate with evaluation at (0,1), proves generation of support
intersections, and compares their degrees using generic fiber steps and a logarithmic
correction.
-/

module

public import P.ZeroEstimates.I.IntegralFibreStepsAndDegreeFormula
public import P.ZeroEstimates.M.MonomialComapsOfIntegralSupport

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

variable {A : ArithmeticModel} {k : ℕ}

theorem cast_coord_zero_eq_eval_row (e : ℕ) : intMatrixCast ℚ (LocalModels.coord2 ℤ e 0) = LocalModels.evalRow ((0 : ℚ), (1 : ℚ)) e := by
  ext u j
  by_cases h : (j : ℕ) = 0
  · simp [LocalModels.coord2, LocalModels.evalRow, h]
  · simp [LocalModels.coord2, LocalModels.evalRow, h, zero_pow h]

theorem jointVertexSub_generated (E : ArithmeticModel.IntegralSupportData A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.Generated (jointVertexSub E s n e) :=
  ArithmeticModel.generated_iInf fun v => ArithmeticModel.generated_map _ (ArithmeticModel.generated_sigma_tensor2 fun _ => (E.fin v).2 _)

theorem joint_vertex_score_le_steps_add_tail (d : DegreeTheory A) (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : IsCommonStepApproximation E s W) {N : ℕ} (hN : ∀ v, LocalModels.IsIntegerStep (E.z v) (N * s v)) (t : ℕ) :
    d.deg (jointVertexSub E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2 ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          d.deg ((E.eval2 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        d.deg (jointVertexSub E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := deg_le_partial_cells_add_trunc d (q := sg) (r := 3 * sg + 1) (by omega)
    (jointVertexSub_generated E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := shift_level_eq_sub E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have hDegreeEq : d.deg (truncateSub sg (jointVertexSub E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg (jointVertexSub E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, d.deg (cellClosure i (jointVertexSub E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg ((E.eval2 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := shift_level_eq_sub E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have hDegreeAux := map_eval_row_sections_eq_generic_fiber_step E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [cellClosure, ArithmeticModel.mapIntMatrix, hte, cast_coord_zero_eq_eval_row, hDegreeAux]
    congr 2
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [hDegreeEq, Finset.sum_congr rfl hgr] at key
  push_cast at key ⊢
  linarith

end ZeroEstimates
