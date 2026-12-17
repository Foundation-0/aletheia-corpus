/- Reading edition
Shows that specialization preserves zero and one indicators and uses coordinate witnesses
to establish linear independence of the corresponding rows.
-/

import P.Vojta.G.GermMatrixTransferInterfaces

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer

namespace CoordinateRowIndependence

theorem val_ite_one_zero {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) (p : Prop) [Decidable p] :
    z.val (if p then (1 : K) else 0) = if p then 1 else 0 := by
  split_ifs
  · simp only [ArithmeticCore.V.RationalPoint2.val, z.A.one_mem, ↓reduceDIte]
    exact z.φ.map_one
  · simp only [ArithmeticCore.V.RationalPoint2.val, z.A.zero_mem, ↓reduceDIte]
    exact z.φ.map_zero

end CoordinateRowIndependence

theorem coordinate_rows_linearIndependent : CoordinateRowIndependence := by
  intro F _ 𝒢 κ γ e y he hy
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨l, hl⟩ := hy i
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row, Germ.derivationEvalMatrix,
    Matrix.of_apply, Function.comp_apply, hl, 𝒢.dual, he.eq_iff, CoordinateRowIndependence.val_ite_one_zero] at h
  simpa [he.eq_iff, hi] using h

end ArithmeticCore.V.AtlasAssembly.GermBounds.MatrixTransfer
