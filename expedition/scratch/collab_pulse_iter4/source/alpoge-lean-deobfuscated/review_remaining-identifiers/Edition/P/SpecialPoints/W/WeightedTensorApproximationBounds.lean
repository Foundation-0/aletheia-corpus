/- Reading edition
Combines tensor identities, field estimates and matrix bounds to obtain a quantitative
equivariant approximation result for reindexed data.
-/

import P.SpecialPoints.H.HeightBlocksVersusExplicitBounds
import P.SpecialPoints.P.PatchGluingAssembly
import P.SpecialPoints.A.AckermannBoundsForAlgebraicity
import P.SpecialPoints.A.AlgebraicityAndSpreadTransfer
import P.PureShimura.S.SublevelMeasureDoublingBounds
import P.PureShimura.T.ThetaLocalApproximationConstants
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.C.CongruenceInvarianceAndUniversalExponent

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.WeightedTensor.EquivariantApproximation
open Matrix PureShimura2 PureShimura2.SubdataAndModularForms PureShimura2.ModularFunctionBounds.Std
open W (realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension)

theorem genericFiberMap {m n : ℕ} {ι : Matrix (Fin m) (Fin n) ℚ} {a b : Matrix (Fin m) (Fin m) ℚ} {a' b' : Matrix (Fin n) (Fin n) ℚ} (h : a * ι = ι * a')
    (k : b * ι = ι * b') : (1 + a + (1 + b)) * ι = ι * (1 + a' + (1 + b')) := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h, k]
theorem map_rat_cast_one_add_one_add {m : ℕ} (a b : Matrix (Fin m) (Fin m) ℚ) : (1 + a + (1 + b)).map (Rat.cast : ℚ → ℝ) = 1 + a.map Rat.cast + (1 + b.map Rat.cast) :=
  show (Rat.castHom ℝ).mapMatrix _ = _ by simp only [map_add, map_one]; rfl
theorem scaled_succ_sq_le_fourth_pow {n R : ℕ} (l : n ≤ R) (r : 65536 ≤ R) : 8192 * (n + 1) ^ 2 ≤ R ^ 4 :=
  calc _ ≤ 8192 * (2 * R) ^ 2 := by gcongr; omega
    _ = 32768 * 1 * R ^ 2 := by ring
    _ ≤ R * R * R ^ 2 := by gcongr <;> omega
    _ = R ^ 4 := by ring
theorem model_bound_of_growth_and_coordinates (tensor2 : ModelDimensionFormula) (sp : TorusRealizesGoodSet.ZeroEstimates) (quarterMin : ModularFunctionBounds.BoundedCenterConfiguration) {η : ℝ} (hBaseCase7 : 0 < η) {D₀ : Datum2} {y₀ t₀} (C : SubdataAndModularForms.CutOutInWeight2 D₀ y₀ t₀) {n R : ℕ} (b : PureShimuraBounds2.ScaleAtLeast65536 R)
    (s : ((transport2 D₀ y₀ t₀).conj2 ((Condition n).conj2 (Lower η))).p R) (D : Datum2) (ι X t) (a : isIrreducibleDatum D) (l : D.n ≤ n) (u : AdmissibleExtension D₀ D ι X X) (v : W.ExponentVector D ι t₀ t) :
    archimedeanSum (A 1 (A 1 R)) η D (reindexRat ι y₀) fun i => realSquareMatrix (t i) := by
  obtain ⟨_, _, -, quarterMin⟩ := quarterMin D₀ y₀ t₀ C n
  obtain ⟨-, ⟨hy, -⟩, hScaled, hTagCap⟩ := quarterMin D ι X t a l u v
  have r : 65536 ≤ R := b
  have r1 : R ≤ A 1 R := Setup6.standardProductBasis le_rfl
  have l' : D.n ≤ R := l.trans s.2.1
  have m := TorusRealizesGoodSet.PolynomialFiberBounds.bounded_annihilator_transfer D₀ D ι X X _ (1 + t₀ 0 + (1 + t₀ 1)) (1 + t 0 + (1 + t 1)) u (genericFiberMap (v 0).1 (v 1).1)
    (fun ω k => (genericFiberMap ((v 0).2 ω k).symm ((v 1).2 ω k).symm).symm) (TorusRealizesGoodSet.sum_of_involutions_algebraic t₀ b (datum_bound_iff.1 s.1.1.1).2.1.1 fun k i j =>
        ⟨(s.1.2.2 k i j).2, (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (s.1.2.2 k i j).1)⟩)
  rw [show realSquareMatrix (1 + t 0 + (1 + t 1)) = 1 + realSquareMatrix (t 0) + (1 + realSquareMatrix (t 1)) from map_rat_cast_one_add_one_add _ _] at m
  exact sp D _ _ η _ _ (TorusRealizesGoodSet.Reduction27.hNormHeight2 tensor2 _ _ (le_trans (scaled_succ_sq_le_fourth_pow l' r) (show R ^ 4 ≤ A 1 R from Setup6.scale2 (j := 0) b le_rfl (le_trans (by norm_num) r))))
    (fun i => let k := realInvolution_of_equivariant (hTagCap i).1 (hTagCap i).2.1; ⟨k.1, k.2, (hTagCap i).2.2.1, hy⟩) hScaled m ((inv_mul_cancel₀ hBaseCase7.ne').ge.trans
      (mul_le_mul_of_nonneg_right (((le_abs_self _).trans s.2.2).trans (Nat.cast_le.2 r1)) hBaseCase7.le)) (TorusRealizesGoodSet.iterExp_le_ackermann (by omega))
theorem exponent_arith_bound (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (tr : HasPairedFlagTransfer) (tensor2 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (ha : liftStatement) (selectByKeyOrder : latticePointPackingBound) : TorusRealizesGoodSet.ZeroEstimates :=
  TorusRealizesGoodSet.exponent_arith_bound cn height_bound_of_offdiag tr tensor2 gp ha TorusRealizesGoodSet.auxiliary_bound_of_function_estimate TorusRealizesGoodSet.vanishing_of_lattice_translates (SubdataAndModularForms.Reduction27.nsmul_eq_zero_of_mem_kernel tensor2 gp selectByKeyOrder)

end PureShimuraBounds2.WeightedTensor.EquivariantApproximation
