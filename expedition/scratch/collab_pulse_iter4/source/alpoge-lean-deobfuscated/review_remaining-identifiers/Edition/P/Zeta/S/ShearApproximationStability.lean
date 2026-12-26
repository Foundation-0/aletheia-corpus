/- Reading edition
Shows that transformed shear families at ordered radii preserve controlled approximation
with additional error 4o′ + 10/t under the stated filtering hypotheses.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.C.ChartFiberAverageEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem controlled_approx_transformed_shear {w : ZeroEstimates.Setup2} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)] {k : ℕ}
    {ν : Fin k → ℤ} (hν : Function.Injective ν) (ha : e.AdmissibleScale a q) (wi : ℤ) (hk : 0 < k)
    (hCoeffBound15 : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) {t : ℝ≥0} {R' R'' : ℕ}
    {y y' : StructuralData w (Box q)} {o' d : ℝ} (ht : 0 < t) (hR : R' ≤ R'')
    (hy : ∀ v, HasUniformBoundedApproximation (e.transformedFamily2 (ν v) y) (R' / t) o') (hy' : ∀ v, HasUniformBoundedApproximation (e.transformedFamily2 (ν v) y') (R'' / t) o')
    (hd : ControlledApprox y y' d) :
    ControlledApprox (e.transformedShearFamily hν wi t R' ha y) (e.transformedShearFamily hν wi t R'' ha y') (d + 4 * o' + 10 / t) := by
  have hcp : admissiblePoint ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v h => hCoeffBound15 v ?_⟩
    linear_combination h
  have h1 := averaged_close_of_radius_le hν hcp hk ht hR (fun v => e.transformedFamily2 (ν v) y) hy
  have hCopyColoringPair : ∀ v, ControlledApprox (e.transformedFamily2 (ν v) y) (e.transformedFamily2 (ν v) y') d := fun v =>
    (hd.comap2 (e.shear_matrix_balanced (ν v))).reweight 1 (e.shearCarryIndicator (ν v))
  have h2 := ControlledApprox.averagedStructuralData hν hcp hk ht R'' hCopyColoringPair
  have h3 : ControlledApprox (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.transformedFamily2 (ν v) y)
      (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => e.transformedFamily2 (ν v) y') (d + 4 * o' + 10 / t) := by
    intro X hX
    have hFourDivTNonneg : (0 : ℝ) ≤ 4 / (t : ℝ) := div_nonneg (by norm_num) t.2
    have := (dist_triangle _ _ _).trans (add_le_add (h1 X hX) (h2 X hX))
    have hTenDivTSplit : (10 : ℝ) / t = 4 / t + 2 / t + 4 / t := by ring
    linarith
  exact ((h3.comap2 (e.ex_balanced ha wi)).reweight 1 (e.rescalingCarryClass a wi)).doubleReweightAndCut 1 e.nonLowerPart e.maskedBox

end ZetaTheory.WeightedStepFiberCompatibility
