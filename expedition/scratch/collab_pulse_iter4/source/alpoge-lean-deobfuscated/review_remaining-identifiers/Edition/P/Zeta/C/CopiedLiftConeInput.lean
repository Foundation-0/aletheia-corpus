/- Reading edition
Shows that saturated lifts of copied colorings inherit the stage input property with
radius, depth and error parameters adjusted by o, 3δ and 1/t terms.
-/

module

public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.Zeta.S.SaturatedFamilyApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem copy_lift_cone_input {w : ZeroEstimates.Setup2} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {t : ℝ≥0} (ht : 1 ≤ t) {R' : ℕ} {y : StructuralData w (Box q)} {R D o z S S₁ deltaR : ℝ}
    (hr : TransferCertificate.ApproxRegime S S₁ deltaR) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : HasUniformPathApproximation y R D o)
    (hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * deltaR) + 4 ≤ R')
    (X₀ : SampleDomain → Box q) (hXZero2 : Uniform2 X₀) :
    ∃ (vectors : Fin k → w.A.M.F) (hz : ∀ v, LocalModels.IsIntegerStep (vectors v) R'), (∀ v, w.A.isFiniteBasic (vectors v)) ∧
      (∀ v, w.d.D (vectors v) ≤ t * (D + S₁ ^ 6 * Real.log S)) ∧
      (∀ v, dist (vectors v) (t • (e.transformedFamily2 (ν v) y).Y X₀) ≤ t * (o + 3 * deltaR) + 4) ∧
      ∀ pt : ℤ × ℤ, admissiblePoint ν pt →
        HasUniformPathApproximation (averagedStructuralData hν pt t R' fun v => e.transformedFamily2 (ν v) y) (R' / t + o + 3 * deltaR + 5 / t)
          (w.d.D ((chartData hν vectors R' hz).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 3 * deltaR + 10 / t) := by
  obtain ⟨vectors, hzI, hfin, hDNe, hdist, hPointEstimate⟩ := exists_saturated_approx_inputs hk hν ht (R₀ := R')
    (z := fun v => e.transformedFamily2 (ν v) y) (fun v => witt_inputs_shear_reweight e (ν v) hr hq hz hM hR hD h)
    (le_of_eq_of_le (by ring) hR') X₀ hXZero2
  refine ⟨vectors, hzI, hfin, hDNe, hdist, fun pt hPtMem => ?_⟩
  have e1 : (R' : ℝ) / t + o + 3 * deltaR + 5 / t = R' / t + (o + 3 * deltaR) + 5 / t := by ring
  rw [e1]
  exact hPointEstimate pt hPtMem

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
