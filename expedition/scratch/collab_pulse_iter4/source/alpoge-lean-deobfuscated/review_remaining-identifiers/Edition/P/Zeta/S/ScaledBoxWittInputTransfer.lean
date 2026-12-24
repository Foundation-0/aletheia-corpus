/- Reading edition
Transfers Witt polynomial input bounds to a transformed graded family on a scaled box,
with explicit increases in all three parameters.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.P.PathApproximationStability
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem witt_inputs_scaled_box_transfer {w : ZeroEstimates.Setup2} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)]
    (ha : e.AdmissibleScale a q) (hALeTwo2 : a ≤ 2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) {t : ℝ≥0}
    {R' : ℕ} {y : StructuralData w (Box q)} {R₁ D₁ hOrbitAux z S S₁ deltaR : ℝ} (hr : TransferCertificate.ApproxRegime S S₁ deltaR)
    (hqa : ∀ α, Real.log (e.scaledModuli a q α) ≤ z) (hz : 1 ≤ z) (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hσ1 : 1 ≤ Fintype.card σ)
    (hR : R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D₁ + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9)
    (h : HasUniformPathApproximation (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.transformedFamily2 (ν v) y) R₁ D₁ hOrbitAux) :
    HasUniformPathApproximation (e.transformedShearFamily hν wi t R' ha y) (R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D₁ + 10 * S₁ ^ 6 * Real.log S) (hOrbitAux + 20 * deltaR) := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hBase3
  have hSOnePos : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have hOneLeSOneDeltaR : 1 ≤ S₁ * deltaR := by
    have := hr.lo_le2
    rw [div_le_iff₀ hSOnePos] at this
    linarith
  have hDeltaRPos : 0 < deltaR := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hHundredLe7])
  have hLogS1Ge : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hSOnePos]
    linarith [Real.exp_one_lt_d9]
  set sg := Real.sqrt (Fintype.card σ * z) with hsg
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have hOneLeCardMulZ : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hsq : sg ^ 2 = (Fintype.card σ : ℝ) * z := Real.sq_sqrt (by linarith)
  have hOneLeSg : 1 ≤ sg := Real.one_le_sqrt.mpr hOneLeCardMulZ
  have hSgLe : sg ≤ S₁ := by nlinarith
  have hLogRatioLeTwiceLogSOne : Real.log (sg / deltaR) ≤ 2 * Real.log S₁ := by
    have h1 : sg / deltaR ≤ S₁ * S₁ := by
      rw [div_le_iff₀ hDeltaRPos]
      nlinarith
    calc Real.log (sg / deltaR) ≤ Real.log (S₁ * S₁) :=
          Real.log_le_log (div_pos (by linarith) hDeltaRPos) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul hSOnePos.ne' hSOnePos.ne']; ring
  have hg : 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / deltaR)) + 1 ≤ 60 * sg * Real.log S₁ + 1 := by
    rw [NNReal.coe_one, mul_one]
    nlinarith
  have hOneLeSgLogSOne : 1 ≤ sg * Real.log S₁ := by nlinarith
  have hcard : Real.log (Fintype.card (Box (e.scaledModuli a q))) ≤ sg ^ 2 := by
    rw [hsq, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod fun α _ => by exact_mod_cast (NeZero.ne (e.scaledModuli a q α))]
    calc ∑ α, Real.log (e.scaledModuli a q α : ℝ) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqa α
      _ = (Fintype.card σ : ℝ) * z := by simp [Finset.sum_const, Finset.card_univ]
  have hBoxNondegSpec : ∀ {Φ : Type} [Fintype Φ] (φ : Box (e.scaledModuli a q) → Φ) (X : SampleDomain → Box (e.scaledModuli a q)), Uniform2 X →
      H (fun o => φ (X o)) ≤ sg ^ 2 := fun φ X hX =>
    (AuxiliaryTheory.PrimeCoordinates.entropy_le_of_measurable hX.1 fun ω ω' h => by rw [h]).trans
      ((ZeroEstimates.entropy_le_log_card hX.1).trans hcard)
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by rw [NNReal.coe_one]; linarith
  set g := 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / deltaR)) + 1 with hgDef
  have hSOnePowLogNonneg : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h1 := pathApprox_comap (e.ex_balanced ha wi) h
  have h2 := pathApprox_reweight hr 1 hρ (e.rescalingCarryClass a wi) hOneLeSg hSgLe (hBoxNondegSpec _) (by linarith) (by linarith) h1
  have h3 := pathApprox_reweight hr 1 hρ e.nonLowerPart hOneLeSg hSgLe (hBoxNondegSpec _) (by linarith) (by linarith) h2
  have h4 := pathApprox_reweight hr 1 hρ e.maskedBox hOneLeSg hSgLe (hBoxNondegSpec _) (by linarith) (by linarith) h3
  have h5 := pathApprox_smoothing hr 1 hρ hOneLeSg hSgLe hcard (by linarith) (by linarith) (by linarith) h4
  refine pathApprox_mono h5 (by linarith) (by linarith) ?_
  rw [NNReal.coe_one]
  linarith

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
