/- Reading edition
Bounds binary entropy by three times √x on [0, 1/2], derives a conditional entropy bound
of 2u, and shows admissible scale data persists when the exponent parameter decreases.
-/

module
public import P.AuxiliaryBounds.F.FieldCopySumsOverGaloisTwists
public import P.AuxiliaryBounds.H.HarmonicBalanceAndApproximationTransport
public import P.AuxiliaryBounds.I.InfiniteDepthScaleMonotonicity
public import P.AuxiliaryBounds.B.BinaryEntropySqrtBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace ZeroEstimates.Field.EntropyBounds

theorem bin_entropy_le_three_mul_sqrt2 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := ZeroEstimates.mul_log_inv_le_two_sqrt h0
  have hb := ZeroEstimates.one_sub_mul_log_inv_le (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem conditionalEntropy_le_two_mul {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ u ^ 4)
    (hMulLe62 : x * T ≤ u ^ 2) : ZeroEstimates.entropyScale x T ≤ 2 * u := by
  unfold ZeroEstimates.entropyScale
  have hb := bin_entropy_le_three_mul_sqrt2 h0 h12
  have hsx : √x ≤ u ^ 2 := by
    rw [show u ^ 2 = √((u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 2 * u = √((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

end ZeroEstimates.Field.EntropyBounds

namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AdmissibleScale.mono39 {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet} {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling}
    {g : ExtendedGridPoint} {p₀ : Place2 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.AdmissibleScale w c' sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPowLe : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hOneLeT hcc
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) h.compat13.1.2.2.2.1
  have hOneLeBetaMulT : 1 ≤ g.β * sc.T := by nlinarith
  have hBetaTPowLe : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaMulT hcc
  exact { h with
    compat13 := ⟨ZeroEstimates.ScalingGridBounds.mono hcc h.compat13.1, ZeroEstimates.Field.Quantitative2.Setup2.HasWitnessAtScale.mono_exponent w h.compat13.2 hOneLeT hcc⟩
    hPowerLower5 := le_trans hTPowLe h.hPowerLower5
    hScaleLeModulusPow := le_trans (mul_le_mul_of_nonneg_left hBetaTPowLe (pow_nonneg sc.hYNonneg3 _)) h.hScaleLeModulusPow }

end ZeroEstimates.Field.ChainGluingData
