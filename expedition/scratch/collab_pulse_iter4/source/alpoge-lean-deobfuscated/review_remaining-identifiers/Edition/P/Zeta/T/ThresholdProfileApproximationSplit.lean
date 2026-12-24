/- Reading edition
Splits profiles into their truncations at θ and excesses above θ, increasing the
approximation budget by S³⁰ and the error by 1/S.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.W.WeightCalculusForApproximations
public import P.Zeta.J.JointResidueDecomposition
public import P.Zeta.S.SplitProfileShiftChains
public import P.Zeta.S.SplitProfileDistanceTransfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem HasUniformApprox.split {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.SizeParams ω S n q) (hq' : w.SizeParams ω S n q') (hqScaledLe : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (hEventually17 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2) (h : HasUniformApprox w ω S n a q B e) :
    HasUniformApprox w ω S n (fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ)
        (fun α j μ => a P (α, i.2) j μ - θ) i.1) (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.Support2 ω := hreg.2.1
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    have h0 : (0 : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := Nat.cast_nonneg _
    linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, hIndep, hSplitSpec, hDetermined, hXI, hIX⟩ := Split2.exists_indep_local_pair (D := w.D) q q'
  have hZNondeg : Uniform2 Z := (nondegenerate_pair_iff.1 hIndep).1
  have hXPrimeNondeg : Uniform2 X' := (nondegenerate_pair_iff.1 hIndep).2.1
  have hst' := ProfileSplitting.uniform_bounds_split_profiles ha hσ θ
  refine DigitLifting.hasUniformApprox_of_weighted hst' hω (X := fun γ o => Split2.pairFamily Z X' γ o) (Split2.nondegenerate_pairFamily hIndep) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, hPairSpec, hPairBound⟩ :=
    h (fun α o => shiftByElement (w.galoisConjugateBasis 1) (Z o α) (lift2 (w.galoisConjugateBasis 1) (X' o α))) (Split2.nondegenerate_shiftByElement (w.galoisConjugateBasis 1) hIndep)
  have hSplitZ := Split2.entropy_and_log_card_le hZNondeg hS0.le (fun α => (hq α).1) hcard
  have hSplitXPrime := Split2.entropy_and_log_card_le hXPrimeNondeg hS0.le (fun α => (hq' α).1) hcard
  have hEntropyI : H (restrictTo I) ≤ S ^ 2 := (entropy_le_of_measurable hZNondeg.1 hDetermined).trans hSplitZ.1
  have hEntropyIPrime : H (restrictTo I') ≤ S ^ 2 := (entropy_le_of_measurable hXPrimeNondeg.1 hIX).trans hSplitXPrime.1
  obtain ⟨y, hy, hYSpec⟩ := w.exists_rat_four_term_approx hreg hy₀ hB hZNondeg.1 hXPrimeNondeg.1 hSplitZ.1 hSplitXPrime.1 hEntropyI hEntropyIPrime hθ hTS.le
  have key := fun P (hP : P ∈ ω.S) =>
    ProfileSplitting.dist_approx_le_of_growth_scale hreg ha hσ hq hq' hqScaledLe hEventually17 hθ hTS hd hIndep hSplitSpec hDetermined hXI hIX hPairBound y hP
  choose! E hE hClosed4 using key
  refine w.rational_approx_of_local_closeness hreg
    (ProfileSplitting.shift_chain_split_profiles hreg ha hσ θ hq hq' hqScaledLe hEventually17 hIndep) hy le_rfl E hE hf₀
    (by linarith) hPairSpec ?_
  exact PrimeWeights2.ForMostGoodPrimes.mono ω hYSpec le_rfl fun P hP hg => hClosed4 P hP hg


end ZetaTheory.GridApproximation
