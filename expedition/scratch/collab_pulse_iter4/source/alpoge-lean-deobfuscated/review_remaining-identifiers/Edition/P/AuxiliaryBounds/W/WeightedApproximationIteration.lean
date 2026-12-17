/- Reading edition
Iterates threshold updates and midpoint averaging to obtain weighted approximation bounds,
then converts the paired approximation to a single modulus with explicit additional cost.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldBranchingData
public import P.AuxiliaryBounds.T.ThresholdIterationProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem layered_bound_zero (w : Setup2 L) (ω : PrimeWeights2) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : Fin 2 → SampleDomain → 𝓞 L) :
    w.HasWeightedApprox ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (Ext.IsRat.topPath).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hz : w.toBase5.coneSum2 P n ((0 : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0) P) E = 0 := w.toBase5.conePoint_zero_profile P h7 hE.1
  rw [hz]
  change norm2 (w.reduce2 P 0) ≤ 0
  unfold Setup2.reduce2
  split_ifs
  · rw [(LocalExpansionData.degree_reduce _ _ 0).2, normOf_zero]
  · rw [normOf_zero]

private theorem layered_bound_mono {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0}
    {V : Fin 2 → SampleDomain → 𝓞 L} {B B' e e' : ℝ} (h : w.HasWeightedApprox ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.HasWeightedApprox ω S n a V B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono le_rfl hB, hf, hs.trans he, hd⟩

theorem Setup2.iterate_layered_bound (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {V : Fin 2 → SampleDomain → 𝓞 L} {γ : ℝ → ℝ} (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, thresholdProfile γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.midpointAveragingStep ω S G n V)
    (hStepDistLe : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.HasWeightedApprox ω S n (fun _ => ![thresholdProfile γ e r, thresholdProfile γ e r]) V B e' →
        w.HasWeightedApprox ω S n (fun _ => ![upperThreshold2 γ e (thresholdProfile γ e r), lowerThreshold2 e (thresholdProfile γ e r)]) V (B + h) (e' + 2 / S)) :
    w.HasWeightedApprox ω S n (fun _ => ![thresholdProfile γ e N, thresholdProfile γ e N]) V (N * (h + S ^ 30)) (4 * N / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hT : 0 ≤ h + S ^ 30 := add_nonneg hh (pow_nonneg hS.le 30)
  have key : ∀ r, r ≤ N →
      w.HasWeightedApprox ω S n (fun _ => ![thresholdProfile γ e r, thresholdProfile γ e r]) V (r * (h + S ^ 30)) (4 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : (fun _ : Nat.Primes => ![thresholdProfile γ e 0, thresholdProfile γ e 0]) = 0 := by
        rw [gain_iterate_zero]
        funext P k
        fin_cases k <;> rfl
      rw [h0]
      exact layered_bound_mono (layered_bound_zero w ω hS.le n V) (by simp) (by simp)
    | succ r ih =>
      intro hr
      have hrN : r < N := by omega
      have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
      have hB0 : 0 ≤ (r : ℝ) * (h + S ^ 30) := mul_nonneg (Nat.cast_nonneg r) hT
      have hBN : (r : ℝ) * (h + S ^ 30) + h + S ^ 30 ≤ N * (h + S ^ 30) := by
        have := mul_le_mul_of_nonneg_right hr1 hT
        linarith
      have hSPowNonneg : 0 ≤ S ^ 30 := pow_nonneg hS.le 30
      have h1 := ih (by omega)
      have h2 := hStepDistLe r hrN _ _ hB0 (by linarith) le_rfl h1
      have hzr := hz r hrN
      have hValuesLeS : ∀ i μ, ((upperThreshold2 γ e (thresholdProfile γ e r) i μ : ℝ≥0) : ℝ) ≤ S := by
        intro i μ
        rw [coe_upperThreshold_iterate]
        refine (ThresholdIteration.profile_le_add_one (fun j => ThresholdIteration.iterateBound_le_quarter (hγ μ) he₀ r j) (hγ μ) he₀ (by positivity) i).trans ?_
        linarith
      have he1 : 4 * (r : ℝ) / S + 2 / S ≤ 1 := by
        rw [← add_div, div_le_one hS]
        linarith
      have h3 := hswap _ _ _ _ (isDecreasingProfile_upperThreshold hGammaMeasurable2 hγ he₀ hi₀ hzr) (isDecreasingProfile_lowerThreshold hGammaMeasurable2 hγ he₀ hi₀ hzr) hValuesLeS
        (lower_le_upper_iterate he₀ r) (by linarith) he1 h2
      rw [threshold_midpoint_eq_iterate_succ] at h3
      exact layered_bound_mono h3 (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  exact key N le_rfl

theorem Setup2.iterate_exit_bound (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {V : Fin 2 → SampleDomain → 𝓞 L} {γ : ℝ → ℝ} (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, thresholdProfile γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.midpointAveragingStep ω S G n V)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hStepEstimate3 : w.pairToSingleModulus ω S G n V β q)
    (hStepDistLe : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.HasWeightedApprox ω S n (fun _ => ![thresholdProfile γ e r, thresholdProfile γ e r]) V B e' →
        w.HasWeightedApprox ω S n (fun _ => ![upperThreshold2 γ e (thresholdProfile γ e r), lowerThreshold2 e (thresholdProfile γ e r)]) V (B + h) (e' + 2 / S)) :
    w.Has2 ω S n (fun _ (_ : Unit) => thresholdProfile γ e N) β (fun _ : Unit => q) (N * (h + S ^ 30) + S ^ 30)
      ((4 * N + 1) / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hA := w.iterate_layered_bound hreg hGammaMeasurable2 hγ he₀ he hi₀ hz hN hh hG hswap hStepDistLe
  have hst : IsDecreasingProfile n (thresholdProfile γ e N) := iterate_admissible_of_measurable hGammaMeasurable2 hγ he₀ hi₀ (iterate_succ_vanishes he₀ hz)
  have hValuesLeS : ∀ i μ, ((thresholdProfile γ e N i μ : ℝ≥0) : ℝ) ≤ S := by
    intro i μ
    rw [coe_iterate_apply]
    have := ThresholdIteration.iterateBound_le_quarter (hγ μ) he₀ N i
    linarith
  have he1 : 4 * (N : ℝ) / S ≤ 1 := by
    rw [div_le_one hS]
    linarith
  have hx := hStepEstimate3 _ _ _ _ hst hst hValuesLeS le_rfl hG he1 hA
  rw [add_div]
  exact hx

end ZeroEstimates.Field.Quantitative2
