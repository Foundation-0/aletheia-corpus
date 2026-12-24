/- Reading edition
Iterates a single-step profile update under a swap hypothesis to prove a two-component
certificate at step N and combines it with an exit condition to obtain a single-component
realization certificate.
-/

module
public import P.ZeroEstimates.B.BranchConfigurationsAndEnergyInputs
public import P.ZeroEstimates.T.ThresholdIterationProfileProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem Setup2.pair_bound_of_iterated_gain (w : Setup2) {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ} {V : Fin 2 → SampleDomain → ℤ}
    {γ : ℝ → ℝ} (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1) {N i₀ : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, thresholdProfile γ e r i μ = 0) (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ}
    (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : midpointAveragingStep w ω S G n V)
    (hStepDistLe : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.HasWeightedApprox ω S n (fun _ => ![thresholdProfile γ e r, thresholdProfile γ e r]) V B e' →
        w.HasWeightedApprox ω S n (fun _ => ![upperThreshold2 γ e (thresholdProfile γ e r), lowerThreshold2 e (thresholdProfile γ e r)]) V (B + h) (e' + 2 / S)) :
    w.HasWeightedApprox ω S n (fun _ => ![thresholdProfile γ e N, thresholdProfile γ e N]) V (N * (h + S ^ 30)) (4 * N / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1]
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
      exact (w.approx_zero_weights ω hS.le n V).mono (by simp) (by simp)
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
      exact h3.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  exact key N le_rfl

theorem Setup2.has_of_iterated_gain (w : Setup2) {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ} {V : Fin 2 → SampleDomain → ℤ}
    {γ : ℝ → ℝ} (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e) (he : e ≤ 1) {N i₀ : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, thresholdProfile γ e r i μ = 0) (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ}
    (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : midpointAveragingStep w ω S G n V) {q : ℕ} [NeZero q]
    (hGood9 : pairToSingleModulus w ω S G n V q)
    (hStepDistLe : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.HasWeightedApprox ω S n (fun _ => ![thresholdProfile γ e r, thresholdProfile γ e r]) V B e' →
        w.HasWeightedApprox ω S n (fun _ => ![upperThreshold2 γ e (thresholdProfile γ e r), lowerThreshold2 e (thresholdProfile γ e r)]) V (B + h) (e' + 2 / S)) :
    w.Has2 ω S n (fun _ (_ : Unit) => thresholdProfile γ e N) (fun _ : Unit => q) (N * (h + S ^ 30) + S ^ 30) ((4 * N + 1) / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1]
  have hA := w.pair_bound_of_iterated_gain hreg hGammaMeasurable2 hγ he₀ he hi₀ hz hN hh hG hswap hStepDistLe
  have hst : IsDecreasingProfile n (thresholdProfile γ e N) := iterate_admissible_of_measurable hGammaMeasurable2 hγ he₀ hi₀ (iterate_succ_vanishes he₀ hz)
  have hValuesLeS : ∀ i μ, ((thresholdProfile γ e N i μ : ℝ≥0) : ℝ) ≤ S := by
    intro i μ
    rw [coe_iterate_apply]
    have := ThresholdIteration.iterateBound_le_quarter (hγ μ) he₀ N i
    linarith
  have he1 : 4 * (N : ℝ) / S ≤ 1 := by
    rw [div_le_one hS]
    linarith
  have hx := hGood9 _ _ _ _ hst hst hValuesLeS le_rfl hG he1 hA
  rw [add_div]
  exact hx

end ZeroEstimates
