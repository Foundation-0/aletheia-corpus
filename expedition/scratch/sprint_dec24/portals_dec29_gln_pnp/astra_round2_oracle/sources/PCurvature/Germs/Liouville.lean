import PCurvature.Germs.TaylorSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section
namespace PCurvatureTheory.Germ
open Polynomial Metric Filter Topology

variable {P : Finset ℂ} {f : ℂ → ℂ} {c : ℝ} {k : ℕ}

theorem eventually_notMem (P : Finset ℂ) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ∉ P := nhdsNE_le_cofinite z P.eventually_cofinite_notMem

theorem exists_entire (hf : ∀ z ∉ P, DifferentiableAt ℂ f z) {w : ℂ → ℝ} (hw : Continuous w) (le : ∀ z ∉ P, ‖f z‖ ≤ w z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, ‖g z‖ ≤ w z) ∧ ∀ z ∉ P, g z = f z := by
  have e (z) (h : z ∉ P) : limUnder (𝓝[≠] z) f = f z := (hf z h).continuousAt.continuousWithinAt.limUnder_eq
  have d : Differentiable ℂ fun z => limUnder (𝓝[≠] z) f := fun z => by
    have hs := (eventually_nhdsWithin_iff.1 (eventually_notMem P z)).and ((hw.tendsto z).eventually_le_const (lt_add_one _))
    refine ((Complex.differentiableOn_update_limUnder_of_bddAbove hs (fun x h => (hf x (h.1.1 h.2)).differentiableWithinAt)
      ⟨w z + 1, Set.forall_mem_image.2 fun x h => (le x (h.1.1 h.2)).trans h.1.2⟩).differentiableAt hs).congr_of_eventuallyEq (hs.mono fun x h => ?_)
    obtain rfl | ne := eq_or_ne x z
    · simp
    · simp [ne, e x (h.1 ne)]
  exact ⟨_, d, fun z => le_of_tendsto_of_tendsto (b := 𝓝[≠] z) d.continuous.norm.continuousWithinAt hw.continuousWithinAt
    ((eventually_notMem P z).mono fun x h => by simpa only [e x h] using le x h), e⟩

theorem liouville (hf : ∀ z ∉ P, DifferentiableAt ℂ f z) (le : ∀ z ∉ P, ‖f z‖ ≤ c * far z ^ k) :
    ∃ p : ℂ[X], p.natDegree ≤ k ∧ (∀ z, ‖p.eval z‖ ≤ c * far z ^ k) ∧ ∀ z ∉ P, f z = p.eval z := by
  obtain ⟨g, hg, le, e⟩ := exists_entire hf (by fun_prop) le
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (le 0)) (pow_pos (far_pos 0) k)
  have zero (n) (h : k < n) : PowerSeries.coeff n (series g) = 0 := by
    rw [← norm_le_zero_iff, ← mul_zero (c * 2 ^ k)]
    refine ge_of_tendsto ((tendsto_pow_div_pow_atTop_zero h).const_mul _) ((eventually_ge_atTop 2).mono fun r hr => ?_)
    rw [← mul_div_assoc, mul_assoc, ← mul_pow]
    refine norm_coeff_series_le (by positivity) hg.differentiableOn (fun z m => (le z).trans ?_) n
    unfold far; gcongr; linarith [mem_ball_zero_iff.1 m]
  have H (z) : ((series g).trunc (k + 1)).eval z = g z := by
    rw [(hasSum_series hg.differentiableOn (mem_ball_zero_iff.2 (lt_add_one ‖z‖))).unique
      (hasSum_sum_of_ne_finset_zero (s := .range (k + 1)) fun n h => by rw [zero n (by simpa using h), smul_zero]),
      eval, PowerSeries.eval₂_trunc_eq_sum_range]
    simp [mul_comm]
  exact ⟨_, Nat.le_of_lt_succ ((series g).natDegree_trunc_lt k), fun z => H z ▸ le z, fun z h => by rw [H, e z h]⟩

theorem exists_polynomial {f : Chart P → ℂ → ℂ} (hf : ∀ i, DifferentiableOn ℂ (f i) i.set) (h : ∀ i j : Chart P, ∀ z ∈ i.set ∩ j.set, f i z = f j z)
    {c : ℝ} {k : ℕ} (le : AtMost f (c * far · ^ k)) :
    ∃ p : ℂ[X], p.natDegree ≤ k ∧ (∀ z, ‖p.eval z‖ ≤ c * far z ^ k) ∧ ∀ i : Chart P, ∀ z ∈ i.set, f i z = p.eval z := by
  obtain ⟨p, a, b, e⟩ := liouville (P := P) (f := fun z => f (.at P z) z) (fun z hz =>
    have m := Chart.mem_nhds (Chart.mem_at hz)
    ((hf _).differentiableAt m).congr_of_eventuallyEq (eventually_of_mem m fun x hx => h _ _ x ⟨Chart.mem_at (Chart.notMem hx), hx⟩))
    fun z hz => le _ z (Chart.mem_at hz)
  exact ⟨p, a, b, fun i z hz => (h _ _ z ⟨hz, Chart.mem_at (Chart.notMem hz)⟩).trans (e z (Chart.notMem hz))⟩

end PCurvatureTheory.Germ
