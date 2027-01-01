import Ising.Shared.DifferentialEquations.Reflection.Definitions
import Ising.Shared.DifferentialEquations.Reflection.Complexify
import Ising.Shared.DifferentialEquations.Reflection.Identity
import Ising.Shared.DifferentialEquations.Reflection.Reflection
import Ising.Shared.DifferentialEquations.Reflection.Pole
import Ising.Shared.DifferentialEquations.Reflection.PressureBound

/-!
# The direct-bypass theorem: statement C49

`H-sing_L` together with the direct-bypass premise (DB) rules out D-finiteness of the
isotropic series `p`. Suppose `p` is D-finite, and write `rp` for the reduced pressure.

1. To the left of `t_c`, `rp` has a rational local expansion
   `Σ (t_c - t)^λ log^k(t_c - t) h_{λ,k}(t)` with the `h_{λ,k}` real-analytic at `t_c`
   (`ack_ising_reducedPressure_expansion`, which rests on the André–Chudnovsky–Katz theorem
   and on Ott's theorem).
2. Complexify the coefficients (`bypass_exists_complexify`) and the expansion
   (`bypassNilsson`, with the rotated logarithm): the result `F` is holomorphic on a ball
   around `t_c` minus the downward vertical ray from `t_c`, has moderate growth at `t_c`
   (`bypassNilsson_norm_mul_le`) and equals `rp` on a real segment to the left of `t_c`.
3. By the identity theorem on the closed upper punctured half-disc (`bypassUpperHalf_eqOn`),
   `F` is the function `G` of (DB) there. Hence `F` is real on the real segment to the right
   of `t_c` as well.
4. Schwarz reflection (`bypass_differentiableOn_reflect`) turns `F` into a function
   holomorphic on a punctured ball around `t_c`, still of moderate growth.
5. `rp` is bounded on `(0, t_c)` (`bypass_abs_reducedPressure_le`), so this function has no
   pole at `t_c` and extends analytically (`bypass_exists_analyticAt_of_growth`).
6. The real part of the extension is real-analytic at `t_c` (`bypass_analyticAt_re_ofReal`)
   and equals `rp` to the left of `t_c`, which contradicts `H-sing_L`
   (`bypass_not_hSingL_of_eventuallyEq_left`).

* **C49** `not_dfinite_of_hSingL_of_directBypass`.
-/

open Complex Filter Topology
open scoped ComplexConjugate

namespace Ising3D

/-- **C49** (direct-bypass theorem): a genuine high-temperature singularity at `t_c`
(`H-sing_L`) together with the direct-bypass identification (DB) rules out D-finiteness of
`p`. -/
theorem not_dfinite_of_hSingL_of_directBypass (hsing : HSingL) (hDB : DirectBypass) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := by
  intro hD
  have ht : 0 < criticalT := criticalT_pos_of_hSingL hsing
  obtain ⟨I, h, hh, hexp⟩ := ack_ising_reducedPressure_expansion ht hD
  obtain ⟨ε, hε, U, G, hU, hDU, hG, hGR⟩ := hDB
  set a : ℝ := criticalT with ha
  -- complexify the coefficients
  have hcx : ∀ i ∈ I, ∃ (Hi : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧
      DifferentiableOn ℂ Hi (Metric.ball (a : ℂ) ρ) ∧ ∀ t : ℝ, |t - a| < ρ → Hi t = h i t :=
    fun i hi ↦ bypass_exists_complexify (hh i hi)
  choose! H ρ hρ hHd hHeq using hcx
  obtain ⟨ρ₀, hρ₀, hρ₀le⟩ := bypass_exists_pos_le_finset I ρ hρ
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hexp
  set r : ℝ := min (min ε (ρ₀ / 2)) (min (a - l) (min (1 / 2) (a / 2))) with hr
  have hl' : l < a := Set.mem_Iio.1 hl
  have hr0 : 0 < r := lt_min (lt_min hε (by linarith)) (lt_min (by linarith)
    (lt_min (by norm_num) (by linarith)))
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrl : r ≤ a - l := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hra : r ≤ a / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set F := bypassNilsson I H a with hFdef
  -- differentiability of the coefficients near `a`
  have hHdiff : ∀ i ∈ I, ∀ w : ℂ, ‖w - a‖ < ρ₀ → DifferentiableAt ℂ (H i) w := by
    intro i hi w hw
    refine (hHd i hi).differentiableAt (Metric.isOpen_ball.mem_nhds ?_)
    rw [Metric.mem_ball, dist_eq]
    exact hw.trans_le (hρ₀le i hi)
  have hFd : ∀ w : ℂ, ‖w - a‖ < ρ₀ → (0 < w.im ∨ w.re ≠ a) → DifferentiableAt ℂ F w :=
    fun w hw hc ↦ bypassNilsson_differentiableAt (fun i hi ↦ hHdiff i hi w hw) hc
  -- `F` is the reduced pressure on the left
  have hleft : ∀ t : ℝ, a - r < t → t < a → F t = (reducedPressure t : ℂ) := by
    intro t ht1 ht2
    have hHt : ∀ i ∈ I, H i t = h i t := fun i hi ↦ hHeq i hi t (by
      rw [abs_lt]; constructor <;> linarith [hρ₀le i hi])
    rw [hFdef, bypassNilsson_ofReal_left ht2 hHt, hlsub ⟨by linarith, ht2⟩]
  -- `F = G` on the closed upper punctured half-disc
  set V : Set ℂ := Metric.ball (a : ℂ) ρ₀ ∩ {w | 0 < w.im ∨ w.re ≠ a} with hV
  have hVo : IsOpen V := by
    refine Metric.isOpen_ball.inter ?_
    rw [Set.ofPred_or]
    exact (isOpen_lt continuous_const Complex.continuous_im).union
      (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hFV : DifferentiableOn ℂ F V := fun w hw ↦
    (hFd w (by simpa [dist_eq] using hw.1) hw.2).differentiableWithinAt
  have hUH : bypassUpperHalf a r ⊆ U ∩ V := by
    rintro w ⟨hw0, hw1, hw2⟩
    refine ⟨hDU ⟨hw0, hw1.trans_le hrε, hw2⟩, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq]; linarith
    · rcases hw2.lt_or_eq with h | h
      · exact Or.inl h
      · right
        intro hre
        apply (norm_pos_iff.1 hw0)
        apply Complex.ext <;> simp [hre, h.symm]
  have hFG : Set.EqOn F G (bypassUpperHalf a r) := bypassUpperHalf_eqOn hU hVo hFV hG hr0 hUH
    fun t ht1 ht2 ↦ by
      rw [hleft t ht1 ht2, hGR t (by rw [abs_pos]; linarith) (by
        rw [abs_lt]; constructor <;> linarith)]
  -- `F` is real on both real segments
  have hreal : ∀ t : ℝ, t ≠ a → |t - a| < r → (F t).im = 0 := by
    intro t hta htr
    rw [abs_lt] at htr
    rcases lt_or_gt_of_ne hta with h1 | h1
    · rw [hleft t (by linarith) h1]; simp
    · have hmem : (t : ℂ) ∈ bypassUpperHalf a r := by
        have hn : ‖(t : ℂ) - a‖ = t - a := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        exact ⟨by rw [hn]; linarith, by rw [hn]; linarith, by simp⟩
      rw [hFG hmem, hGR t (by rw [abs_pos]; linarith) (by rw [abs_lt]; constructor <;> linarith)]
      simp
  -- reflection
  set Hf : ℂ → ℂ := fun w ↦ if 0 ≤ w.im then F w else conj (F (conj w)) with hHf
  have hHfd : DifferentiableOn ℂ Hf (Metric.ball (a : ℂ) r \ {(a : ℂ)}) :=
    bypass_differentiableOn_reflect hr0 (fun w hw hc ↦ hFd w (by linarith) hc) hreal
  -- moderate growth
  have hbd : ∀ i ∈ I, ∃ Mi : ℝ, 0 ≤ Mi ∧
      ∀ w ∈ Metric.closedBall (a : ℂ) (ρ₀ / 2), ‖H i w‖ ≤ Mi := by
    intro i hi
    obtain ⟨Mi, hMi⟩ := (isCompact_closedBall (a : ℂ) (ρ₀ / 2)).exists_bound_of_continuousOn
      ((hHd i hi).continuousOn.mono fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_eq] at hw
        rw [Metric.mem_ball, dist_eq]
        linarith [hρ₀le i hi])
    exact ⟨max Mi 0, le_max_right _ _, fun w hw ↦ (hMi w hw).trans (le_max_left _ _)⟩
  choose! Mi hMi0 hMi using hbd
  set M : ℝ := ∑ i ∈ I, Mi i with hM
  have hMb : ∀ w ∈ Metric.closedBall (a : ℂ) (ρ₀ / 2), ∀ i ∈ I, ‖H i w‖ ≤ M := fun w hw i hi ↦
    (hMi i hi w hw).trans (Finset.single_le_sum (fun j hj ↦ hMi0 j hj) hi)
  set N : ℕ := I.sup fun i ↦ ⌈(i.2 : ℝ) - i.1⌉₊ with hN
  have hNi : ∀ i ∈ I, (i.2 : ℝ) - i.1 ≤ N := by
    intro i hi
    have h1 : ⌈(i.2 : ℝ) - i.1⌉₊ ≤ N := by
      rw [hN]; exact Finset.le_sup (f := fun i ↦ ⌈(i.2 : ℝ) - i.1⌉₊) hi
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hgrowth : ∀ w ∈ Metric.ball (a : ℂ) r \ {(a : ℂ)},
      ‖Hf w‖ * ‖w - a‖ ^ N ≤ M * ∑ i ∈ I, (1 + 3 * Real.pi / 2) ^ i.2 := by
    rintro w ⟨hw1, hw2⟩
    have hwr : ‖w - a‖ < r := by simpa [dist_eq] using hw1
    have hwa : w ≠ (a : ℂ) := hw2
    by_cases him : 0 ≤ w.im
    · simp only [hHf, him, ↓reduceIte]
      exact bypassNilsson_norm_mul_le (fun i hi ↦ hMb w (by
          rw [Metric.mem_closedBall, dist_eq]; linarith) i hi) hNi hwa (by linarith)
    · simp only [hHf, him, ↓reduceIte, Complex.norm_conj]
      have hnc : ‖conj w - a‖ = ‖w - a‖ := by
        have e : conj w - (a : ℂ) = conj (w - a) := by rw [map_sub, Complex.conj_ofReal]
        rw [e, Complex.norm_conj]
      have hca : conj w ≠ (a : ℂ) := by
        intro h'; apply hwa
        rw [← Complex.conj_conj w, h', Complex.conj_ofReal]
      rw [← hnc]
      exact bypassNilsson_norm_mul_le (fun i hi ↦ hMb (conj w) (by
          rw [Metric.mem_closedBall, dist_eq, hnc]; linarith) i hi) hNi hca (by rw [hnc]; linarith)
  -- bounded on the left
  obtain ⟨B, hB⟩ := bypass_abs_reducedPressure_le
  have hHfleft : ∀ t : ℝ, a - r < t → t < a → ‖Hf t‖ ≤ B := by
    intro t ht1 ht2
    simp only [hHf, Complex.ofReal_im, le_refl, ↓reduceIte]
    rw [hleft t ht1 ht2, Complex.norm_real, Real.norm_eq_abs]
    exact hB t (by linarith) ht2
  -- pole exclusion
  obtain ⟨g, hg, hgeq⟩ := bypass_exists_analyticAt_of_growth N hr0 hHfd hgrowth hHfleft
  -- the real-analytic continuation
  refine bypass_not_hSingL_of_eventuallyEq_left (bypass_analyticAt_re_ofReal hg) ?_ ht hsing
  have hreal' : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t htt
    intro h'
    exact (ne_of_lt (Set.mem_Iio.1 htt)) (Complex.ofReal_injective h')
  filter_upwards [hreal'.eventually hgeq, Ioo_mem_nhdsLT (show a - r < a by linarith)]
    with t h1 h2
  rw [← h1]
  simp only [hHf, Complex.ofReal_im, le_refl, ↓reduceIte]
  rw [hleft t h2.1 h2.2]
  simp

end Ising3D
